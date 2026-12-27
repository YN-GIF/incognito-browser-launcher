import {spawn} from 'node:child_process';
import {existsSync,mkdtempSync,statSync,rmSync} from 'node:fs';
import {join,resolve,extname} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {tmpdir} from 'node:os';
import {createInterface} from 'node:readline/promises';
import {emitKeypressEvents} from 'node:readline';
import {createServer} from 'node:http';
import {randomUUID} from 'node:crypto';
const args=process.argv.slice(2);
const test=args.includes('--test');
let nativeStart='chrome://newtab/';
const isNativeStart=url=>/^(?:chrome|edge):\/\/(newtab|new-tab-page|new-tab-page-third-party|incognito|inprivate)\/?(?:[?#].*)?$/.test(url);
const testHtml=args.find(x=>x.startsWith('--test-html='))?.slice('--test-html='.length);
const rl=test?null:createInterface({input:process.stdin,output:process.stdout});
const wait=ms=>new Promise(r=>setTimeout(r,ms));
const installRoots=[process.env.ProgramFiles,process.env['ProgramFiles(x86)'],process.env.LOCALAPPDATA].filter(Boolean);
const options={chrome:{name:'Chrome',privateMode:'无痕',flag:'--incognito',parts:['Google','Chrome','Application','chrome.exe']},edge:{name:'Edge',privateMode:'InPrivate',flag:'--inprivate',parts:['Microsoft','Edge','Application','msedge.exe']}};
let selected,exe,paneBrowser;
const park={left:-24000,top:-24000,width:1780,height:1040};

let server, overview;
const browsers=[], targets=[], wins=[], busy=new Set();
let master, enabled=false, sent=0, failed=0;
function launchBrowser(real=false){
 const dir=mkdtempSync(join(tmpdir(),'ChromeClickSync-'));
 const proc=spawn(exe,[`--user-data-dir=${dir}`,'--remote-debugging-pipe','--no-first-run','--no-default-browser-check','--disable-background-timer-throttling','--disable-renderer-backgrounding','--disable-backgrounding-occluded-windows','--disable-features=CalculateNativeWinOcclusion',...(real?[selected.flag,`--window-size=${park.width},${park.height}`]:['--no-startup-window']),`--window-position=${park.left},${park.top}`],{stdio:['ignore','ignore','ignore','pipe','pipe']});
 const pending=new Map(); let seq=0, buffer='', closed=false;
 const browser={dir,proc,get closed(){return closed;},send(method,params={},sessionId){
  return new Promise((resolve,reject)=>{
   if(closed)return reject(Error(selected.name+' 实例已退出'));
   const id=++seq; const timer=setTimeout(()=>{pending.delete(id);reject(Error(method+' 超时'));},12000);
   pending.set(id,{resolve,reject,timer});
   proc.stdio[3].write(JSON.stringify({id,method,params,...(sessionId?{sessionId}:{})})+'\x00',err=>{if(!err||!pending.delete(id))return;clearTimeout(timer);reject(err);});
  });
 }};
 browsers.push(browser);
 function stop(err){closed=true;browser.onStop?.();for(const p of pending.values()){clearTimeout(p.timer);p.reject(err);}pending.clear();}
 proc.on('error',stop);proc.on('exit',()=>stop(Error(selected.name+' 实例已退出')));proc.stdio[3].on('error',stop);proc.stdio[4].on('error',stop);
 proc.stdio[4].setEncoding('utf8');proc.stdio[4].on('data',data=>{buffer+=data;for(let end;(end=buffer.indexOf('\x00'))>=0;){const m=JSON.parse(buffer.slice(0,end));buffer=buffer.slice(end+1);if(m.id){const p=pending.get(m.id);if(!p)continue;pending.delete(m.id);clearTimeout(p.timer);m.error?p.reject(Error(m.error.message)):p.resolve(m.result);}else if(browser===master?.browser&&m.sessionId===master.sessionId&&m.method==='Runtime.bindingCalled'&&m.params.name==='__mirrorClick'){void fanout(JSON.parse(m.params.payload));}else browser.onEvent?.(m);}});
 return browser;
}
function c(method,params={},target){return target.browser.send(method,params,target.sessionId);}
// Limit ordinary new-tab links to same-tab navigation only for a preview click.
const keepLinkInTab=`(event)=>{
 const base=document.querySelector('base[target]')?.target;
 let node,attr;
 if(event.type==='submit'){
  const form=event.target,button=event.submitter;
  if(!(form instanceof HTMLFormElement))return;
  const url=new URL(button?.getAttribute('formaction')??form.action,location.href);
  if(!['http:','https:','file:'].includes(url.protocol))return;
  node=button?.hasAttribute('formtarget')?button:form;attr=node===button?'formtarget':'target';
 }else{
  if(event.button!==0||event.defaultPrevented)return;
  node=event.composedPath().find(el=>el instanceof HTMLAnchorElement&&el.hasAttribute('href'));
  if(!node||node.hasAttribute('download')||!['http:','https:','file:'].includes(node.protocol))return;
  attr='target';
 }
 const prev=node.getAttribute(attr);
 if((prev??base??'').toLowerCase()!=='_blank')return;
 node.setAttribute(attr,'_self');
 setTimeout(()=>{if(node.getAttribute(attr)!=='_self')return;if(prev===null)node.removeAttribute(attr);else node.setAttribute(attr,prev);},0);
}`;
const installPreviewGuard=`(background=false)=>{
 const guard=${keepLinkInTab},open=window.open;
 function guardedOpen(url,target,features){
  try{
   if(typeof url==='string'&&url&&(!target||String(target).toLowerCase()==='_blank')&&(!features||/^\\s*(?:noopener|noreferrer)(?:\\s*,\\s*(?:noopener|noreferrer))*\\s*$/i.test(features))){
    const dest=new URL(url,document.baseURI);
    if(['http:','https:','file:'].includes(dest.protocol)){location.assign(dest.href);return null;}
   }
  }catch{}
  if(background)return null;
  return Reflect.apply(open,this,arguments);
 }
 for(const type of ['click','submit'])addEventListener(type,guard,true);
 window.open=guardedOpen;
 return ()=>{for(const type of ['click','submit'])removeEventListener(type,guard,true);if(window.open===guardedOpen)window.open=open;};
}`;
async function click(s,x,y){await c('Input.dispatchMouseEvent',{type:'mousePressed',x,y,button:'left',buttons:1,clickCount:1},s);await c('Input.dispatchMouseEvent',{type:'mouseReleased',x,y,button:'left',buttons:0,clickCount:1},s);}
async function withPreviewGuard(t,action){
 const expression=`(()=>{if(!globalThis.__syncBackgroundRestore&&!globalThis.__syncPreviewCleanup)globalThis.__syncPreviewCleanup=(${installPreviewGuard})();})()`;
 await c('Runtime.evaluate',{expression},t);
 try{return await action();}finally{
  await c('Runtime.evaluate',{expression:'globalThis.__syncPreviewCleanup?.();delete globalThis.__syncPreviewCleanup;'},t).catch(()=>{});
 }
}
async function previewClick(t,x,y){return withPreviewGuard(t,()=>click(t,x,y));}
let previewDispatch=false;
async function fanout({x,y,url,selector,id,tag}){
 if(busy.size){console.log('上一轮尚未完成，本次未同步。');return;}
 if(!enabled||master.closed||!Number.isFinite(x)||!Number.isFinite(y)||typeof url!=='string'||typeof selector!=='string'||(!/^(?:https?|file):/.test(url)&&!isNativeStart(url)))return;
 const p=(async()=>{
  const followers=targets.slice(1).filter(t=>!t.closed),reasons=new Map();let done=0;
  for(let offset=0;offset<followers.length;offset+=10){
   await Promise.all(followers.slice(offset,offset+10).map(async s=>{
    let reason;
    try{
     const {result,exceptionDetails}=await c('Runtime.evaluate',{expression:`(()=>{
      if(location.href!==${JSON.stringify(url)})return '网页地址不同';
      const selector=${JSON.stringify(selector)},id=${JSON.stringify(id??'')},tag=${JSON.stringify(tag??'')};
      let hit=document.elementFromPoint(${JSON.stringify(x)},${JSON.stringify(y)})?.closest(selector);
      if(!hit&&id){
       const same=document.getElementById(id);
       if(same?.localName===tag&&document.querySelectorAll('#'+CSS.escape(id)).length===1){
        for(const r of same.getClientRects()){
         const left=Math.max(r.left,0),top=Math.max(r.top,0),right=Math.min(r.right,innerWidth),bottom=Math.min(r.bottom,innerHeight);
         if(right>left&&bottom>top&&same.contains(document.elementFromPoint((left+right)/2,(top+bottom)/2))){hit=same;break;}
        }
       }
      }
      if(!(hit instanceof HTMLElement))return '找不到可见的同一元素';
      if(hit.closest(':disabled,[aria-disabled=true],[inert]'))return '按钮已禁用';
      const guard=${previewDispatch?installPreviewGuard:'null'};
      const cleanup=globalThis.__syncBackgroundRestore?null:guard?.();
      try{hit.click();}finally{cleanup?.();}
      return true;
     })()`,returnByValue:true},s);
     if(result.value===true){done++;return;}
     reason=exceptionDetails?'网页执行失败':result.value||'没有收到点击结果';
    }catch(e){reason=e.message;}
    reasons.set(reason,(reasons.get(reason)||0)+1);
   }));
  }
  sent+=done;failed+=followers.length-done;
  console.log(`本次：触发 ${done}，跳过或失败 ${followers.length-done}`+(reasons.size?'（'+[...reasons].map(([why,count])=>why+'：'+count).join('；')+'）':''));
 })();
 busy.add(p);
 try{await p;}finally{busy.delete(p);}
}

const hook=`(()=>{if(window!==window.top||globalThis.__syncReady||(!['http:','https:','file:'].includes(location.protocol)&&!(${isNativeStart.toString()})(location.href)))return;globalThis.__syncReady=true;addEventListener('click',e=>{if(!e.isTrusted||e.button!==0||e.ctrlKey||e.shiftKey||e.altKey||e.metaKey||!(e.target instanceof Element))return;let el=e.target.closest('button,a,input,select,textarea,label,[role=button]')||e.target;const id=el.id,tag=el.localName;let path=[];for(let i=0;el&&el!==document.documentElement&&i<20;i++,el=el.parentElement){if(el.id){path.unshift('#'+CSS.escape(el.id));break;}let n=1;for(let s=el.previousElementSibling;s;s=s.previousElementSibling)n++;path.unshift(CSS.escape(el.localName)+':nth-child('+n+')');}if(path.length)window.__mirrorClick(JSON.stringify({x:e.clientX,y:e.clientY,url:location.href,selector:path.join(' > '),id,tag}));},true);})()`;
const previewKeys={Backspace:8,Tab:9,Enter:13,Escape:27,End:35,Home:36,ArrowLeft:37,ArrowUp:38,ArrowRight:39,ArrowDown:40,Delete:46};
function resolveInput(raw){
 let value=raw.trim();
 if(value.startsWith('"') && value.endsWith('"')) value=value.slice(1,-1);
 if(!value)return nativeStart;
 if(/^https?:/i.test(value))return new URL(value).href;
 const file=/^file:/i.test(value)?fileURLToPath(new URL(value)):resolve(value);
 if(!['.html','.htm'].includes(extname(file).toLowerCase())||!existsSync(file)||!statSync(file).isFile())throw Error('找不到 HTML 文件，请拖入 .html / .htm 文件，或输入 http://、https:// 网址。');
 return pathToFileURL(file).href;
}
async function bounds({browser,windowId},bounds){await browser.send('Browser.setWindowBounds',{windowId,bounds});}
async function viewState(target){
 const r=await c('Runtime.evaluate',{expression:`JSON.stringify([location.href,performance.timeOrigin,innerWidth,innerHeight,scrollX,scrollY,devicePixelRatio,visualViewport.scale,visualViewport.offsetLeft,visualViewport.offsetTop])`,returnByValue:true},target);
 if(!r.result.value)throw Error('页面尚未就绪');
 return r.result.value;
}
async function snapshot(target,limit=900){
 const state=await viewState(target);
 const [, ,width,height,x,y,dpr,scale,ox,oy]=JSON.parse(state);
 if(scale!==1||ox||oy)throw Error('请先退出页面捏合缩放');
 const {data}=await c('Page.captureScreenshot',{format:'jpeg',quality:limit===Infinity?96:79,fromSurface:true,captureBeyondViewport:true,clip:{x,y,width,height,scale:Math.min(1,limit/(width*dpr))}},target);
 if(!data||await viewState(target)!==state)return null;
 return {data,state};
}
async function startOverview(){
 const [, ,w,h]=JSON.parse(await viewState(master));
 const overviewRatio=w/h;
 const root='/'+randomUUID();
 const html=`<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${selected.name} 窗口总览</title>
 <style>*{box-sizing:border-box}body{margin:0;background:#11151c;color:#f1f5f9;font:15px system-ui}header{position:sticky;top:0;background:#192131;display:flex;flex-wrap:wrap;align-items:center;gap:12px;padding:12px 18px;z-index:1}strong{font-size:20px}select,button{font:inherit;color:inherit;background:#27354a;border:1px solid #546580;border-radius:4px;padding:3px 8px}main{padding:12px;display:grid;gap:10px;grid-template-columns:repeat(var(--cols,4),minmax(0,1fr))}article{min-width:0;background:#202a39;border:1px solid #42546c;border-radius:7px;overflow:hidden}article:first-child{grid-column:1/-1;border:2px solid #46c69a}article>div{display:flex;justify-content:space-between;align-items:center;gap:5px;padding:4px 8px;flex-wrap:wrap}article:first-child label{color:#9cf1cc;font-weight:bold}img{display:block;width:100%;height:auto;aspect-ratio:var(--ratio);object-fit:contain;background:#10131a;cursor:crosshair}article:first-child img{width:min(100%,calc(78vh * var(--ratio)));height:auto;max-height:78vh;margin-inline:auto;aspect-ratio:var(--ratio)}dialog{background:#182031;color:white;border:1px solid #567;margin:auto;padding:10px;width:96vw;max-height:96vh}dialog img{width:100%;height:76vh;object-fit:contain}dialog header{position:static}#zoomViewport{max-height:76vh;overflow:auto}#zoomViewport.pixel img{max-width:none;aspect-ratio:auto;object-fit:fill}.location{display:flex;gap:5px;align-items:center;padding:5px 8px;background:#192131}.location input{min-width:32px;flex:1;padding:5px 8px;font:inherit;color:#f1f5f9;background:#10151e;border:1px solid #61718a;border-radius:5px}.location button{flex:none}.location input:focus{outline:2px solid #66b8fa}.location input::placeholder{color:#a7b5c9}article:first-child .location{padding:7px 10px}#feedback{color:#a9e6cf}.keySink{position:fixed;z-index:2;opacity:0;pointer-events:none;width:2px;height:20px;padding:0;border:0;font-size:16px}</style>
 <header><strong>${selected.name} 窗口总览</strong><span id="status">正在获取画面…</span><label>每行 <select id="cols"></select> 个跟随窗</label><button id="refresh">刷新</button><span id="feedback" role="status">主窗地址栏：回车同步打开网址。点画面：主窗同步同页跟随窗，小窗只点自己。点网页输入框后可打字（只输入当前窗）；原生工具栏不在预览内。</span></header><main></main>
 <dialog><header><strong id="zoomLabel"></strong><button id="zoomScale" aria-pressed="false">1:1 像素</button><button id="zoomNative">打开真实窗口</button><button id="close">关闭放大</button></header><div id="zoomBar"></div><span id="zoomNavStatus" role="status"></span><div id="zoomViewport"><img id="zoom" alt="放大预览" draggable="false"></div></dialog>
 <script>
 const n=${targets.length},root=${JSON.stringify(root)},grid=document.querySelector('main'),status=document.querySelector('#status'),feedback=document.querySelector('#feedback'),cols=document.querySelector('#cols'),dialog=document.querySelector('dialog'),zoom=document.querySelector('#zoom');let active=-1,running=false,clicking=false,again=false,hdPending=false;grid.style.setProperty('--ratio',${JSON.stringify(overviewRatio)});
 cols.add(new Option('自动','auto'));for(let i=1;i<=Math.min(12,n-1);i++)cols.add(new Option(i,i));
 function layout(){const preferred=n<=3?n-1:n<=6?2:n<=12?3:n<=20?4:n<=30?5:7;const auto=Math.min(preferred,Math.max(1,Math.floor(innerWidth/210)));grid.style.setProperty('--cols',cols.value==='auto'?auto:cols.value);}cols.onchange=layout;addEventListener('resize',layout);layout();
 async function refreshHD(){if(hdPending||!dialog.open||clicking)return;const i=active;hdPending=true;try{const r=await fetch(root+'/hd/'+i);if(!r.ok)throw Error();const frame=await r.json();if(active===i&&dialog.open&&frame){setImage(zoom,frame);if(frame.id)showAddress(document.querySelector('#zoomBar input'),frame.url);document.querySelector('#zoomNative').disabled=!!frame.closed;}}catch{}finally{hdPending=false;}}

 async function command(action,i,extra={}){const r=await fetch(root+'/'+action,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({i,...extra})});const result=await r.json();if(!r.ok)throw Error(result.error);return result;}
 function addressBar(index){
  const form=document.createElement('form'),input=document.createElement('input'),go=document.createElement('button');
  form.className='location';input.placeholder=index===0?'输入网址，回车同步打开':'输入网址，仅打开此窗口';input.setAttribute('aria-label','第 '+(index+1)+' 个窗口的网址');input.autocomplete='off';input.spellcheck=false;input.type='text';go.textContent=index===0?'同步打开':'打开';form.append(input,go);
  input.oninput=()=>{input.dataset.editing='1';};
  form.onsubmit=async e=>{
   e.preventDefault();if(clicking||!input.value.trim())return;
   const report=message=>{feedback.textContent=message;document.querySelector('#zoomNavStatus').textContent=message;};
   clicking=true;report(index===0?'正在同步打开网址…':'正在打开网址…');
   try{
    const {url,opened,failed,closed}=await command('navigate',index,{url:input.value});
    for(const i of opened){
     const card=cards[i];card.frame=null;setImage(card.image,null);
     card.input.value=url;delete card.input.dataset.editing;
     if(dialog.open&&active===i)setImage(zoom,null);
    }
    input.value=url;delete input.dataset.editing;
    report(index===0?'同步导航 '+opened.length+'/'+(opened.length+failed.length)+' 窗'+(closed?'（已关闭 '+closed+' 窗，已跳过）':'')+(failed.length?'；失败：'+failed.map(f=>(f.i+1)+' 号（'+f.error+'）').join('、'):''):'已在 '+String(index+1).padStart(2,'0')+' 号窗口发起导航');
   }catch(e){report(e.message);}finally{clicking=false;if(dialog.open)void refreshHD();else void refresh();}
  };
  return {form,input};
 }
 function showAddress(input,url){if(!input||document.activeElement===input||input.dataset.editing)return;input.value=url;}
 function setImage(image,frame){if(!frame?.id){image.removeAttribute('src');delete image.dataset.frame;image.alt=frame?.closed?'已关闭':frame?.paused?'预览暂停，等待新画面':'窗口暂未返回画面';return;}image.src='data:image/jpeg;base64,'+frame.data;image.dataset.frame=frame.id;if(image!==zoom&&image.closest('article')===grid.firstElementChild)image.onload=()=>{if(image.naturalHeight)grid.style.setProperty('--ratio',String(image.naturalWidth/image.naturalHeight));};}
 function point(image,e){if(!image.complete||!image.naturalWidth||!image.dataset.frame)return null;const r=image.getBoundingClientRect(),fit=Math.min(r.width/image.naturalWidth,r.height/image.naturalHeight),w=image.naturalWidth*fit,h=image.naturalHeight*fit;const x=(e.clientX-r.left-(r.width-w)/2)/w,y=(e.clientY-r.top-(r.height-h)/2)/h;return x>=0&&x<1&&y>=0&&y<1?{x,y,id:Number(image.dataset.frame)}:null;}
 const previewKeys=${JSON.stringify(previewKeys)};
 let keyboard=null,keyQueue=Promise.resolve();
 const sink=document.createElement('textarea');sink.className='keySink';sink.tabIndex=-1;sink.setAttribute('aria-label','向所选网页发送键盘输入');sink.autocomplete='off';sink.spellcheck=false;
 function armKeyboard(i,at){
  sink.value='';sink.style.left=at.clientX+'px';sink.style.top=at.clientY+'px';(dialog.open?dialog:document.body).append(sink);
  sink.focus({preventScroll:true});keyboard={i,composition:false,ready:Promise.resolve(null)};return keyboard;
 }
 function sendInput(details){
  const target=keyboard;if(!target||document.activeElement!==sink)return;
  keyQueue=keyQueue.then(async()=>{const token=await target.ready;if(!token||keyboard!==target)return;await command('keyboard',target.i,{token,...details});if(dialog.open)void refreshHD();else void refresh();}).catch(e=>{feedback.textContent=e.message;});
 }
 sink.onblur=()=>{keyboard=null;sink.value='';};
 sink.addEventListener('compositionstart',()=>{if(keyboard)keyboard.composition=true;});
 sink.addEventListener('compositionend',e=>{if(!keyboard)return;keyboard.composition=false;if(e.data)sendInput({text:e.data});sink.value='';});
 sink.oninput=e=>{if(!keyboard||keyboard.composition||e.isComposing)return;const text=sink.value;sink.value='';if(text)sendInput({text});};
 sink.onkeydown=e=>{
  if(!keyboard||keyboard.composition||e.isComposing||e.keyCode===229)return;
  const key=e.key, selectAll=e.ctrlKey&&!e.altKey&&!e.metaKey&&key.toLowerCase()==='a';
  if(!selectAll&&(e.ctrlKey||e.altKey||e.metaKey||!Object.hasOwn(previewKeys,key)))return;
  e.preventDefault();sendInput({key:selectAll?'a':key,shift:e.shiftKey,selectAll});
 };
 async function interact(e,i){if(e.button!==0||e.ctrlKey||e.altKey||e.metaKey||e.shiftKey||clicking)return;const xy=point(e.currentTarget,e);if(!xy)return;const destination=armKeyboard(i,e);let finish;destination.ready=new Promise(resolve=>{finish=resolve;});clicking=true;try{const r=await fetch(root+'/click',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({i,...xy})});const result=await r.json();if(!r.ok)throw Error(result.error);finish(result.token);feedback.textContent=i===0?'已点主窗口 · 跟随 '+result.followed+'/'+result.followers+(result.skipped?' · 跳过 '+result.skipped:''):'已单独点击 '+String(i+1).padStart(2,'0')+' 号窗口';}catch(e){feedback.textContent=e.message||'点击未完成';}finally{finish(null);clicking=false;if(dialog.open)void refreshHD();else refresh();}}
 const cards=Array.from({length:n},(_,i)=>{const card=document.createElement('article'),bar=document.createElement('div'),label=document.createElement('label'),image=document.createElement('img'),button=document.createElement('button');label.textContent=i===0?'01 · 主窗口（同页点击同步）':String(i+1).padStart(2,'0')+' · 单独操作';image.alt='等待画面';image.draggable=false;image.onclick=e=>interact(e,i);button.textContent='原尺寸网页预览';button.className='enlarge';button.onclick=()=>{active=i;document.querySelector('#zoomNative').disabled=false;setImage(zoom,cards[i].frame);document.querySelector('#zoomLabel').textContent=label.textContent;const address=addressBar(i);address.input.value=cards[i].frame?.url||'';document.querySelector('#zoomBar').replaceChildren(address.form);document.querySelector('#zoomNavStatus').textContent='';dialog.showModal();setPixel(false);void refreshHD();};const actions=document.createElement('span'),original=document.createElement('button');original.className='native';original.textContent='打开真实窗口';original.onclick=()=>openNative(i);actions.append(original,' ',button);bar.append(label,actions);const {form,input}=addressBar(i);card.append(bar,form,image);grid.append(card);return {image,input,form,original,button,label,frame:null};});
 async function refresh(){if(running){again=true;return;}running=true;try{for(let offset=0;offset<n;offset+=6){if(dialog.open||clicking)break;const res=await fetch(root+'/frames/'+offset);if(!res.ok)throw Error();const frames=await res.json();frames.forEach((frame,j)=>{if(frame){const card=cards[offset+j];card.frame=frame;setImage(card.image,frame);if(frame.id)showAddress(card.input,frame.url);if(frame.warning)card.label.title=frame.warning;if(frame.closed){card.original.disabled=card.button.disabled=card.input.disabled=card.form.querySelector('button').disabled=true;card.label.textContent=(offset+j===0?'01 · 主窗口（已关闭，停止同步）':String(offset+j+1).padStart(2,'0')+' · 已关闭');}}});const good=cards.filter(card=>card.frame?.id).length,closed=cards.filter(card=>card.frame?.closed).length;status.textContent=good+'/'+n+' 窗 · '+(closed?'已关闭 '+closed+' · ':'')+new Date().toLocaleTimeString();}}catch{status.textContent='预览无法更新，请确认同步工具仍开着';}finally{running=false;if(again){again=false;if(!dialog.open&&!clicking)void refresh();}}}

 async function openNative(i){try{await command('show',i);feedback.textContent='已打开真实窗口；点真实窗口右上角 × 会结束该实例。';}catch(e){feedback.textContent=e.message;}}
 const zoomViewport=document.querySelector('#zoomViewport'),zoomScale=document.querySelector('#zoomScale');
 function sizeZoom(){const pixel=zoomViewport.classList.contains('pixel');zoom.style.width=pixel&&zoom.naturalWidth?zoom.naturalWidth/devicePixelRatio+'px':'';zoom.style.height=pixel&&zoom.naturalHeight?zoom.naturalHeight/devicePixelRatio+'px':'';}
 function setPixel(pixel){zoomViewport.classList.toggle('pixel',pixel);zoomScale.setAttribute('aria-pressed',String(pixel));zoomScale.textContent=pixel?'适应预览':'1:1 像素';sizeZoom();}
 zoom.addEventListener('load',sizeZoom);addEventListener('resize',sizeZoom);zoomScale.onclick=()=>setPixel(!zoomViewport.classList.contains('pixel'));
 document.querySelector('#zoomNative').onclick=()=>openNative(active);
 zoom.onclick=e=>interact(e,active);document.querySelector('#refresh').onclick=refresh;document.querySelector('#close').onclick=()=>dialog.close();dialog.onclose=()=>refresh();refresh();setInterval(()=>{if(!document.hidden&&!clicking){if(dialog.open)void refreshHD();else if(!running)refresh();}},n>20?1400:n>8?550:300);
 </script>`;
 let number=0,processing=false,inputFocus;
 const pendingFrames=new Map();
 const captures=new Set();
 const known=targets.map(()=>new Map());
 function getFrame(i,limit){
  const capture=captureFrame(i,limit);captures.add(capture);
  return capture.finally(()=>captures.delete(capture));
 }
 async function captureFrame(i,limit){
  if(targets[i].closed)return {closed:true};
  try{
   const frame=await snapshot(targets[i],limit);if(!frame)return {paused:true};
   const id=++number,history=known[i];history.set(id,{state:frame.state,at:Date.now()});
   while(history.size>12)history.delete(history.keys().next().value);
   const [url]=JSON.parse(frame.state);
   return {id,data:frame.data,url:isNativeStart(url)?'':url,warning:targets[i].warning};
  }catch(e){if(test&&!targets[i].closed)console.error('预览第 '+(i+1)+' 窗：'+e.message);return targets[i].closed?{closed:true}:{paused:true};}
 }
 const svc=createServer(async(req,res)=>{
  const host='127.0.0.1:'+svc.address().port;
  const respond=(code,value)=>{res.statusCode=code;res.setHeader('Content-Type','application/json; charset=utf-8');res.end(JSON.stringify(value));};
  res.setHeader('Cache-Control','no-store');
  res.setHeader('X-Frame-Options','DENY');
  res.setHeader('Content-Security-Policy',"default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; connect-src 'self'; frame-ancestors 'none'");
  if(req.headers.host!==host){res.writeHead(403).end();return;}
  if(req.method==='GET'&&req.url===root){res.setHeader('Content-Type','text/html; charset=utf-8');res.end(html);return;}
  const batchPrefix=root+'/frames/';
  if(req.method==='GET'&&req.url.startsWith(batchPrefix)){
   const i=Number(req.url.slice(batchPrefix.length));
   if(!Number.isInteger(i)||i<0||i%6!==0||i>=targets.length){respond(404,null);return;}
   if(processing||busy.size){respond(200,[]);return;}
   if(!pendingFrames.has(i))pendingFrames.set(i,Promise.all(targets.slice(i,i+6).map((_,j)=>getFrame(i+j,i+j===0?Infinity:targets.length>20?600:960))).finally(()=>pendingFrames.delete(i)));
   respond(200,await pendingFrames.get(i));return;
  }
  if(req.method==='GET'&&req.url.startsWith(root+'/hd/')){
   const i=Number(req.url.slice((root+'/hd/').length));
   if(!Number.isInteger(i)||!targets[i]){respond(404,null);return;}
   respond(200,processing||busy.size?null:await getFrame(i,Infinity));return;
  }
  if(req.method==='POST'&&[root+'/click',root+'/navigate',root+'/show',root+'/keyboard'].includes(req.url)){
   if(req.headers.origin!=='http://'+host||req.headers['content-type']!=='application/json'){respond(403,{error:'仅允许本机总览操作'});return;}
   if(processing||busy.size){respond(409,{error:'上一轮尚未完成，请稍后重试'});return;}
   processing=true;
   try{
    let body='';for await(const buf of req){body+=buf;if(body.length>24000){respond(400,{error:'输入太长'});return;}}
    const {i,id,x,y,url,token,text,key,shift,selectAll}=JSON.parse(body);
    if(req.url===root+'/keyboard'){
     const focus=inputFocus;
     if(!focus||focus.i!==i||focus.token!==token) {respond(409,{error:'请重新点击预览中的输入框'});return;}
     const t=targets[i],current=JSON.parse(await viewState(t));
     if(current[0]!==focus.url||current[1]!==focus.origin){inputFocus=null;respond(409,{error:'网页已切换，请重新点击输入框'});return;}
     if(typeof text==='string'&&text.length>0&&text.length<=4096)await c('Input.insertText',{text},t);
     else if((selectAll===true&&key==='a')||(typeof key==='string'&&Object.hasOwn(previewKeys,key))){
      const modifiers=(shift===true?8:0)+(selectAll===true&&key==='a'?2:0);
      const params={key,windowsVirtualKeyCode:key==='a'?65:previewKeys[key],modifiers};
      const sendKey=async()=>{
       await c('Input.dispatchKeyEvent',{type:'rawKeyDown',...params,...(selectAll===true&&key==='a'?{code:'KeyA',commands:['selectAll']}:key==='Enter'?{commands:['InsertNewline']}: {})},t);
       await c('Input.dispatchKeyEvent',{type:'keyUp',...params},t);
      };
      if(key==='Enter')await withPreviewGuard(t,sendKey);else await sendKey();
     }else{respond(400,{error:'不支持的按键或文本太长'});return;}
     respond(200,{ok:true});return;
    }
    inputFocus=null;
    if(!Number.isInteger(i)||!targets[i]){respond(400,{error:'窗口不存在'});return;}
    if(targets[i].closed){respond(410,{error:'该实例已关闭'});return;}
    if(req.url===root+'/show'){
     if(!Number.isInteger(i)||!targets[i]){respond(400,{error:'窗口不存在'});return;}
     await showNative(i);
     respond(200,{ok:true});return;
    }
    if(req.url===root+'/navigate'){
     if(!Number.isInteger(i)||!targets[i]||typeof url!=='string'||!url.trim()){respond(400,{error:'请输入网址'});return;}
     let destination;
     try{
      const raw=url.trim();
      if(isNativeStart(raw))destination=nativeStart;
      else {
       const parsed=new URL(raw.includes('://')?raw:'https://'+raw);
       if(!['http:','https:'].includes(parsed.protocol)||parsed.username||parsed.password)throw Error();
       destination=parsed.href;
      }
     }catch{respond(400,{error:'请输入有效的 http:// 或 https:// 网址'});return;}
     // Chromium may abandon a screenshot response if its document is replaced mid-capture.
     // While processing is set, the frame endpoints do not start new captures.
     await Promise.allSettled(captures);
     const navigate=async j=>{
      known[j].clear();
      const nav=await c('Page.navigate',{url:destination},targets[j]);
      if(nav.isDownload)throw Error('网址触发下载，未打开网页');
      if(nav.errorText)throw Error(nav.errorText);
     };
     try{await navigate(i);}catch(e){respond(409,{error:'打开网址失败：'+e.message});return;}
     const opened=[i],failed=[];
     const followers=i===0?targets.slice(1).filter(t=>!t.closed):[];
     let next=0,closed=i===0?targets.length-1-followers.length:0;
     await Promise.all(Array.from({length:Math.min(4,followers.length)},async()=>{
      while(next<followers.length){
       const t=followers[next++],j=targets.indexOf(t);
       if(t.closed){closed++;continue;}
       try{await navigate(j);opened.push(j);}
       catch(e){if(t.closed)closed++;else failed.push({i:j,error:e.message});}
      }
     }));
     failed.sort((a,b)=>a.i-b.i);
     respond(200,{ok:true,url:isNativeStart(destination)?'':destination,opened,failed,closed});return;
    }
    if(!Number.isInteger(i)||!targets[i]||!Number.isInteger(id)||![x,y].every(v=>Number.isFinite(v)&&v>=0&&v<1)){respond(400,{error:'点击位置无效'});return;}
    const frame=known[i].get(id),t=targets[i];
    if(!frame||Date.now()-frame.at>60000||frame.state!==await viewState(t)){respond(409,{error:'画面已变化，请等刷新后再点'});return;}
    const [pageUrl,timeOrigin,w,h]=JSON.parse(frame.state);
    const tokenOut=randomUUID();
    const before=sent;
    previewDispatch=i===0;
    await previewClick(t,Math.floor(x*w),Math.floor(y*h));
    if(i===0&&!busy.size&&sent===before)await wait(35);
    inputFocus={i,token:tokenOut,url:pageUrl,origin:timeOrigin};
    if(i===0){await Promise.allSettled(busy);respond(200,{token:tokenOut,followed:sent-before,skipped:targets.slice(1).filter(t=>!t.closed).length-(sent-before),followers:targets.slice(1).filter(t=>!t.closed).length});}
    else respond(200,{token:tokenOut,followed:0,skipped:0});
   }catch(e){respond(409,{error:'点击未完成：'+e.message});}
   finally{processing=false;previewDispatch=false;}
   return;
  }
  res.writeHead(404).end();
 });
 await new Promise((resolve,reject)=>{svc.once('error',reject);svc.listen(0,'127.0.0.1',resolve);});
 return {svc,url:'http://127.0.0.1:'+svc.address().port+root};
}

function stopOverview(){
 if(!overview)return;
 const {svc}=overview;
 overview=null;
 svc.close();
 svc.closeAllConnections();
}
function closeInstance(t){
 if(t.closed)return;
 t.closed=true;
 if(t===master)enabled=false;
 if(!t.browser.closed)void t.browser.send('Browser.close').catch(()=>{});
}
async function showNative(i){
 const t=targets[i],win=wins[i];
 if(!t||t.closed)throw Error('该实例已关闭');
 if(t.manual){await c('Page.bringToFront',{},t);return;}
 t.manual=true;
 try{
  await c('Runtime.evaluate',{expression:'globalThis.__syncBackgroundRestore?.()',returnByValue:true},t);
  await c('Page.removeScriptToEvaluateOnNewDocument',{identifier:t.guardId},t);
  await bounds(win,{left:32,top:32,width:Math.min(park.width,1400),height:850});
  await bounds(win,{windowState:'maximized'});
  await c('Page.bringToFront',{},t);
 }catch(error){closeInstance(t);throw error;}
}
async function restoreBackground(){
 const targetId=overview?.targetId;
 stopOverview();
 if(targetId&&paneBrowser&&!paneBrowser.closed)await paneBrowser.send('Target.closeTarget',{targetId});
}
async function openOverview(){
 if(overview)return overview;
 paneBrowser??=launchBrowser();
 const browser=paneBrowser;
 overview=await startOverview();
 const {targetId}=await browser.send('Target.createTarget',{url:overview.url,newWindow:true,left:16,top:16,width:1100,height:750});
 const {windowId}=await browser.send('Browser.getWindowForTarget',{targetId});
 await bounds({browser,windowId},{windowState:'maximized'});
 const {sessionId}=await browser.send('Target.attachToTarget',{targetId,flatten:true});
 Object.assign(overview,{targetId,windowId,paneSessionId:sessionId});
 await c('Page.bringToFront',{},{browser,sessionId});
 return overview;
}
async function runHotkeys(){
 const input=process.stdin;
 if(!input.isTTY)return new Promise(resolve=>paneBrowser.onStop=resolve);
 emitKeypressEvents(input);
 const wasRaw=input.isRaw;
 input.setRawMode(true);
 let onKey, onEnd, timer;
 try{
  console.log('总览已打开。按 Q 或 Ctrl+C 退出。');
  await new Promise(resolve=>{
   onEnd=resolve;
   onKey=(_,key)=>{if(key?.name==='q'||(key?.ctrl&&key.name==='c'))resolve();};
   input.on('keypress',onKey);input.once('end',onEnd);input.resume();
   timer=setInterval(async()=>{
    if(paneBrowser.closed){resolve();return;}
    try{const {targetInfos}=await paneBrowser.send('Target.getTargets');if(!targetInfos.some(t=>t.targetId===overview?.targetId))resolve();}catch{resolve();}
   },1000);
  });
 }finally{clearInterval(timer);input.off('keypress',onKey);input.off('end',onEnd);input.setRawMode(wasRaw);input.pause();}
}

try{
 let browserKey=args.find(x=>x.startsWith('--browser='))?.split('=')[1]?.toLowerCase();
 if(!browserKey&&!test){const choice=(await rl.question('选择浏览器：1 Chrome 无痕（默认），2 Edge InPrivate：')).trim().toLowerCase();browserKey=({'1':'chrome','2':'edge','':'chrome'})[choice]||choice;}
 browserKey??='chrome';
 selected=Object.hasOwn(options,browserKey)?options[browserKey]:null;
 if(!selected)throw Error('请选择 1（Chrome）或 2（Edge）');
 exe=installRoots.map(path=>join(path,...selected.parts)).find(existsSync);
 if(!exe)throw Error('未找到 '+selected.name);
 if(browserKey==='edge')nativeStart='edge://newtab/';
 let url,n;
 if(test && args.includes('--test-blank')){url=resolveInput('');n=Number(args.find(x=>x.startsWith('--count='))?.split('=')[1]||3);}
 else if(test && testHtml){url=resolveInput(testHtml);n=Number(args.find(x=>x.startsWith('--count='))?.split('=')[1]||3);}
 else if(test){server=createServer((req,res)=>{res.setHeader('content-type','text/html');res.end('<title>Local click test</title><button id="test" style="margin:40px;padding:20px" onclick="document.querySelector(\'output\').textContent=++window.n">Test</button><output>0</output><script>window.n=0</script>');});await new Promise(r=>server.listen(0,'127.0.0.1',r));url=`http://127.0.0.1:${server.address().port}/`;n=Number(process.argv.find(x=>x.startsWith('--count='))?.split('=')[1]||3);}
 else {url=nativeStart;n=Number((await rl.question('总窗口数（含主窗口，2～50，默认 5）：')).trim()||5);rl.close();}
 if(!Number.isInteger(n)||n<2||n>50)throw Error('窗口数须为 2～50。');
 const startedAt=performance.now();
 const initWindow=async(i,metrics)=>{
  const browser=launchBrowser(true);
  let page;
  for(let j=0;j<80&&!page;j++){
   page=(await browser.send('Target.getTargets')).targetInfos.find(t=>t.type==='page'&&isNativeStart(t.url));
   if(!page)await wait(80);
  }
  if(!page?.browserContextId)throw Error('找不到后台无痕窗口');
  const {targetId,browserContextId}=page;
  const {sessionId}=await browser.send('Target.attachToTarget',{targetId,flatten:true});
  const target={browser,sessionId,targetId,browserContextId,manual:false,closed:false};
  browser.onStop=()=>{target.closed=true;if(target===master)enabled=false;};
  browser.onEvent=m=>{
   if(m.method==='Target.targetDestroyed'&&m.params.targetId===targetId){closeInstance(target);return;}
   if(!target.manual&&m.method==='Target.targetCreated'){
    const info=m.params.targetInfo;
    if(info.type==='page'&&info.targetId!==targetId&&info.browserContextId===browserContextId){
     target.warning='网站尝试打开额外窗口，已阻止';
     void browser.send('Target.closeTarget',{targetId:info.targetId}).catch(()=>{});
    }
   }
  };
  await browser.send('Target.setDiscoverTargets',{discover:true});
  const {windowId,bounds:initial}=await browser.send('Browser.getWindowForTarget',{targetId});
  const win={browser,windowId};
  if(initial.left+initial.width>-8000||initial.top+initial.height>-8000)throw Error('浏览器没有在桌面外创建窗口，已停止启动');
  const source=`(()=>{if(globalThis.__syncBackgroundRestore)return;const undo=(${installPreviewGuard})(true),focus=window.focus;const noFocus=()=>{};window.focus=noFocus;globalThis.__syncBackgroundRestore=()=>{undo();if(window.focus===noFocus)window.focus=focus;delete globalThis.__syncBackgroundRestore;};})()`;
  target.guardId=(await c('Page.addScriptToEvaluateOnNewDocument',{source},target)).identifier;
  if(metrics)await c('Emulation.setDeviceMetricsOverride',metrics,target);
  if(url!==nativeStart){const nav=await c('Page.navigate',{url},target);if(nav.errorText)throw Error('页面无法打开：'+nav.errorText);}
  for(let j=0;j<60;j++){
   const r=await c('Runtime.evaluate',{expression:'location.href',returnByValue:true},target).catch(()=>null);
   if(url===nativeStart?isNativeStart(r?.result?.value):r?.result?.value===url)break;
   if(j===59)throw Error('后台页面未就绪');
   await wait(60);
  }
  if(url===nativeStart)await c('Runtime.evaluate',{expression:source},target);
  targets[i]=target;
  wins[i]=win;
  return target;
 };
 master=await initWindow(0);
 let size,lastSize;
 for(let j=0;j<50&&!size;j++){
  const {result}=await c('Runtime.evaluate',{expression:'[innerWidth,innerHeight,devicePixelRatio]',returnByValue:true},master).catch(()=>({}));
  if(result?.value?.[0]>0&&result.value[1]>0){
   if(JSON.stringify(lastSize)===JSON.stringify(result.value))size=result.value;
   lastSize=result.value;
  }
  if(!size)await wait(100);
 }
 if(!size)throw Error('无法获取主窗口尺寸');
 const metrics={width:size[0],height:size[1],deviceScaleFactor:size[2],mobile:false};
 const concurrency=Math.min(n-1,4);
 let next=1,ready=1,startFailure;
 if(!test)console.log(`正在启动独立无痕窗口：1/${n}（最多 ${concurrency} 个跟随窗口同时启动）`);
 await Promise.all(Array.from({length:concurrency},async()=>{
  while(!startFailure&&next<n){
   const i=next++;
   try{
    await initWindow(i,metrics);
    ready++;
    if(!test&&(ready%5===0||ready===n))console.log(`已启动 ${ready}/${n}`);
   }catch(e){startFailure??=Error(`第 ${i+1} 个窗口启动失败：${e.message}`);}
  }
 }));
 if(startFailure)throw startFailure;
 const frame=(await c('Page.getFrameTree',{},master)).frameTree.frame.id;const worldName='LocalClickSyncWorld';await c('Runtime.enable',{},master);await c('Runtime.addBinding',{name:'__mirrorClick',executionContextName:worldName},master);await c('Page.addScriptToEvaluateOnNewDocument',{source:hook,worldName},master);const {executionContextId}=await c('Page.createIsolatedWorld',{frameId:frame,worldName},master);const setup=await c('Runtime.evaluate',{expression:hook+';typeof __mirrorClick',contextId:executionContextId,returnByValue:true},master);if(setup.result.value!=='function')throw Error('主窗口监听未就绪');enabled=true;
 const startupSeconds=((performance.now()-startedAt)/1000).toFixed(1);
 if(test)console.log(`READY_MS=${Math.round(performance.now()-startedAt)}`);
 if(test&&args.includes('--test-blank')){
  server=createServer((req,res)=>{res.setHeader('Content-Type','text/html');res.end('<title>'+ (req.url==='/a'?'Page A':'Page B')+'</title>');});
  await new Promise(r=>server.listen(0,'127.0.0.1',r));
  const base='http://127.0.0.1:'+server.address().port;
  const states=await Promise.all(targets.map(viewState));
  if(states.some(state=>!isNativeStart(JSON.parse(state)[0]))||new Set(targets.map(t=>t.browserContextId)).size!==n)throw Error('原生无痕新标签页未正确启动：'+states);
  let pageText;
  for(let j=0;j<60;j++){
   pageText=await c('Runtime.evaluate',{expression:'document.body?.innerText',returnByValue:true},master);
   if(/无痕|incognito|inprivate/i.test(pageText.result.value||''))break;
   await wait(100);
  }
  if(!/无痕|incognito|inprivate/i.test(pageText.result.value||''))throw Error('未找到原生隐私欢迎内容：'+pageText.result.value);
  console.log('原生页面通过：'+pageText.result.value.split('\n')[0]);
  const {targetId}=await openOverview();
  const {sessionId}=await paneBrowser.send('Target.attachToTarget',{targetId,flatten:true});
  const pane={browser:paneBrowser,sessionId};
  const evaluate=async expression=>(await c('Runtime.evaluate',{expression,returnByValue:true},pane)).result.value;
  for(let j=0;j<40&&!await evaluate("!!document.querySelectorAll('article button')[0]");j++)await wait(100);
  for(let j=0;j<100;j++){
   if(await evaluate(`[...document.querySelectorAll('article img')].every(i=>i.naturalWidth>0)&&document.querySelectorAll('article img').length===${n}`))break;
   if(j===99)throw Error('原生无痕页截图未显示在总览');
   await wait(100);
  }
  if(await evaluate("[...document.querySelectorAll('article .location input')].filter(i=>i.offsetWidth>0&&i.offsetHeight>0).length")!==n)throw Error('部分窗口缺少可见网址栏');
  for(const target of targets){
   const result=await c('Runtime.evaluate',{expression:`(()=>{globalThis.__clickProbe=0;const b=document.createElement('button');b.id='syncProbe';b.textContent='Local test';Object.assign(b.style,{position:'fixed',zIndex:2147483647,top:'24px',left:'24px',padding:'18px'});b.onclick=()=>++globalThis.__clickProbe;document.body.prepend(b);})()`},target);
   if(result.exceptionDetails)throw Error('无法放置隐私页点击测试按钮');
  }
  const probeCounts=()=>Promise.all(targets.map(async t=>(await c('Runtime.evaluate',{expression:'__clickProbe',returnByValue:true},t)).result.value));
  for(const i of [n-1,0]){
   const [u,v]=(await c('Runtime.evaluate',{expression:"(()=>{const r=document.querySelector('#syncProbe').getBoundingClientRect();return [(r.x+r.width/2)/innerWidth,(r.y+r.height/2)/innerHeight]})()",returnByValue:true},targets[i])).result.value;
   const coords=await evaluate(`(()=>{const img=document.querySelectorAll('article img')[${i}];if(${i}===0)scrollTo(0,0);else{img.scrollIntoView({block:'start'});scrollBy(0,-document.querySelector('header').offsetHeight-12);}const r=img.getBoundingClientRect(),f=Math.min(r.width/img.naturalWidth,r.height/img.naturalHeight),w=img.naturalWidth*f,h=img.naturalHeight*f;return [r.x+(r.width-w)/2+${u}*w,r.y+(r.height-h)/2+${v}*h]})()`);
   await click(pane,...coords);
   const expected=targets.map((_,j)=>i===0?(j===n-1?2:1):(j===n-1?1:0));
   for(let j=0;j<50;j++){
    if(JSON.stringify(await probeCounts())===JSON.stringify(expected))break;
    if(j===49)throw Error('隐私页原地点击失败：'+JSON.stringify(await probeCounts())+'；'+await evaluate("document.querySelector('#feedback').textContent"));
    await wait(100);
   }
   if(targets.some(t=>t.manual)||!await evaluate('!document.hidden'))throw Error('总览点击不应打开真实窗口');
  }
  console.log('原生隐私页通过：总览内单点跟随窗，再点主窗；计数 '+await probeCounts()+'，未打开真实窗口。');
  {
   const inputSetup=await c('Runtime.evaluate',{expression:`(()=>{const input=document.createElement('input');input.id='keyboardProbe';Object.assign(input.style,{position:'fixed',zIndex:2147483647,top:'86px',left:'24px'});document.body.prepend(input);window.__entered=false;input.onkeydown=e=>{if(e.key==='Enter')window.__entered=true;};const r=input.getBoundingClientRect();return [(r.x+r.width/2)/innerWidth,(r.y+r.height/2)/innerHeight];})()`,returnByValue:true},master);
   const [u,v]=inputSetup.result.value;
   const coords=await evaluate(`(()=>{scrollTo(0,0);const img=document.querySelector('article img'),r=img.getBoundingClientRect(),f=Math.min(r.width/img.naturalWidth,r.height/img.naturalHeight),w=img.naturalWidth*f,h=img.naturalHeight*f;return [r.x+(r.width-w)/2+${u}*w,r.y+(r.height-h)/2+${v}*h];})()`);
   await click(pane,...coords);
   if(!await evaluate("document.activeElement.matches('.keySink')"))throw Error('预览没有接收键盘焦点');
   await c('Input.insertText',{text:'abc'},pane);
   await evaluate(`(()=>{const sink=document.activeElement;sink.dispatchEvent(new CompositionEvent('compositionstart'));sink.dispatchEvent(new CompositionEvent('compositionend',{data:'中文'}));})()`);
   const key=async (key,windowsVirtualKeyCode,modifiers=0)=>{for(const type of ['rawKeyDown','keyUp'])await c('Input.dispatchKeyEvent',{type,key,windowsVirtualKeyCode,modifiers},pane);};
   await key('Backspace',8);
   await key('Enter',13);
   const value=async ()=>(await c('Runtime.evaluate',{expression:"[document.querySelector('#keyboardProbe').value,__entered]",returnByValue:true},master)).result.value;
   for(let j=0;j<50;j++){
    if(JSON.stringify(await value())==='["abc中",true]')break;
    if(j===49)throw Error('预览键盘输入失败：'+JSON.stringify(await value())+'；'+await evaluate("document.querySelector('#feedback').textContent"));
    await wait(100);
   }
   await key('a',65,2);await c('Input.insertText',{text:'已替换'},pane);
   for(let j=0;j<50;j++){
    if((await value())[0]==='已替换')break;
    if(j===49)throw Error('预览键盘 Ctrl+A 未替换文字：'+JSON.stringify(await value()));
    await wait(100);
   }
   console.log('预览键盘通过：英文输入、模拟中文输入法上屏、退格、Enter、Ctrl+A 替换。');
  }
  const submitAddress=async (i,path,zoomed=false)=>{
   const selector=zoomed?'#zoomBar .location':'article .location',index=zoomed?0:i;
   if(!await evaluate(`(()=>{const form=document.querySelectorAll(${JSON.stringify(selector)})[${index}];const input=form?.querySelector('input');if(!input?.getBoundingClientRect().width||input.disabled)return false;input.value=${JSON.stringify(base+path)};form.requestSubmit();return true})()`))throw Error('总览网址输入未打开');
  };
  const expectAddress=async (paths,message)=>{
   const expected=paths.map(path=>path===null?null:base+path);
   for(let j=0;j<100;j++){
    const actual=await Promise.all(targets.map(async t=>t.closed?null:JSON.parse(await viewState(t))[0]));
    const displayed=await evaluate("[...document.querySelectorAll('article .location input')].map(i=>i.disabled?null:i.value)");
    const feedback=await evaluate("document.querySelector('#feedback').textContent");
    if(JSON.stringify(actual)===JSON.stringify(expected)&&JSON.stringify(displayed)===JSON.stringify(expected)&&feedback.includes(message))return;
    if(j===99)throw Error('导航检查失败：'+JSON.stringify({actual,displayed,expected,feedback,message}));
    await wait(100);
   }
  };
  await submitAddress(0,'/a');
  await expectAddress(targets.map(()=>'/a'),'同步导航 '+n+'/'+n);
  await submitAddress(n-1,'/b');
  await expectAddress(targets.map((_,i)=>i===n-1?'/b':'/a'),'发起导航');
  await evaluate("document.querySelector('article .enlarge').click()");
  await submitAddress(0,'/b',true);
  for(let j=0;!(await evaluate("document.querySelector('#zoomNavStatus').textContent")).includes('同步导航 '+n+'/'+n);j++){
   if(j===99)throw Error('放大主窗未同步导航：'+await evaluate("document.querySelector('#zoomNavStatus').textContent"));
   await wait(100);
  }
  await evaluate("document.querySelector('dialog').close()");
  await expectAddress(targets.map(()=>'/b'),'同步导航 '+n+'/'+n);
  const urls=(await Promise.all(targets.map(viewState))).map(state=>JSON.parse(state)[0]);
  for(let j=0;!await evaluate("[...document.querySelectorAll('article img')].every(i=>i.complete&&i.naturalWidth>0)");j++){
   if(j===149)throw Error('导航后预览画面未恢复：'+JSON.stringify(await evaluate("({hidden:document.hidden,open:dialog.open,running,clicking,again,hdPending,status:status.textContent,images:[...document.querySelectorAll('article img')].map(i=>[i.complete,i.naturalWidth,i.dataset.frame,i.alt])})")));
   await wait(100);
  }
  const parked=(await Promise.all(wins.map(({browser,windowId})=>browser.send('Browser.getWindowBounds',{windowId})))).every(({bounds})=>bounds.left<-8000&&bounds.top<-8000);
  if(!parked||targets.some(t=>t.manual)||!await evaluate('!document.hidden'))throw Error('地址同步不应打开真实窗口');
  const height=await evaluate("Math.round(document.querySelector('article img').getBoundingClientRect().height/innerHeight*100)");
  const wide=await evaluate("(()=>{const img=document.querySelector('article img');return Math.abs(img.width/img.height-img.naturalWidth/img.naturalHeight)<0.025;})()");
  if(!wide||height<40)throw Error('主窗口预览比例不正确');
  console.log('主窗和放大主窗同步网址、跟随窗单独开网址通过：'+JSON.stringify({urls,heightPercent:height}));
  {
   const {bounds:bb}=await paneBrowser.send('Browser.getWindowBounds',{windowId:overview.windowId});
   if(bb.windowState!=='maximized'||paneBrowser.proc.pid===master.browser.proc.pid)throw Error('总览须由独立进程最大化打开');
   for(const i of [n-1,0]){
    const t=targets[i],expected=JSON.parse(await viewState(t))[0];
    await c('Runtime.evaluate',{expression:'window.__manualProbe=42',returnByValue:true},t);
    await evaluate(`document.querySelectorAll('article .native')[${i}].click()`);
    for(let j=0;j<60;j++){
     const normal=(await t.browser.send('Browser.getWindowBounds',{windowId:wins[i].windowId})).bounds;
     if(normal.windowState==='maximized'&&normal.left>-8000)break;
     if(j===59)throw Error('手动打开没有把真实窗口移回桌面：'+JSON.stringify(normal));
     await wait(100);
    }
    const [actual,probe]=(await c('Runtime.evaluate',{expression:'[location.href,window.__manualProbe]',returnByValue:true},t)).result.value;
    if(actual!==expected||probe!==42)throw Error('手动打开没有保留原会话');
    await t.browser.send('Target.closeTarget',{targetId:t.targetId}).catch(()=>{});
    await c('Page.bringToFront',{},pane);
    for(let j=0;j<60;j++){
     if(await evaluate(`document.querySelectorAll('article label')[${i}].textContent.includes('已关闭')`))break;
     if(j===59)throw Error('关闭实例没有更新卡片');
     await wait(100);
    }
    if(i===n-1){
     await submitAddress(0,'/a');
     await expectAddress(targets.map((_,j)=>j===n-1?null:'/a'),'同步导航 '+(n-1)+'/'+(n-1)+' 窗（已关闭 1 窗，已跳过）');
     console.log('主窗同步网址跳过已关闭实例：通过。');
    }
   }
   if(enabled||!await evaluate("document.querySelectorAll('article img')[1].naturalWidth>0"))throw Error('关闭主窗后其余实例未独立工作');
   console.log('独立总览、手动打开保留原页、关闭主窗后其余卡片存活：通过。');
  }
  await restoreBackground();
 }
 else if(test){
  await wait(900);
  const contexts=await Promise.all(targets.map(async t=>{const pages=(await t.browser.send('Target.getTargets')).targetInfos.filter(x=>x.type==='page');if(pages.length!==1||pages[0].targetId!==t.targetId||pages[0].browserContextId!==t.browserContextId)throw Error('窗口或无痕会话检查失败');return t.browserContextId;}));
  if(new Set(contexts).size!==n||new Set(targets.map(t=>t.browser.proc.pid)).size!==n)throw Error('浏览器未独立启动');
  const states=(await Promise.all(wins.map(({browser,windowId})=>browser.send('Browser.getWindowBounds',{windowId})))).map(x=>x.bounds.windowState);
  const evalIn=async (t,expression)=>{const r=await c('Runtime.evaluate',{expression,returnByValue:true},t);if(r.exceptionDetails)throw Error('测试 JavaScript 失败');return r.result.value;};
  if((await Promise.all(targets.map(t=>evalIn(t,'location.href')))).some(x=>x!==url))throw Error('目标页未在所有窗口加载');
  await Promise.all(targets.map((t,i)=>evalIn(t,`localStorage.setItem('__sync_isolation_probe',${JSON.stringify(String(i))})`)));
  const tokens=await Promise.all(targets.map(t=>evalIn(t,"localStorage.getItem('__sync_isolation_probe')")));
  await Promise.all(targets.map(t=>evalIn(t,"localStorage.removeItem('__sync_isolation_probe')")));
  if(tokens.some((x,i)=>x!==String(i)))throw Error('localStorage 隔离测试失败');
  const lottery=args.includes('--test-lottery');
  const expr=lottery?"localStorage.getItem('daily-luck-browser-once-v1')":'window.n';
  const getCounts=()=>Promise.all(targets.map(t=>evalIn(t,expr)));
  const before=await getCounts();
  const lotteryOverview=lottery&&args.includes('--test-overview');
  const [x,y]=lottery?await evalIn(master,"(()=>{const r=document.querySelector('#draw').getBoundingClientRect();return [r.x+r.width/2,r.y+r.height/2]})()"): [65,65];
  let after=before;
  if(!lotteryOverview){
   await click(master,x,y);for(let i=0;i<50&&sent+failed===0;i++)await wait(100);
   after=await getCounts(); for(let i=0;i<50&&after.some(x=>lottery?x===null:x===0);i++){await wait(100);after=await getCounts();}
  }
  const backgroundSync={sent,failed};
  if(args.includes('--test-overview')){
   for(let cycle=0;cycle<2;cycle++){
    const {targetId}=await openOverview();
    const {sessionId}=await paneBrowser.send('Target.attachToTarget',{targetId,flatten:true});
    const pane={browser:paneBrowser,sessionId};
    let rendered;
    for(let i=0;i<(n>20?480:100);i++){
     rendered=await evalIn(pane,`({title:document.title,status:document.querySelector('#status')?.textContent,visible:!document.hidden,frames:[...document.images].filter(i=>i.naturalWidth>0&&i.closest('article')).length,grid:!!document.querySelector('main')&&getComputedStyle(document.querySelector('main')).display==='grid'})`);
     if(rendered.visible&&rendered.grid&&rendered.frames===n)break;
     await wait(200);
    }
    if(!rendered.visible||!rendered.grid||rendered.frames!==n||rendered.title!==selected.name+' 窗口总览')throw Error('浏览器总览未渲染：'+JSON.stringify(rendered));
    if(cycle===0){
     const thumbWidth=await evalIn(pane,"document.querySelectorAll('article img')[1].naturalWidth");
     const layout=await evalIn(pane,"({cols:getComputedStyle(document.querySelector('main')).getPropertyValue('--cols').trim(),height:document.querySelectorAll('article img')[1].height})");
     const zoom=await evalIn(pane,`(()=>{document.querySelectorAll('article .enlarge')[1].click();return document.querySelector('dialog').open})()`);
     if(!zoom)throw Error('放大预览未打开');
     let hdWidth=0;
     for(let i=0;i<80;i++){hdWidth=await evalIn(pane,"document.querySelector('#zoom').naturalWidth");if(hdWidth>thumbWidth)break;await wait(150);}
     if(hdWidth<=thumbWidth)throw Error('高清预览未升级：'+hdWidth+'/'+thumbWidth);
     const pixelRatio=await evalIn(pane,`(()=>{document.querySelector('#zoomScale').click();const image=document.querySelector('#zoom');const ratio=image.getBoundingClientRect().width*devicePixelRatio/image.naturalWidth;document.querySelector('#zoomScale').click();return ratio;})()`);
     if(Math.abs(pixelRatio-1)>0.01)throw Error('1:1 像素显示比例错误：'+pixelRatio);
     console.log('布局、高清预览、1:1 像素显示通过：'+JSON.stringify({n,...layout,thumbWidth,hdWidth,pixelRatio}));
     {
      const previewClick=async (selector,index,expected)=>{
       const t=targets[index];
       const [u,v]=await evalIn(t,`(()=>{const r=document.querySelector('${lottery?'#draw':'#test'}').getBoundingClientRect();return [(r.x+r.width/2)/innerWidth,(r.y+r.height/2)/innerHeight]})()`);
       const point=await evalIn(pane,`(()=>{const el=document.querySelector(${JSON.stringify(selector)});el.scrollIntoView({block:'nearest'});const r=el.getBoundingClientRect(),fit=Math.min(r.width/el.naturalWidth,r.height/el.naturalHeight);const w=el.naturalWidth*fit,h=el.naturalHeight*fit;return [r.x+(r.width-w)/2+${u}*w,r.y+(r.height-h)/2+${v}*h]})()`);
       await click(pane,...point);
       let messages;
       for(let i=0;i<140;i++){
        messages=await evalIn(pane,"document.querySelector('#feedback').textContent");
        if(messages.includes(expected))return;
        await wait(100);
       }
       throw Error('预览点击未确认：'+messages);
      };
      if(lottery){
       await evalIn(pane,"document.querySelector('dialog').close()");
       await previewClick('article:first-child img',0,'跟随 '+(n-1)+'/'+(n-1));
       for(let i=0;i<120;i++){after=await getCounts();if(after.every(x=>x==='win'||x==='miss'))break;await wait(100);}
       if(sent!==n-1||failed||after.some(x=>x!=='win'&&x!=='miss'))throw Error('总览抽奖未全部完成');
       console.log('从总览点击抽奖通过：'+after.length+' 个窗口各自保存了结果。');
      }else{
      await previewClick('#zoom',1,'已单独点击 02');
      const single=await getCounts();
      if(single.some((value,i)=>value!==(i===1?2:1)))throw Error('从窗口预览不应广播：'+single);
      await evalIn(pane,"document.querySelector('dialog').close()");
      await previewClick('article:first-child img',0,'跟随 '+(n-1)+'/'+(n-1));
      const all=await getCounts();
      if(all.some((value,i)=>value!==single[i]+1))throw Error('主窗口预览没有同步各窗：'+all);
      console.log('预览点击通过：单独点击后 '+single+'；主窗口点击后 '+all);
      }
     }
    }
    if(cycle===1&&!lottery){
     for(const mode of ['link','form','script']){
     if(mode!=='link'){
      await Promise.all(targets.map(t=>c('Page.navigate',{url},t)));
      for(let j=0;j<50;j++){
       if((await Promise.all(targets.map(t=>evalIn(t,"location.href==="+JSON.stringify(url)+"&&!!document.querySelector('#test')").catch(()=>false)))).every(Boolean))break;
       if(j===49)throw Error('测试未返回起始页');
       await wait(100);
      }
     }
     const priorFrame=await evalIn(pane,"Number(document.querySelector('article img').dataset.frame)");
     const destination=new URL('/opened-from-preview-'+mode,url).href;
     const markup=mode==='link'?`<a id=open-tab href="${destination}" target=_blank>Open</a>`:mode==='form'?`<form action="${destination}" target=_blank><button id=open-tab type=submit>Search</button></form>`:`<button id=open-tab onclick="window.open('${destination}','_blank')">Open</button>`;
     await Promise.all(targets.map(t=>evalIn(t,`(()=>{document.querySelector('#test').outerHTML=${JSON.stringify(markup)};Object.assign(document.querySelector('#open-tab').style,{position:'fixed',left:'32px',top:'32px',padding:'12px'});})();`)));
     for(let j=0;j<50;j++){
      if(await evalIn(pane,`(()=>{const i=document.querySelector('article img');return i.complete&&Number(i.dataset.frame)>${priorFrame};})()`))break;
      if(j===49)throw Error('测试预览未刷新');
      await wait(100);
     }
     const [u,v]=await evalIn(master,"(()=>{const r=document.querySelector('#open-tab').getBoundingClientRect();return [(r.x+r.width/2)/innerWidth,(r.y+r.height/2)/innerHeight];})()");
     const point=await evalIn(pane,`(()=>{scrollTo(0,0);const img=document.querySelector('article img'),r=img.getBoundingClientRect(),f=Math.min(r.width/img.naturalWidth,r.height/img.naturalHeight),w=img.naturalWidth*f,h=img.naturalHeight*f;return [r.x+(r.width-w)/2+${u}*w,r.y+(r.height-h)/2+${v}*h];})()`);
     await click(pane,...point);
     let urls;
     for(let i=0;i<50;i++){
      urls=await Promise.all(targets.map(t=>evalIn(t,'location.href').catch(()=>null)));
      if((mode==='link'?urls:[urls[0]]).every(x=>x&&new URL(x).pathname===new URL(destination).pathname))break;
      if(i===49)throw Error('新标签链接未在预览原地打开：'+JSON.stringify(urls));
      await wait(100);
     }
     for(const t of targets){
      const pages=(await t.browser.send('Target.getTargets')).targetInfos.filter(x=>x.type==='page'&&x.browserContextId===t.browserContextId);
      if(pages.length!==1)throw Error('新标签链接打开了额外标签页');
     }
     if(!await evalIn(pane,'document.hasFocus()'))throw Error('总览失去前台焦点');
     console.log(mode+'：原标签内跳转，未产生新标签，总览保持焦点。');
     }
    }
    await restoreBackground();
    const statesAfter=(await Promise.all(wins.map(({browser,windowId})=>browser.send('Browser.getWindowBounds',{windowId})))).map(x=>x.bounds.windowState);
    const {targetInfos}=await paneBrowser.send('Target.getTargets');
    if(statesAfter.some(x=>x!=='normal')||targetInfos.some(t=>t.targetId===targetId))throw Error('关闭总览后未恢复后台');
    console.log('总览切换通过：'+JSON.stringify({cycle:cycle+1,...rendered,statesAfter}));
   }
  }
  console.log(JSON.stringify({independentContexts:contexts.length,storageIsolated:true,states,before,after,...(lotteryOverview?{sent,failed}:backgroundSync)}));
  if(states.some(x=>x!=='normal')||before.some(x=>x!==(lottery?null:0))||after.some(x=>lottery?!['win','miss'].includes(x):x!==1)||(!lotteryOverview&&(backgroundSync.sent!==n-1||backgroundSync.failed)))throw Error('无痕窗口或同步测试未通过');
 }
 else {
  console.log(`已打开 ${n} 个互相隔离的 ${selected.name} ${selected.privateMode} 实例：1 个主窗口，${n-1} 个跟随窗口。启动耗时 ${startupSeconds} 秒。默认打开最大化预览；只有预览中的「打开真实窗口」会显示原浏览器。同步范围是同页普通左键，不包括地址栏或浏览器菜单。`);
  await openOverview();
  await runHotkeys();
 }
}catch(e){console.error('错误：'+e.message);process.exitCode=1;}
finally{
 enabled=false;rl?.close();stopOverview();server?.close();
 await Promise.all(browsers.map(async b=>{
  const {proc,dir}=b;
  if(proc.pid&&proc.exitCode===null){
   void b.send('Browser.close').catch(()=>{});
   for(let i=0;i<40&&proc.exitCode===null&&proc.signalCode===null;i++)await wait(100);
   if(proc.exitCode===null&&proc.signalCode===null)proc.kill();
  }
  try{rmSync(dir,{recursive:true,force:true,maxRetries:8,retryDelay:250});}catch{console.error('临时目录未能清理：'+dir);}
 }));
}




