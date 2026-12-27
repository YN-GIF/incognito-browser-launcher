@echo off
setlocal
chcp 65001 >nul
where node.exe >nul 2>&1
if errorlevel 1 (
  echo 找不到 Node.js。请安装 Node.js 24 LTS，确认 node 已加入 PATH 后再运行。
  echo https://nodejs.org/
  pause
  exit /b 1
)
node.exe "%~dp0Chrome-Click-Sync.mjs" %*
set "status=%errorlevel%"
if not "%status%"=="0" pause
exit /b %status%
