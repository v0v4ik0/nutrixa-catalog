@echo off
rem ============================================================================
rem  Nutrixa catalog price agent - scheduled launcher (Windows Task Scheduler)
rem    Program/script : D:\android\NutrixaCatalog\run_agent.bat
rem    Start in       : D:\android\NutrixaCatalog
rem  Optional args are passed through, e.g.: run_agent.bat --dry-run
rem ============================================================================
setlocal enableextensions

rem Always work from the directory that contains this .bat file
cd /d "%~dp0"
if errorlevel 1 (
    echo [ERROR] Cannot switch to script directory: %~dp0
    exit /b 1
)

set "PYTHON=python"
where %PYTHON% >nul 2>nul
if errorlevel 1 (
    if exist "%~dp0.venv\Scripts\python.exe" (
        set "PYTHON=%~dp0.venv\Scripts\python.exe"
    ) else (
        echo [ERROR] Python not found in PATH. Install Python 3 or create .venv
        exit /b 1
    )
)

echo [%date% %time%] Starting Nutrixa agent: %PYTHON% price_agent.py %*
%PYTHON% price_agent.py %*

set "EXITCODE=%ERRORLEVEL%"
if not "%EXITCODE%"=="0" (
    echo [%date% %time%] Agent failed with exit code %EXITCODE%, see agent.log
) else (
    echo [%date% %time%] Agent finished successfully
)

exit /b %EXITCODE%
