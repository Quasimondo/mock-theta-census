#!/bin/sh
cd "$(dirname "$0")"
{ python3 p1.py; python3 -c "import p1; p1.block_243_window()"; python3 p3.py; } > run_log.txt 2>&1
