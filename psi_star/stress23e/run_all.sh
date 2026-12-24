#!/bin/sh
cd "$(dirname "$0")"
{ python3 p1.py 100000 1000000 2000 2000; python3 p2.py 100000 200000; python3 p3.py; } 2>&1 | grep -v "^PARI stack" > run_log.txt
