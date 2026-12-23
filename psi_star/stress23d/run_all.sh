#!/bin/sh
cd "$(dirname "$0")"
{ python3 p1.py 3 31; python3 p1.py 33 99; python3 p1.py 101 151; python3 p1.py 153 199; python3 p1.py 201 221; python3 p2.py; python3 p3.py t291 t292; python3 trace_ideal.py; } > run_log.txt 2>&1
