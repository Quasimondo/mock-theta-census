#!/bin/sh
# Round 23a: all blocks, output to run_log.txt (about 50 minutes on two cores)
cd "$(dirname "$0")"
{
python3 p1.py a b
python3 p1.py c c2
python3 p1.py scan
python3 p2.py ctrl t294 t285
python3 p2.py t296ctl t296
python3 p3.py t282 t287 t288
python3 p4.py t289 t290 t271 t272
} > run_log.txt 2>&1
