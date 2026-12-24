#!/bin/sh
# Round 24b: all blocks in order; output in run_log.txt
cd "$(dirname "$0")"
{
python3 recipe_check.py
python3 p1.py const prec radial fit offaxis
python3 p2_roots.py 33000
python3 p2_oe.py 33000
python3 p2_circle.py
} 2>&1 | tee run_log.txt
