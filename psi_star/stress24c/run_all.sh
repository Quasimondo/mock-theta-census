#!/bin/sh
# Round 24c: all blocks in order; output in run_log.txt
cd "$(dirname "$0")"
{
python3 p1_growth.py odd even
python3 p1_special.py
python3 p2_cert.py 1001
python3 p2_zeros.py
} 2>&1 | tee run_log.txt
