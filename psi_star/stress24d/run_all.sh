#!/bin/sh
# Round 24d: all blocks in order; output in run_log.txt
cd "$(dirname "$0")"
{
python3 p1_edges.py even volume saddle kernel
python3 p2_consts.py
} 2>&1 | tee run_log.txt
