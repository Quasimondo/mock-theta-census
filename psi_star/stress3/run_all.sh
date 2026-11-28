#!/bin/bash
# Round 3 of the stress test: run every block, two streams in parallel, then merge the outputs.
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
( python3 u_block.py > out_u.txt 2>&1; python3 w_block.py 300 > out_w.txt 2>&1; python3 p3.py > out_p3.txt 2>&1 ) &
( python3 t23.py > out_t23.txt 2>&1; python3 b_block.py > out_b.txt 2>&1; python3 p2.py > out_p2.txt 2>&1 ) &
wait
python3 merge_log.py
