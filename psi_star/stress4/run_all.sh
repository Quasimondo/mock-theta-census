#!/bin/bash
# Round 4 of the stress test: run every block, two streams in parallel, then merge the outputs.
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
( python3 y_block.py > out_y.txt 2>&1; python3 t28.py > out_28.txt 2>&1; python3 c30_block.py > out_c30.txt 2>&1;
  python3 h_block.py > out_h.txt 2>&1; python3 p3.py > out_p3.txt 2>&1 ) &
( python3 s_block.py > out_s.txt 2>&1; python3 w2_block.py > out_w2.txt 2>&1; python3 x_block.py > out_x.txt 2>&1;
  python3 p2.py > out_p2.txt 2>&1 ) &
wait
python3 merge_log.py
