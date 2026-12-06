#!/bin/sh
# Round 16a: all blocks. The slow ones can be run in parallel; the log is concatenated in this order.
cd "$(dirname "$0")"
python3 t90.py a
python3 t90.py b
python3 t90.py c
python3 t90.py d
python3 t90e.py
for i in 0 1 2 3; do python3 t91.py $i; done
python3 lam_jacobi.py
python3 t93.py
python3 t95.py
python3 t107.py
python3 t110c.py
python3 cor5.py
