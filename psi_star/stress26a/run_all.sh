#!/bin/sh
# Round 26a: all blocks, output to run_log.txt (about 40 minutes on two cores; p1_coeffs.py is most of it).
cd "$(dirname "$0")"
{
for s in "oe26.py 200001 26" "p1_coeffs.py a 170 170" "p1_coeffs.py b 170 170" p1_coeffs_note.py p1_cor74.py p1_thm225.py p1_arc.py p2_remainders.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
