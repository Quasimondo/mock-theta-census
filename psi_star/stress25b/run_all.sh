#!/bin/sh
# Round 25b: all blocks in order, output to run_log.txt (about 15 minutes).
cd "$(dirname "$0")"
gcc -O2 -shared -fPIC -o radial_kernel.so radial_kernel.c -lm
{
for s in blr209.py blr209_b.py p1_habiro.py p1_radial.py p2_M21.py p2_v253.py; do
  echo "######## $s"
  t0=$(date +%s)
  python3 $s
  echo "[$(( $(date +%s) - t0 )) s]"
done
} > run_log.txt 2>&1
