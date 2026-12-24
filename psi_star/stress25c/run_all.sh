#!/bin/sh
# Round 25c: all blocks, output to run_log.txt (about 75 minutes on two cores; p1_pade.py is most of it).
cd "$(dirname "$0")"
{
for s in "p1_pade.py 60 24" "p1_g3.py 24" p1_cor102.py; do
  echo "######## $s"
  t0=$(date +%s)
  python3 $s
  echo "[$(( $(date +%s) - t0 )) s]"
done
} > run_log.txt 2>&1
