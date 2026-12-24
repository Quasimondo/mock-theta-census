#!/bin/sh
# Round 24e: all blocks, output to run_log.txt (about 25 minutes, most of it p1_thm110.py)
cd "$(dirname "$0")"
{
for s in p1_audit.py p1_readings.py p1_thm110.py; do
  echo "######## $s"
  t0=$(date +%s)
  python3 $s
  echo "[$(( $(date +%s) - t0 )) s]"
done
} > run_log.txt 2>&1
