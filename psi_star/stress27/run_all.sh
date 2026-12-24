#!/bin/sh
# Round 27: all blocks, output to run_log.txt (about 2 hours).
cd "$(dirname "$0")"
{
for s in "p1_P362.py P362 P364c P365" "p1_P362.py sweep" p1_P363.py "p2_P298.py 20" p2_P304.py p3_thm183.py "p4_thm24.py validate" p4_thm24.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
