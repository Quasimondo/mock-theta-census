#!/bin/sh
# Round 26c: all blocks, output to run_log.txt (about 20 minutes on one core).
cd "$(dirname "$0")"
{
for s in p0_fad26.py p0_thm24.py p1_thm262.py p1_forms262.py p1_cert261.py p1_neg261.py "p1_edge26.py 0.002,0.005" "p1_edge26.py 0.95,0.98" p1_thm23.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
