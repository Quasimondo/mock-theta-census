#!/bin/sh
# Round 26d: all blocks, output to run_log.txt (about 30 minutes; p1_thm77.py is most of it).
cd "$(dirname "$0")"
{
for s in p1_thm64.py p1_thm77.py "p1_thm77.py b" p1_cor5.py p2_v128.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
