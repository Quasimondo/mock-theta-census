#!/bin/sh
# Round 26b: all blocks, output to run_log.txt (about 2 hours on two cores; p1_M11.py 1200 is most of it).
cd "$(dirname "$0")"
{
for s in "p1_thm278.py 4 6" "p1_thm278.py 5 4" p1_v271.py p1_v271b.py "p1_M11.py 1200 0 1" "p1_M11.py 0 300 1 noM12" "p1_M11.py 400 150 2 noM12" "p1_M14.py 1205" p2_v128.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
