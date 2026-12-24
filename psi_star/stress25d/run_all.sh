#!/bin/sh
# Round 25d: all blocks, output to run_log.txt (about 75 minutes on two cores; p1_edge.py and p1_edge_large.py are most of it).
cd "$(dirname "$0")"
{
for s in p0_faddeev.py p1_complex.py p1_edge.py "p1_edge_large.py 0.01,0.02,0.05 100,400,800,1600" p1_edge_bump.py p1_sec11.py p2_v233.py; do
  echo "######## $s"
  python3 $s
done
} > run_log.txt 2>&1
