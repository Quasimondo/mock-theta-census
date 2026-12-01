#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Priority 1: the steps through the integrals, v80-v84 (p1.py) ==="
  for p in a a2 a3 b c d d2 e e2 e3 f f2 f3 g h; do cat out_p1_$p.txt; echo; done
  echo "=== Priority 1, v75 (p3.py) ==="
  for p in a b c; do cat out_p3_$p.txt; echo; done
  echo "=== Priority 2: the q-series statements at their edges, v76-v79 (p2.py) ==="
  for p in a b c d e; do cat out_p2_$p.txt; echo; done
} > run_log.txt
