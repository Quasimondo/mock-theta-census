#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Priority 1: the law at the cusp 1 (s3.py) ==="
  for p in a a2 a3 b c d e f g; do cat out_s3_$p.txt; echo; done
  echo "=== Priority 2: growth (growth8.py) and v70 (v70search.py) ==="
  for p in a b c d e; do cat out_g8_$p.txt; echo; done
  cat out_v70.txt
} > run_log.txt
