#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Theorem Y', Lemma L, Proposition M (iii) of v35 (y35.py) ==="
  for f in y35_a y35_b y35_c y35_d; do cat logs/$f.txt; echo; done
  echo "=== Theorem 89 of v88 and its inputs (t89.py) ==="
  cat logs/t89_a0.txt; tail -n +3 logs/t89_a1.txt; echo; cat logs/t89_b.txt; echo; cat logs/t89_c.txt; echo
  echo "=== Theorem 88 of v87 and the pairing (t88.py) ==="
  cat logs/t88.txt
} > run_log.txt
