#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Lemma P74, Theorem 98, M8, M9 (maass11.py) ==="
  for f in maass11_a maass11_b maass11_c; do cat logs/$f.txt; echo; done
  echo "=== Theorems 100, 101, 102 (a) (law11.py a-c) ==="
  for f in law11_a law11_b law11_c; do cat logs/$f.txt; echo; done
  echo "=== Theorem 102 (b), Corollary 3, Lemma P70 below the axis (law11.py d) ==="
  cat logs/law11_d0.txt; tail -n +3 logs/law11_d1.txt; tail -n +3 logs/law11_d4.txt; echo
  echo "=== Corollary 3 near the real axis, the cut (cut11.py) ==="
  cat logs/cut11.txt
} > run_log.txt
