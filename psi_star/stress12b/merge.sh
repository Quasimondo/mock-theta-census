#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Item 1: M6 (m6.py fit; values in logs/m6_values.txt) ==="
  python3 m6.py fit; echo
  echo "=== Item 1: the rest of M4 (m4rest.py) ==="; cat logs/m4rest.txt; echo
  echo "=== Item 2: Theorem 33 at |Im tau| < 0.005 (thm33b.py; the first line is from a first version that logged only finished pairs) ==="; cat logs/thm33b.txt; echo
  echo "=== Item 3: Lemma P5 (ii) (p5b.py) ==="; cat logs/p5b_a.txt; cat logs/p5b_b.txt; echo
  echo "=== Item 4: v74's b_k and the Borel analysis (b74.py, K = 60) ==="; cat logs/b74_a60.txt; cat logs/b74_b60.txt; echo
  echo "=== Item 5: v86 §3 Remark 1 (remark1.py) ==="; cat logs/remark1.txt
} > run_log.txt
