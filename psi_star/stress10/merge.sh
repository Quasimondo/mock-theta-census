#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Priority 1 (a): the complete expansion at q = 1 (sexact.py, q1.py) ==="
  for f in out_sexact out_q1_a out_q1_b out_q1_c out_q1_c2 out_q1_d out_q1_d2 out_q1_d3; do cat $f.txt; echo; done
  echo "=== Priority 1 (b): the Habiro test (habiro.py) ==="
  for f in out_habiro_a out_habiro_b out_habiro_c; do cat $f.txt; echo; done
  echo "=== Priority 1 (c): Theorem 40, Lemma P13 (thm40.py); Theorem 33 (thm33.py); (W3) (w3.py) ==="
  for f in out_thm40_a out_thm40_b out_thm40_c out_thm33 out_w3; do cat $f.txt; echo; done
  echo "=== Priority 2: v85 (m1.py, m3.py), v86 (v86.py, law_up.py) ==="
  for f in out_m1 out_m3_a out_m3_b out_v86_a out_v86_b out_v86_c out_v86_c2 out_v86_d out_v86_e out_v86_e2 out_law_a out_law_b; do cat $f.txt; echo; done
} > run_log.txt
