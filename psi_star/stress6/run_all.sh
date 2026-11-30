#!/bin/sh
# round 6: every block, its output in out_*.txt, then merged into run_log.txt (blocks run in parallel; ~30 min)
cd "$(dirname "$0")"
python3 p5.py a 20 > out_p5_a.txt 2>&1 &
python3 p5.py c 20 > out_p5_c.txt 2>&1 &
python3 p5.py d 20 > out_p5_d.txt 2>&1 &
python3 p5.py d2 20 > out_p5_d2.txt 2>&1 &
python3 yconv.py > out_yconv.txt 2>&1 &
wait
for p in a b c d; do python3 p6.py $p 20 > out_p6_$p.txt 2>&1 & done
python3 p6_order3.py 20 > out_p6_e.txt 2>&1 &
python3 pk.py a > out_pk_a.txt 2>&1 &
python3 pk.py b > out_pk_b.txt 2>&1 &
python3 pk.py c > out_pk_c.txt 2>&1 &
wait
for p in 1 2 3; do python3 p7.py $p > out_p7_$p.txt 2>&1 & done
python3 p4.py > out_p4.txt 2>&1 &
wait
{
  echo "=== Priority 5 (v51, v52): p5.py ==="; cat out_p5_a.txt out_p5_c.txt out_p5_d.txt out_p5_d2.txt
  echo; echo "=== yconv.py (Lemma P5 (ii) with the straight segment: quadrature convergence) ==="; cat out_yconv.txt
  echo; echo "=== Priority 6 (v53, v54): p6.py, p6_order3.py ==="; cat out_p6_a.txt out_p6_b.txt out_p6_c.txt out_p6_d.txt out_p6_e.txt
  echo; echo "=== Priority 1 (v49, Proposition K'): pk.py ==="; cat out_pk_a.txt out_pk_b.txt out_pk_c.txt
  echo; echo "=== Priority 7 (v55, v56), partial: p7.py ==="; cat out_p7_1.txt out_p7_2.txt out_p7_3.txt
  echo; echo "=== Priority 4 (v49 §6): p4.py ==="; cat out_p4.txt
} > run_log.txt
