#!/bin/sh
cd "$(dirname "$0")"
python3 sexact.py 120 > out_sexact.txt 2>&1
for p in a b c c2; do python3 q1.py $p > out_q1_$p.txt 2>&1; done
python3 q1.py d > out_q1_d.txt 2>&1
python3 q1.py d 11,13 > out_q1_d2.txt 2>&1
python3 q1.py d 15,17 > out_q1_d3.txt 2>&1
python3 habiro.py a 50 > out_habiro_a.txt 2>&1
python3 habiro.py b 16 > out_habiro_b.txt 2>&1
python3 habiro.py c > out_habiro_c.txt 2>&1
python3 thm40.py a 24 > out_thm40_a.txt 2>&1
python3 thm40.py b 24 > out_thm40_b.txt 2>&1
python3 thm40.py c 30 > out_thm40_c.txt 2>&1
python3 thm33.py 20 > out_thm33.txt 2>&1
python3 w3.py 18 > out_w3.txt 2>&1
python3 m1.py > out_m1.txt 2>&1
python3 m3.py a2 > out_m3_a.txt 2>&1
python3 m3.py b > out_m3_b.txt 2>&1
for p in a b c d e e2; do python3 v86.py $p > out_v86_$p.txt 2>&1; done   # (c, d were completed in the session with "c 3", "d 1" into out_v86_c2, out_v86_d2 after a restart)
for p in a b; do python3 law_up.py $p > out_law_$p.txt 2>&1; done
./merge.sh
