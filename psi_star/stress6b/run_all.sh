#!/bin/sh
# round 6b: every block, its output in out_*.txt, merged into run_log.txt (2 cores: about 1.5 hours)
cd "$(dirname "$0")"
for p in a b c; do python3 sign.py $p 20 > out_sign_$p.txt 2>&1; done
python3 sign.py d 20 > out_sign_d.txt 2>&1
python3 sign_hp.py > out_sign_hp.txt 2>&1
python3 thm47.py > out_thm47.txt 2>&1
for p in a b f c d e; do python3 p2.py $p > out_p2_$p.txt 2>&1; done
for p in 37 37b 38 38b; do python3 thm3738.py $p > out_p3_$p.txt 2>&1; done
./merge.sh
