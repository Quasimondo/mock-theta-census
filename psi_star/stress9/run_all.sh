#!/bin/sh
cd "$(dirname "$0")"
for p in a a2 a3 b c d d2 e e2 e3 f f2 f3 g h; do python3 p1.py $p > out_p1_$p.txt 2>&1; done
for p in a b c d e; do python3 p2.py $p > out_p2_$p.txt 2>&1; done
for p in a b c; do python3 p3.py $p > out_p3_$p.txt 2>&1; done
./merge.sh
