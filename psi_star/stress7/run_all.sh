#!/bin/sh
cd "$(dirname "$0")"
for p in a b c d e; do python3 law.py $p > out_law_$p.txt 2>&1; done
for p in a b c d e f; do python3 growth.py $p > out_growth_$p.txt 2>&1; done
python3 far.py > out_far.txt 2>&1
./merge.sh
