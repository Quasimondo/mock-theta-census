#!/bin/sh
cd "$(dirname "$0")"
for p in a a2 a3 b c d e f g; do python3 s3.py $p > out_s3_$p.txt 2>&1; done
for p in a b c d e; do python3 growth8.py $p > out_g8_$p.txt 2>&1; done
python3 v70search.py > out_v70.txt 2>&1
./merge.sh
