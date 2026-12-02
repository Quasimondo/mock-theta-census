#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
for p in a b c d; do python3 y35.py $p > logs/y35_$p.txt; done
python3 t89.py a 0 > logs/t89_a0.txt; python3 t89.py a 1 > logs/t89_a1.txt
for p in b c; do python3 t89.py $p > logs/t89_$p.txt; done
python3 t88.py > logs/t88.txt
sh merge.sh
