#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
for p in a b c; do python3 maass11.py $p > logs/maass11_$p.txt; done
for p in a b c; do python3 law11.py $p > logs/law11_$p.txt; done
python3 law11.py d 0 1 > logs/law11_d0.txt
python3 law11.py d 1 4 > logs/law11_d1.txt
python3 law11.py d 4 8 > logs/law11_d4.txt
python3 cut11.py > logs/cut11.txt
sh merge.sh
