#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
python3 val13.py a > logs/val13_a.txt; python3 val13.py b > logs/val13_b.txt; python3 val13.py b 40000 > logs/val13_b40000.txt
python3 val13.py c > logs/val13_c.txt; python3 val13.py d > logs/val13_d.txt; python3 val13.py d 60 | head -6 > logs/val13_d60.txt
for p in a b c d; do python3 col13.py $p > logs/col13_$p.txt; done
for p in a b; do python3 m16.py $p > logs/m16_$p.txt; done
cat logs/val13_a.txt logs/val13_b.txt logs/val13_b40000.txt logs/val13_c.txt logs/val13_d.txt logs/val13_d60.txt \
    logs/col13_a.txt logs/col13_b.txt logs/col13_c.txt logs/col13_d.txt logs/m16_a.txt logs/m16_b.txt > run_log.txt
