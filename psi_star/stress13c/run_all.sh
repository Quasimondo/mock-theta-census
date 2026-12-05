#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
for p in a b c; do python3 vec13.py $p > logs/vec13_$p.txt; done
cat logs/vec13_a.txt logs/vec13_b.txt logs/vec13_c.txt > run_log.txt
