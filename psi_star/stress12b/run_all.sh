#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
python3 m6.py run 1 0 > logs/m6_run1.txt; python3 m6.py run 2 1 > logs/m6_run2.txt; python3 m6.py run 4 1 > logs/m6_run4.txt
python3 m4rest.py > logs/m4rest_stdout.txt
python3 thm33b.py > logs/thm33b_stdout.txt
python3 p5b.py a > logs/p5b_a.txt; python3 p5b.py b > logs/p5b_b.txt
python3 b74.py a 60 > logs/b74_a60.txt; python3 b74.py b 60 > logs/b74_b60.txt
python3 remark1.py > logs/remark1.txt
sh merge.sh
