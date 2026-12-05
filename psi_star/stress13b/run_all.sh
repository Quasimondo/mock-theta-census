#!/bin/sh
cd "$(dirname "$0")"
mkdir -p logs
python3 thm124.py > logs/thm124.txt
python3 cert103.py a > logs/cert103_a.txt; python3 cert103.py b > logs/cert103_b.txt; python3 cert103.py c > logs/cert103_c.txt
python3 radius.py > logs/radius.txt; python3 p2small.py > logs/p2small.txt
cat logs/thm124.txt logs/thm124_ctl.txt logs/cert103_a.txt logs/cert103_b.txt logs/cert103_c.txt logs/radius.txt logs/p2small.txt > run_log.txt
