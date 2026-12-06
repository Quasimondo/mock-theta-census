#!/bin/sh
cd "$(dirname "$0")"
python3 thm33d.py -2 -0.05 35 45
python3 thm33d.py -20 -0.08 60 80
python3 thm33d.py -2 -0.002 150 190
python3 p5d.py -0.3 -0.05 25 64 256
python3 p5d.py -2 -0.1 25 256 1024
python3 p5d.py -0.5 -0.01 30 1024 2048
python3 trig.py
python3 b1.py
python3 p50.py
