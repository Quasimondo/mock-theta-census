#!/bin/sh
# Round 24a: all blocks in order; output in run_log.txt
cd "$(dirname "$0")"
{
python3 ivlib.py
python3 c_rect.py 281 285 299
python3 c_283.py
python3 c_285k.py e K
python3 c_285f1.py
python3 k_sample.py
python3 c_290_293.py 290 r290 293
python3 c_296.py
python3 p2_borel.py
python3 p2_K.py
python3 p2_236.py
python3 p2_alpha.py
python3 p2_cor.py
python3 p3_borel.py
python3 p3_m89.py
python3 p3_readings.py
} 2>&1 | tee run_log.txt
