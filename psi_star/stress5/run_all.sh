#!/bin/bash
# Round 5: run every block (about 2 hours on two cores), then collect run_log.txt.
# rounding.py needs psi_star/v48/layers.pkl: (cd ../v48 && python3 n1_counts.py 6001 30) first (about 20 minutes).
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
python3 sel_rule.py ab > out_sel.txt 2>&1
python3 sel_rule.py c > out_sel_c.txt 2>&1
python3 sel_rule.py d > out_sel_d.txt 2>&1
python3 extra.py > out_extra.txt 2>&1
python3 dual.py 2 4 6 8 > out_dual.txt 2>&1
python3 propk.py > out_propk.txt 2>&1
python3 closed.py ac > out_closed_ac.txt 2>&1
python3 closed.py b > out_closed_bpart.txt 2>&1
python3 count.py > out_count.txt 2>&1          # writes own_layers.pkl
python3 borelpade.py > out_borelpade.txt 2>&1
python3 borel.py > out_borel.txt 2>&1
python3 rounding.py > out_rounding.txt 2>&1
python3 merge_log.py
