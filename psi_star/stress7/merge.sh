#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Priority 1: the families satisfy the laws (law.py) ==="; cat out_law_a.txt out_law_b.txt out_law_c.txt out_law_d.txt out_law_e.txt
  echo; echo "=== Priority 1: growth and thresholds (growth.py) ==="; cat out_growth_a.txt out_growth_e.txt out_growth_b.txt out_growth_c.txt out_growth_d.txt out_growth_f.txt
  echo; echo "=== Priority 4: the sign twist at |tau| > 10 near the axis (far.py) ==="; cat out_far.txt
} > run_log.txt
