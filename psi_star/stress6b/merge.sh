#!/bin/sh
cd "$(dirname "$0")"
{
  echo "=== Priority 1: the sign twist below the axis (sign.py, sign_hp.py) ==="; cat out_sign_a.txt; tail -n +16 out_sign_b.txt; tail -n +16 out_sign_c.txt
  echo; cat out_sign_d.txt; echo; echo "--- sign_hp.py (32 digits)"; tail -n +16 out_sign_hp.txt
  echo; echo "=== Priority 1: Theorem 47 (thm47.py) ==="; cat out_thm47.txt
  echo; echo "=== Priority 1: Theorems 51, 49 (p2.py a, b, f) ==="; cat out_p2_a.txt out_p2_b.txt out_p2_f.txt
  echo; echo "=== Priority 2: (L), (L1), (L3); Corollary H; h (p2.py c, d, e) ==="; cat out_p2_c.txt out_p2_d.txt out_p2_e.txt
  echo; echo "=== Priority 3: Theorems 37, 38, Corollaries E, F (thm3738.py) ==="; cat out_p3_37.txt out_p3_37b.txt out_p3_38.txt out_p3_38b.txt
} > run_log.txt
