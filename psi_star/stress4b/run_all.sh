#!/bin/bash
# Round 4b: run every block in order, then collect run_log.txt
cd "$(dirname "$0")"
export PYTHONUNBUFFERED=1
python3 ident.py 30000 > out_ident.txt 2>&1
python3 fits.py > out_fits.txt 2>&1          # writes fits_cache.txt (beta_j), used by conj, fmrs, remainder
python3 conj.py > out_conj.txt 2>&1
python3 fmrs.py > out_fmrs.txt 2>&1
python3 remainder.py > out_remainder.txt 2>&1
for f in out_ident.txt out_fits.txt out_conj.txt out_fmrs.txt out_remainder.txt; do
  printf '%s\n' "==================================================================================================" "$f" \
    "=================================================================================================="; cat "$f"; echo; done > run_log.txt
