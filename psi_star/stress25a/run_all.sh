#!/bin/sh
# Round 25a: all blocks in order, output to run_log.txt (about 40 minutes on two cores).
# coeffs.py and exact.py write the pickles that the later scripts read (not committed: regenerate them).
cd "$(dirname "$0")"
{
for s in cert_E.py cert_P269.py "coeffs.py 162" "exact.py 160000" large_n.py p2_large_order.py p2_v221.py p3_v224.py; do
  echo "######## $s"
  t0=$(date +%s)
  python3 $s
  echo "[$(( $(date +%s) - t0 )) s]"
done
} > run_log.txt 2>&1
