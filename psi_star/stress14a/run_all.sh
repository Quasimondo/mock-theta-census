#!/bin/sh
# Round 14a: run every block; complete output to run_log.txt; constants table to constants.md
cd "$(dirname "$0")"
{
  echo "# round 14a run log ($(date -u +%Y-%m-%dT%H:%MZ))"
  python3 -c "import flint, mpmath; print('python-flint', flint.__version__, 'mpmath', mpmath.__version__)"
  python3 t120.py
  python3 t122.py
  python3 p90.py
  python3 const14a.py
  python3 readcheck.py
} > run_log.txt 2>&1
