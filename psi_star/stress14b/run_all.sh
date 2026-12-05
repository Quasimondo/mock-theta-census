#!/bin/sh
# Round 14b: run every block; complete output to run_log.txt
cd "$(dirname "$0")"
{
  echo "# round 14b run log ($(date -u +%Y-%m-%dT%H:%MZ))"
  python3 -c "import flint, mpmath, numpy; print('python-flint', flint.__version__, 'mpmath', mpmath.__version__, 'numpy', numpy.__version__)"
  python3 cor6.py
  python3 exp106.py
} > run_log.txt 2>&1
