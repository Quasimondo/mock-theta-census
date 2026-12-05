#!/bin/sh
# Round 13d: run every block, complete output to run_log.txt
cd "$(dirname "$0")"
{
  echo "# round 13d run log ($(date -u +%Y-%m-%dT%H:%MZ))"
  python3 -c "import flint, sympy, mpmath; print('python-flint', flint.__version__, 'sympy', sympy.__version__, 'mpmath', mpmath.__version__)"
  python3 t135.py
  python3 t131.py
  python3 t132.py
  python3 t133.py
  python3 t126.py
  python3 t128.py
} > run_log.txt 2>&1
