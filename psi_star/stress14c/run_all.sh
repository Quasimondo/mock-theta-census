#!/bin/sh
cd "$(dirname "$0")"
{
  echo "# round 14c run log ($(date -u +%Y-%m-%dT%H:%MZ))"
  python3 -c "import flint; print('python-flint', flint.__version__)"
  python3 t136.py
} > run_log.txt 2>&1
