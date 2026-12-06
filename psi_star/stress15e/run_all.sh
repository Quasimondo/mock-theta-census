#!/bin/sh
cd "$(dirname "$0")"
{ echo "# round 15e run log ($(date -u +%Y-%m-%dT%H:%MZ))"; python3 t129.py; python3 w74.py; } > run_log.txt 2>&1
