#!/bin/sh
cd "$(dirname "$0")"
{ echo "# round 15b run log ($(date -u +%Y-%m-%dT%H:%MZ))"; python3 p92.py; python3 t121.py; } > run_log.txt 2>&1
