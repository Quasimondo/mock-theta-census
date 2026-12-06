#!/bin/sh
cd "$(dirname "$0")"
{ echo "# round 15a run log ($(date -u +%Y-%m-%dT%H:%MZ))"; python3 t94.py; python3 t92.py; } > run_log.txt 2>&1
