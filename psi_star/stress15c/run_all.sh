#!/bin/sh
cd "$(dirname "$0")"
{ echo "# round 15c run log ($(date -u +%Y-%m-%dT%H:%MZ))"; python3 t142.py; python3 t125.py; python3 p108.py; } > run_log.txt 2>&1
