#!/bin/sh
cd "$(dirname "$0")"
{ echo "# round 14d run log"; python3 p106.py; } > run_log.txt 2>&1
