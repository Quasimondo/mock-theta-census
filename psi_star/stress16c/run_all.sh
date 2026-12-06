#!/bin/sh
cd "$(dirname "$0")"
python3 m15b.py check
python3 m15b.py k3
python3 m15b.py k4
python3 m15b.py ctrl
python3 m15b.py k4big
python3 m15b.py k5
python3 p2.py
python3 p3.py
