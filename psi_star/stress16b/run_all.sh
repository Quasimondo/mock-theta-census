#!/bin/sh
cd "$(dirname "$0")"
python3 t121s.py val
python3 t121s.py 1.7
python3 t121s.py 1
python3 t120s.py
python3 ray01.py check
python3 ray01.py
python3 c2.py
python3 p92.py
python3 p3exact.py
python3 p3num.py
python3 m22.py
