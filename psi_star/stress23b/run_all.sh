#!/bin/sh
cd "$(dirname "$0")"
{
echo "== 23b.1 the certificates, rebuilt =="
python3 c267.py self
python3 c267.py v267 64; python3 c267.py v267 128 | tail -1; python3 c267.py v267 64 0 sample
python3 c267.py v267 64 0.15 | tail -1; python3 c267.py v267 64 0.18 | tail -1
python3 c268.py v268 64; python3 c268.py v268 128 | tail -1; python3 c268.py v268 sample
python3 c268.py v268 64 0.05 | tail -1; python3 c268.py v268 64 0.07 | tail -1
python3 c268.py v269b 64; python3 c268.py v269b 128 | grep total; python3 c268.py v269b sample
python3 c267.py high 64; python3 c267.py high 128 | tail -1; python3 c267.py high 64 0 sample
python3 c267.py z1 64; python3 c267.py z1 128 | tail -1; python3 c267.py z1 64 0 sample
python3 p2.py t299 t300 t301 t302
python3 p3.py c133 t298
python3 p3.py F
python3 p3.py Fx
} > run_log.txt 2>&1
