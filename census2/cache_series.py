"""Cache the exact series (mod p) of the bounded and mock rank-2 sums to q^M: python3 cache_series.py M -> series_cache_M.npz"""
import json, sys, numpy as np, os
from series2 import run, P
M = int(sys.argv[1])
R = {r['id']: r for r in json.load(open('cands2.json'))}
rep = json.load(open('results/report2.json'))
ids = sorted(r['id'] for k in ('quantum type', 'mock') for r in rep[k])
S, *_ = run(M)
np.savez_compressed(f'series_cache_{M}.npz', ids=np.array(ids), ser=np.array([S(R[i])[:M + 1] for i in ids], dtype=np.int64))
print('cached', len(ids), 'series to', M)
