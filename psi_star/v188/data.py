"""Addendum v188: the exact values of d3711 at e(-1/N) for N = 1200, 1201, 1230, 1231, ..., 4800, 4801 (242 values, 200 digits),
   written to values_d3711_large.json; they are the input of growth.py.
python3 data.py     about 2.5 minutes; python-flint; imports fastphi.py"""
import sys, os, json, time
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
from fastphi import fastphi, strs
from partner import cands
T0=time.time(); x=cands[3711]; out={}
for N0 in range(1200,4801,30):
    for N in (N0,N0+1):
        out[str(N)]=strs(fastphi(x,-1,N,200),200)
    if N0%600==0: print('N = %d  [%.0f s]'%(N0,time.time()-T0),flush=True)
json.dump(out,open(os.path.join(HERE,'values_d3711_large.json'),'w'))
print('%d values written; all checks passed: %s'%(len(out),len(out)==242))
