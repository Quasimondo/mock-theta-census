"""Addendum v184: the values phi(-h/p) of d3711 for h = 1, 2, 3, 4 and 12 <= p <= 600, gcd(p, h) = 1, to 40 digits
python3 values.py     about 5 minutes; python-flint; writes values_d3711.json (read by partner.py)"""
import json, os, sys, time
from math import gcd
from flint import arb
import partner
t0=time.time(); x=partner.cands[3711]; out={}
for h in (1,2,3,4):
    for p in range(12,601):
        if gcd(p,h)!=1: continue
        v=partner.phi(x,-h,p)
        assert v.rad()<abs(v).mid()*arb(10)**(-30)
        out['%d/%d'%(h,p)]=[v.real.str(40,radius=False),v.imag.str(40,radius=False)]
    print('h = %d: %d values so far, %.0f s'%(h,len(out),time.time()-t0),flush=True)
json.dump(out,open(os.path.join(partner.HERE,'values_d3711.json'),'w'),indent=0)
print('written: values_d3711.json, %d values'%len(out))
