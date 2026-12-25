from fractions import Fraction as F
from mpmath import mp, log, mpf, sqrt, pi as mpi, clsin
import math
mp.dps=30
c=F(265,10000); PI=F(3141592,1000000)
def T_of(p):  # rational T >= -log p, denominator 10^6
    t=-log(mpf(p.numerator)/p.denominator)
    return F(math.ceil(t*10**6)+1,10**6)
def expsum(T,n=30):
    s=F(0);term=F(1)
    for i in range(n):
        s+=term; term=term*T/(i+1)
    return s
def B(q,T): return q*(1+T)+q**3/72+q**5/2000
def rhs(p): return 16*c*(c+PI**2/24+F(3,8)*p**2+F(3,4)*PI*p)
def ok(p,q,T): return p*expsum(T)>=1 and B(q,T)**2<=rhs(p)
p=F(1,64); cells=[]; END=F(4,5)
while p<END:
    T=T_of(p)
    assert p*expsum(T)>=1
    # largest q on 1/10000 grid
    lo=p; step=F(1,10000)
    q=p+step
    if not ok(p,q,T): raise SystemExit(f"stuck at {float(p)}")
    while ok(p,q+step,T) and q<END: q+=step
    q=min(q,END)
    cells.append((p,q,T)); p=q
print(len(cells))
print([ (float(a),float(b)) for a,b,_ in cells[:5]], cells[-1])



# Lean data for MockTheta/N52CBP283.lean: the list `n52_cb_cells` of triples of naturals
# (320000·p, 320000·q, 10^6·T).
out = []
for a, b, t in cells:
    A, B, Tn = a * 320000, b * 320000, t * 10**6
    assert A.denominator == B.denominator == Tn.denominator == 1
    out.append(f"({A.numerator}, {B.numerator}, {Tn.numerator})")
print("LEAN_DATA_BEGIN")
lines = []
cur = "  "
for i, o in enumerate(out):
    piece = o + ("," if i < len(out) - 1 else "")
    if len(cur) + len(piece) + 1 > 98:
        lines.append(cur.rstrip()); cur = "  "
    cur += piece + " "
lines.append(cur.rstrip())
print("\n".join(lines))
