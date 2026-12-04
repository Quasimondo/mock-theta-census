"""Addendum v115, section 3: the coefficients of M G'(+-1) to p^4000 for eta products M, against the growth predicted from Observation M22.

   Prediction (heuristic, circle method): a term exp(c/t) at p = e(h/k) exp(-t) contributes coefficients of size exp(2 Re sqrt(c n)).
   For M = prod (p^d;p^d)^(e_d) put f(k) = sum_d e_d gcd(d,k)^2/d.  Then
     odd k:   c = (pi^2/6)(3/10 - f(k))/k^2                         (growing only if f(k) < 3/10)
     even k:  c = (-(pi^2/6) f(k) + 2i Cl_2(pi/3))/k^2 ,  Re sqrt(c) = sqrt((|c| + Re c)/2) > 0 for every f(k)
 1. max |coefficient| on blocks of 500, the slope of log(max) against sqrt(n) between the last blocks, and the predicted rate 2 max_k Re sqrt(c)
 2. where on the circle |p| = exp(-0.02) the function M G' is largest (FFT, 2^16 points), as fractions of the full angle

python3 coeffs.py        (about two minutes)
"""
import math, os, sys
from fractions import Fraction
import numpy as np, mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import setup, Gprime_series, eta
N = 4000
p, one, zero = setup(N)
G = Gprime_series(N)
E = {d: eta(d, N) for d in (1, 2, 4)}
Cl = float(mp.clsin(2, mp.pi/3)); z2 = math.pi**2/6
mults = [("1", {}), ("m = (p^2)^3/((p)(p^4))", {1: -1, 2: 3, 4: -1}), ("(p)", {1: 1}), ("(p)(p^2)", {1: 1, 2: 1}), ("(p)^2", {1: 2}), ("(p)^3", {1: 3})]
def rate(ex):
    best = (0.0, 0)
    for k in range(1, 13):
        f = sum(e*math.gcd(d, k)**2/d for d, e in ex.items())
        if k % 2: r = 2*math.sqrt(max(z2*(0.3 - f), 0)/k**2)
        else:
            c = complex(-z2*f, 2*Cl)/k**2; r = 2*math.sqrt((abs(c) + c.real)/2)
        if r > best[0]: best = (r, k)
    return best
print("1. blocks of 500: max |coefficient|;  slope of log(max) against sqrt(n) over the last four blocks;  predicted rate and the k that gives it")
for eps in (1, -1):
    for name, ex in mults:
        f = G[eps]
        for d, e in ex.items(): f = f*E[d]**e if e > 0 else f/E[d]**(-e)
        c = [abs(int(f[i])) for i in range(N)]
        b = [max(c[a:a + 500]) for a in range(0, N, 500)]
        xs = [math.sqrt(a + 250) for a in range(0, N, 500)]
        sl = (math.log(b[-1]) - math.log(b[-4]))/(xs[-1] - xs[-4])
        r, k = rate(ex)
        print("   G'(%2d) x %-24s %s   slope %.3f   predicted %.3f (k = %d)" % (eps, name, " ".join("%.1e" % x for x in b), sl, r, k))
print("2. largest values on |p| = exp(-0.02): angle/(2 pi) as a fraction (denominator <= 60) : |M G'|")
M2 = 1 << 16
for eps in (1, -1):
    for name, ex in mults[:3]:
        f = G[eps]
        for d, e in ex.items(): f = f*E[d]**e if e > 0 else f/E[d]**(-e)
        c = np.array([float(int(f[i]))*math.exp(-0.02*i) for i in range(N)])
        v = np.abs(np.fft.fft(c, M2))[:M2//2 + 1]
        idx = [j for j in range(1, M2//2) if v[j] > v[j - 1] and v[j] >= v[j + 1]]
        cand = sorted([(v[j], j) for j in idx] + [(v[0], 0), (v[M2//2], M2//2)], reverse=True)[:5]
        print("   G'(%2d) x %-24s %s" % (eps, name, "   ".join("%s : %.1e" % (Fraction(j, M2).limit_denominator(60), val) for val, j in cand)))
