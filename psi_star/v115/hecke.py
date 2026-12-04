"""Addendum v115, section 4: the fit of G'(1), G'(-1) to Hecke-type double sums and to Appell-Lerch sums (exact series to p^900, ranks modulo a prime).

Targets: M G'(eps) and M G'(eps)/(1-p), eps = +1, -1, for ten multipliers M (products of (p;p), (p^2;p^2), (p^4;p^4); m is the one of v114).
Families (each family is a list of generators; the test is whether a non-trivial combination of the 40 targets lies in its span):
 H. Hecke type:  p^sh sum_{n>=0} sum_{j in R(n)} sigma(n,j) p^((A n^2 + B n - C j^2 - D j)/2),   sh = 0, 1, 2,
    sigma = 1, (-1)^n, (-1)^j, (-1)^(n+j);  R(n): |j| <= n;  -n <= j < n;  0 <= j <= n;  |j| <= n/2;
    1 <= A <= 12, 1 <= C <= 12 (C < A, or C < 4A for the last range), B = A mod 2, -A <= B <= min(3A, 14), D = C mod 2, |D| <= min(2C, 8).
    One family for each (A, C, sigma, R): up to 351 generators.
 L. Appell-Lerch type:  p^sh sum_{n in Z} sigma^n p^((A n^2 + B n)/2) / (1 - tau p^(C n + D)),  sh = 0, 1, 2  (twice the sum if D = 0, tau = -1),
    sigma, tau = +-1, 1 <= A <= 10, 1 <= C <= 6, B = A mod 2, |B| <= A, 0 <= D < C.   One family for each (A, C, sigma, tau).
Controls: (p;p) f_0(p) (fifth order, Andrews' Hecke-type form) must be found in H at (A, C) = (5, 2), and (p;p) f(p) (third order) in L at (A, C) = (3, 1).

python3 hecke.py        (a minute and a half)
"""
import os, sys, time
import numpy as np
from flint import nmod_mat, fmpz_series
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import setup, Gprime_series, eta
N = 900; PR = 2147483629
p, one, zero = setup(N)
G = Gprime_series(N)
E1, E2, E4 = eta(1, N), eta(2, N), eta(4, N)
mults = {"1": one, "m": E2**3/(E1*E4), "(p)": E1, "(p)^2": E1*E1, "(p)(p^2)": E1*E2, "(p^2)": E2, "(p^2)^2/(p)": E2*E2/E1, "(p)^2/(p^2)": E1*E1/E2,
         "(p^2)/(p)": E2/E1, "(p^2)^2/(p^4)": E2*E2/E4}
def vec(f): return [int(f[i]) % PR for i in range(N)]
targets = []; names = []
for nm, M in mults.items():
    for eps in (1, -1):
        targets.append(vec(G[eps]*M)); names.append("%s G'(%d)" % (nm, eps))
        targets.append(vec(G[eps]*M/(one - p))); names.append("%s G'(%d)/(1-p)" % (nm, eps))
# controls
f0 = zero; den = one
for n in range(0, 31):
    if n > 0: den = den*(one + p**n)
    f0 += p**(n*n)/den
f3 = zero; den = one
for n in range(0, 31):
    if n > 0: den = den*(one + p**n)**2
    f3 += p**(n*n)/den
ctrlH = vec(E1*f0); ctrlL = vec(E1*f3)
def rank(rows):
    return nmod_mat(len(rows), N, [x for r in rows for x in r], PR).rank() if rows else 0
rT = rank(targets)
print("targets: %d, rank %d" % (len(targets), rT))
def shifted(v):
    out = []
    for sh in (0, 1, 2):
        w = np.zeros(N, dtype=np.int64); w[sh:] = v[:N - sh]; out.append([int(x) % PR for x in w])
    return out
def hecke_family(A, C, sg, R):
    nn = []; jj = []
    n = 0
    while True:
        if R == 0: js = range(-n, n + 1)
        elif R == 1: js = range(-n, n)
        elif R == 2: js = range(0, n + 1)
        else: js = range(-(n//2), n//2 + 1)
        js = list(js)
        if js and min((A*n*n - A*n - C*j*j - 8*abs(j))//2 for j in js) >= N: break
        nn += [n]*len(js); jj += js; n += 1
        if n > 400: break
    nn = np.array(nn, dtype=np.int64); jj = np.array(jj, dtype=np.int64)
    sign = [np.ones_like(nn), 1 - 2*(nn % 2), 1 - 2*(jj % 2), 1 - 2*((nn + jj) % 2)][sg]
    base2 = A*nn*nn - C*jj*jj
    gens = []
    for B in range(-A, min(3*A, 14) + 1):
        if (B - A) % 2: continue
        for D in range(-min(2*C, 8), min(2*C, 8) + 1):
            if (D - C) % 2: continue
            e = (base2 + B*nn - D*jj)//2
            if e.min() < 0: continue
            keep = e < N; v = np.zeros(N, dtype=np.int64); np.add.at(v, e[keep], sign[keep])
            if not v.any(): continue
            gens += shifted(v)
    return gens
def lerch_family(A, C, sg, tau):
    gens = []
    for B in range(-A, A + 1):
        if (B - A) % 2: continue
        for D in range(0, C):
            if D == 0 and tau == 1: continue
            v = np.zeros(N, dtype=np.int64); bad = False; fac = 2 if D == 0 else 1
            for n in range(-200, 201):
                e0 = (A*n*n + B*n)//2; d = C*n + D; s0 = (sg**(n % 2))*fac
                if e0 >= N: continue
                if e0 < 0: bad = True; break
                if d > 0:
                    k = 0
                    while e0 + k*d < N: v[e0 + k*d] += s0*tau**k; k += 1
                elif d < 0:
                    k = 1
                    while e0 - k*d < N: v[e0 - k*d] -= s0*tau**k; k += 1      # 1/(1 - tau x^-1) = -sum_{k>=1} tau^k x^k   (tau = +-1)
                else:
                    if fac*1 % 2: bad = True; break
                    v[e0] += s0//2
            if bad or not v.any(): continue
            gens += shifted(v)
    return gens
t0 = time.time(); nfam = 0; hits = []; ctrl = {"H": False, "L": False}; maxg = 0
for A in range(1, 13):
    for C in range(1, 13):
        for R in range(4):
            if (R < 3 and C >= A) or (R == 3 and C >= 4*A): continue
            for sg in range(4):
                gens = hecke_family(A, C, sg, R)
                if not gens: continue
                nfam += 1; maxg = max(maxg, len(gens)); r = rank(gens)
                if rank(gens + targets) < r + rT: hits.append(("H", A, C, sg, R))
                if (A, C, sg, R) == (5, 2, 2, 0): ctrl["H"] = rank(gens + [ctrlH]) == r
print("H. Hecke type: %d families, at most %d generators each; families in which a combination of the targets lies: %s   (%.0f s)" % (nfam, maxg, [h for h in hits if h[0] == "H"] or "none", time.time() - t0), flush=True)
print("   control (p;p) f_0(p) found at (A, C) = (5, 2), sigma = (-1)^j, |j| <= n:", ctrl["H"])
t0 = time.time(); nfam = 0; maxg = 0
for A in range(1, 11):
    for C in range(1, 7):
        for sg in (1, -1):
            for tau in (1, -1):
                gens = lerch_family(A, C, sg, tau)
                if not gens: continue
                nfam += 1; maxg = max(maxg, len(gens)); r = rank(gens)
                if rank(gens + targets) < r + rT: hits.append(("L", A, C, sg, tau))
                if (A, C, sg, tau) == (3, 1, -1, -1): ctrl["L"] = rank(gens + [ctrlL]) == r
print("L. Appell-Lerch type: %d families, at most %d generators each; families in which a combination of the targets lies: %s   (%.0f s)" % (nfam, maxg, [h for h in hits if h[0] == "L"] or "none", time.time() - t0), flush=True)
print("   control (p;p) f(p) found at (A, C) = (3, 1), sigma = tau = -1:", ctrl["L"])
print("RESULT:", "no fit; both controls found" if (not hits and ctrl["H"] and ctrl["L"]) else "SEE ABOVE")
