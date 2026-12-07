"""Independent check of addendum v172, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from classc_odd.py.
  0. The six census ids are (1, 1, 2; +, +; (-q), 1/(-q)) with the listed (d, e).
  1. Lemma P166 (b): k_N' = 0 at u1 = log(phi)/N, max k_N = pi^2/(60 N^2), k_N'' <= -1 (mpmath); Li2(-1/phi).
     (a), (b): log|(-q)_m| - (1/(Nt)) int_0^{mt} log(1 + e^{-Ns}) ds stays bounded in m and does not grow as t decreases (N = 3, 5, 7).
     (c): |T_n(e)| <= e^{C_N} theta0^n with the C_N of (a).  (d): P_e(w) by its series (n up to 4000) against the closed form,
     and P_e(x zeta^c) = (2 phi/sqrt 5) sum_{r<N}.
  2. Theorem 166: F_C(d, e)/E_C at q = zeta e^{-t} from the double sum (inner sum over n as a matrix product, numpy complex128),
     at zeta = 1, e(1/3), e(2/5), e(1/7) and the addendum's t; two Richardson steps against Omega_{d,e}(zeta) computed with P_e
     from its series. The table at e(1/3) to the printed digits. Control: Omega with x = 1/phi in place of phi^(-1/N) must fail.
  3. Observation M48 (a): smallest |Omega| over the primitive roots of odd order N <= 21, against the table.
"""
import math, cmath, json
import numpy as np
from mpmath import mp, mpf, polylog, log as mlog, exp as mexp, pi as mpi, diff, findroot
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
SIX = {262: (1, 0), 290: (1, 2), 319: (1, 4), 349: (3, 0), 379: (3, 2), 407: (3, 4)}
C = {x['id']: x for x in json.load(open('../../census2/cands2.json'))}
report('0. the six ids are (1, 1, 2; +, +; (-q), 1/(-q)) without coupling factor, with the listed (d, e)',
       all((C[i]['a'], C[i]['b'], C[i]['c'], C[i]['s1'], C[i]['s2'], C[i]['f1'], C[i]['f2'], C[i]['cp'], C[i]['d'], C[i]['e'])
           == (1, 1, 2, 1, 1, '(-q)', '1/(-q)', '', *de) for i, de in SIX.items()))
# ---------------- 1. Lemma P166
mp.dps = 40
ok = abs(polylog(2, -1/((1 + mp.sqrt(5))/2)) - (-mpi**2/15 + mlog((1 + mp.sqrt(5))/2)**2/2)) < 1e-35
for N in (1, 3, 5, 7, 21):
    k = lambda u: -u*u/2 + (polylog(2, -mexp(-N*u)) + mpi**2/12)/N**2
    u1 = mlog((1 + mp.sqrt(5))/2)/N
    ok &= abs(diff(k, u1)) < 1e-30 and abs(k(u1) - mpi**2/(60*N*N)) < 1e-35
    ok &= all(diff(k, u1*s, 2) <= -1 for s in (0.01, 0.5, 1, 2, 5, 20))
report('1. Lemma P166 (b): k_N\'(u1) = 0, k_N(u1) = pi^2/(60 N^2), k_N\'\' <= -1 (N = 1, 3, 5, 7, 21); Li2(-1/phi) = -pi^2/15 + log^2(phi)/2', ok)
def Bint(N, u): return (float(polylog(2, -math.exp(-N*u))) + math.pi**2/12)/N**2      # (1/N) int_0^u log(1 + e^{-Ns}) ds
def qpow(z, N, t, k):                     # q^k for an integer array k, q = zeta e^{-t}, zeta = e(h/N) given as z = h
    return np.exp(2j*np.pi*((z*k) % N)/N - t*k)
dev = {}
for (h, N) in ((1, 3), (2, 5), (1, 7)):
    out = []
    for t in (0.01/N, 0.0025/N, 0.000625/N):
        M = int(3/(N*t)) + 50
        j = np.arange(1, M + 1)
        lg = np.concatenate([[0.0], np.cumsum(np.log(np.abs(1 + qpow(h, N, t, j))))])
        ref = np.array([Bint(N, m*t)/t for m in range(M + 1)])
        out.append((lg - ref).min()); out.append((lg - ref).max())
    dev[N] = out
ok = all(max(abs(x) for x in v) < 3 for v in dev.values()) and all(abs(v[4] - v[0]) < 0.3 and abs(v[5] - v[1]) < 0.3 for v in dev.values())
for N, v in dev.items(): print(f'    N = {N}: range of log|(-q)_m| - int at three t: ' + ', '.join(f'[{v[2*i]:.3f}, {v[2*i+1]:.3f}]' for i in range(3)))
report('   Lemma P166 (a): the difference is bounded in m and its range does not grow as t falls by 16 (N = 3, 5, 7)', ok)
# (c) and (d)
def Pser_r(h, N, e, w, nmax=6000):        # series with exact exponents mod N
    z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    s = 0; den = 1; wn = 1
    for n in range(nmax):
        if n: den *= 1 + z(n); wn *= w
        term = z(n*n + e*n//2)*wn/den
        s += term
        if n > 4*N and abs(term) < 1e-20*abs(s): break       # stop before den overflows (complex inf gives nan)
    return s
def Pclosed(h, N, e, w):
    z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    s = 0; den = 1
    for r in range(N):
        if r: den *= 1 + z(r)
        s += z(r*r + e*r//2)*w**r/den
    return s/(1 - w**N/2)
ok = True
for (h, N) in ((1, 3), (2, 5), (3, 7)):
    for e in (0, 2, 4):
        for w in (0.9*cmath.exp(0.3j), PHI**(-1/N)*cmath.exp(2j*math.pi*h*2/N), 1.05*cmath.exp(1j)):
            ok &= abs(Pser_r(h, N, e, w) - Pclosed(h, N, e, w)) < 1e-10*abs(Pclosed(h, N, e, w))
        x = PHI**(-1/N)
        for c in range(N):
            z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
            den = 1; s = 0
            for r in range(N):
                if r: den *= 1 + z(r)
                s += z(r*r + e*r//2 + c*r)*x**r/den
            ok &= abs(Pclosed(h, N, e, x*z(c)) - 2*PHI/5**0.5*s) < 1e-12
# (c): |T_n| e^{-C} theta0^{-n} bounded, with theta0 = (1 + 1/e)^{-1/N} and C the max of -(a)
okc = True
for (h, N) in ((1, 3), (2, 5), (1, 7)):
    for t in (0.01/N, 0.001/N):
        n = np.arange(0, int(3/(N*t)) + 200)
        lg = np.concatenate([[0.0], np.cumsum(np.log(np.abs(1 + qpow(h, N, t, n[1:]))))])
        logT = -t*(n*n) - lg                                 # e = 0
        ratio = logT + n*math.log(1 + 1/math.e)/N
        okc &= ratio.max() <= -min(dev[N]) + 1e-9
report('   Lemma P166 (c): |T_n(0)| <= e^{C_N} (1 + 1/e)^{-n/N}; (d): P_e(w) by its series = the closed form, and P_e(x zeta^c) = (2 phi/sqrt 5) sum_{r<N}', ok and okc)
# ---------------- 2. Theorem 166
def Omega(h, N, d, e, x=None):
    x = PHI**(-1/N) if x is None else x
    z = lambda k: cmath.exp(2j*math.pi*h*(k % N)/N)
    s = 0; poch = 1
    for c in range(N):
        if c: poch *= 1 + z(c)*x
        s += x**c*z(c*(c + d)//2)*poch*Pser_r(h, N, e, x*z(c), nmax=400*N)
    return s
def ratios(h, N, t):
    """F_C(d, e)/E_C for the six (d, e) at q = e(h/N) e^{-t}."""
    u1 = math.log(PHI)/N; peak = math.pi**2/(60*N*N)/t
    mmax = int((u1 + math.sqrt(2*t*(peak + 45)))/t) + 10
    nmax = int(N*45/math.log(1 + 1/math.e)) + 10
    m = np.arange(mmax); n = np.arange(nmax)
    lpm = np.concatenate([[0.0], np.cumsum(np.log(1 + qpow(h, N, t, m[1:]).astype(complex)))])   # log (-q)_m (complex log, sum)
    lpn = np.concatenate([[0.0], np.cumsum(np.log(1 + qpow(h, N, t, n[1:]).astype(complex)))])
    out = {}; EC = None
    for d in (1, 3):
        # b_m = q^{m(m+d)/2} (-q)_m, computed as exp of a complex log with the exact angle
        E = m*(m + d)//2
        lb = 2j*np.pi*((h*E) % N)/N - t*E + lpm
        sh = lb.real.max(); b = np.exp(lb - sh)
        if d == 1: EC1 = b[m % N == 0].sum(); sh1 = sh
        if d == 3: EC3 = b[m % N == 0].sum()
        for e in (0, 2, 4):
            En = n*n + e*n//2
            T = np.exp(2j*np.pi*((h*En) % N)/N - t*En - lpn)
            Q = qpow(h, N, t, (np.outer(m, n)))                # q^{mn}
            Phi = Q@T
            F = (b*Phi).sum()
            out[(d, e)] = F/(EC1 if d == 1 else EC3)
    return out, sh1 + math.log(abs(EC1))
roots = {(1, 1): (0.01, 0.005, 0.0025), (1, 3): (0.002, 0.001, 0.0005), (2, 5): (0.0005, 0.00025, 0.000125), (1, 7): (0.00025, 0.000125, 0.0000625)}
tab3 = {262: (1.51706+0.86290j, 1.51686+0.86238j, 1.51676+0.86212j), 290: (1.22281+2.93438j, 1.23260+2.95727j, 1.23758+2.96891j),
        319: (0.90401-3.31156j, 0.90729-3.33941j, 0.90897-3.35358j), 349: (0.34418+0.82173j, 0.34427+0.82390j, 0.34433+0.82498j),
        379: (0.86664-3.19400j, 0.86579-3.19639j, 0.86536-3.19758j), 407: (3.02524-3.16746j, 3.04098-3.19033j, 3.04900-3.20197j)}
okall = True
for (h, N), ts in roots.items():
    res = [ratios(h % N if N > 1 else 0, N, t) for t in ts]
    worst = 0; okt = True; ctrl = True
    for i, (d, e) in SIX.items():
        v = [r[0][(d, e)] for r in res]
        v1 = [2*v[1] - v[0], 2*v[2] - v[1]]; ex = (4*v1[1] - v1[0])/3
        Om = Omega(h % N if N > 1 else 0, N, d, e)
        worst = max(worst, abs(ex - Om)/abs(Om))
        if N == 3: okt &= all(abs(v[k] - tab3[i][k]) < 1.5e-5 for k in range(3))
        if N > 1: ctrl &= abs(ex - Omega(h, N, d, e, x=1/PHI))/abs(Om) > 1e-2
    tl = [r[1]*t for r, t in zip(res, ts)]
    print(f'    zeta = e({h}/{N}): t log|E_C| (d = 1) = {", ".join(f"{x:.5f}" for x in tl)} -> pi^2/(60N^2) = {math.pi**2/(60*N*N):.5f}; '
          f'largest relative difference to Omega {worst:.1e}' + (f'; table: {okt}' if N == 3 else '') + (f'; control fails: {ctrl}' if N > 1 else ''))
    okall &= worst < 1e-5 and okt and ctrl and tl[0] > tl[1] > tl[2] > math.pi**2/(60*N*N)
report('2. Theorem 166: F_C(d, e)/E_C -> Omega_{d,e}(zeta) for the six functions at zeta = 1, e(1/3), e(2/5), e(1/7) '
       '(two Richardson steps, within 1e-5 relative); the table at e(1/3) to the printed digits; control (x = 1/phi) fails', okall)
# ---------------- 3. Observation M48 (a)
tab = {1: (1.447,)*6, 3: (1.744, 3.229, 3.489, 0.895, 3.314, 4.436), 5: (2.100, 5.497, 7.881, 3.740, 3.740, 5.773),
       7: (1.270, 8.158, 13.07, 4.462, 2.201, 7.505)}
rng = ((0.903, 6.73), (11.6, 38.8), (19.2, 75.7), (2.09, 10.5), (3.48, 10.1), (12.4, 41.6))
ok = True; mins = {}
for N in range(1, 22, 2):
    hs = [h for h in range(N) if math.gcd(h, N) == 1] if N > 1 else [0]
    mins[N] = [min(abs(Omega(h, N, d, e)) for h in hs) for (d, e) in SIX.values()]
for N in (1, 3, 5, 7): ok &= all(abs(a - b) < 0.0015*max(1, b) for a, b in zip(mins[N], tab[N]))
for k in range(6):
    lo = min(mins[N][k] for N in range(9, 22, 2)); hi = max(mins[N][k] for N in range(9, 22, 2))
    ok &= abs(lo - rng[k][0]) < 0.006*rng[k][0] and abs(hi - rng[k][1]) < 0.006*rng[k][1]
glob = min(min(v) for v in mins.values())
ok &= abs(glob - 0.895) < 1e-3
report(f'3. Observation M48 (a): no zero of Omega for the six functions at odd N <= 21; the table (N = 1, 3, 5, 7 and the ranges for 9 to 21); smallest {glob:.4f}', ok)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
