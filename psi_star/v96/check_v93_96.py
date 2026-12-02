"""Independent spot check of addenda v93-v96 (Claude Opus, 2 Dec 2026). Own code from the text; nothing from m9.py, period.py,
zwegers.py, law_lattice.py. Only q-series, no state or kernel integrals.
A. Observation M9 exactly: the cone sum P3 against -Q^-1 G^(-1/Q), with G^(-Q^k) from Theorem 94 (b) of v92 (k = -1), and
   G^(-Q) = 1 + P1 - P3 (v93 item 1), as integer power series.
B. Theorem 98 without the quoted formula of Zwegers: the K0-series u_j of Lemma P74 (ii), built from the coefficients of the
   q-hypergeometric series G(-1;q), G(-q;q) (positive halves) and of the double sums of v92 (negative halves, i.e. M8, M9),
   satisfy U(-1/tau) = N U(tau) at three tau. A control with the negative halves of the wrong sign must fail.
C. Corollary 3 of v95 / Theorem 102 (consequence): Psi(x) = G+(x) - x^-1 N G+(-1/x) above the axis, continued across x = 1 by
   polynomial extrapolation in Im x, against -f(x) + x^-1 N f(-1/x) below, with f from the cone sums. Control: +f.
Not checked: Theorems 100, 101 and 102 themselves (state and kernel integrals), Lemma P71 (read, not checked line by line),
the reading of Lewis-Zagier and Bringmann-Lovejoy-Rolen."""
from mpmath import mp, mpf, mpc, besselk, sqrt, sin, pi, exp, nstr, matrix
import sys
mp.dps = 40
NMAX = 700                                   # exact integer series to Q^NMAX

def mul(a, b):
    c = [0]*(NMAX + 1)
    for i, u in enumerate(a):
        if u:
            for j in range(NMAX + 1 - i): c[i + j] += u*b[j]
    return c
inv_poch = [[1] + [0]*NMAX]                  # 1/(Q)_n as series
for n in range(1, NMAX + 3):
    p = inv_poch[-1][:]
    if n <= NMAX:
        for k in range(n, NMAX + 1): p[k] += p[k - n]
    inv_poch.append(p)
qinf = [1] + [0]*NMAX
for i in range(1, NMAX + 1):
    for k in range(NMAX, i - 1, -1): qinf[k] -= qinf[k - i]

def Ghat(k):                                 # Theorem 94 (b) of v92, G^(-Q^k), as a Laurent series: dict exponent -> coefficient
    S = {}
    def add(e, ip, w):                       # w * Q^e / (Q)_n
        for t in range(NMAX + 1):
            if ip[t] and e + t <= NMAX: S[e + t] = S.get(e + t, 0) + w*ip[t]
    if k >= 0:
        for a in range(1, NMAX + 2):
            for b in range(max(1 - a, min(a, a + 1 - 2*k)), NMAX + 2):   # 1/(Q)_n = 0 for n < 0
                e = k*(a - 1) + a*b
                if e > NMAX: break
                w = (1 if b >= a else 0) + (1 if b >= a + 1 - 2*k else 0)     # 1/2 [sum_{b>=a} + sum_{b>=a+1-2k}], times 2
                if w: add(e, inv_poch[a + b - 1], w)
    else:
        for a in range(1, NMAX + 2):
            for b in range(a, NMAX + 2):
                e = k*(a - 1) + a*b
                if e > NMAX + 5: break
                if e <= NMAX: add(e, inv_poch[a + b - 1], 2)
        for a in range(-5, NMAX + 2):
            for b in range(a, a - 2*k + 1):
                if a + b - 1 < 0: continue
                e = k*(a - 1) + a*b
                if e <= NMAX: add(e, inv_poch[a + b - 1], -1)
    lo = min(S); arr = [S.get(e, 0) for e in range(lo, NMAX + 1)]
    out = {}                                 # multiply by (Q)_inf, then by 1/2
    for i, u in enumerate(arr):
        if u:
            for j in range(NMAX + 1 - (lo + i)):
                if qinf[j]: out[lo + i + j] = out.get(lo + i + j, 0) + u*qinf[j]
    return {e: v for e, v in out.items() if v}       # 2 G^(-Q^k)

def cone(shift):                             # 2 x cone sum: weights 2 inside |10n + shift| < |6nu + 1|, 1 on the boundary
    S = [0]*(NMAX + 1)
    for n in range(-60, 61):
        for nu in range(-80, 81):
            X, Y = abs(10*n + shift), abs(6*nu + 1)
            if X > Y: continue
            e = ((3*nu*nu + nu) - (5*n*n + shift*n))//2
            if 0 <= e <= NMAX: S[e] += (2 if X < Y else 1)*(-1)**((n + nu) % 2)
    return S
P1x2, P3x2 = cone(3), cone(1)
G0, Gm1, G1 = Ghat(0), Ghat(-1), Ghat(1)
ser = lambda d: [d.get(e, 0) for e in range(NMAX + 1)]
assert min(Gm1) >= 1
m9 = all(P3x2[e] == -Gm1.get(e + 1, 0) for e in range(NMAX))
m8 = all(P1x2[e] == -G0.get(e, 0) for e in range(NMAX + 1))
lat = all(G1.get(e, 0) == (2 if e == 0 else 0) + P1x2[e] - P3x2[e] for e in range(NMAX + 1))
print(f'A. exactly to Q^{NMAX - 1}: M8 (P1 = -G^(-1)): {m8};  M9 (P3 = -Q^-1 G^(-1/Q)): {m9};  G^(-Q) = 1 + P1 - P3: {lat}')
P1 = [-mpf(v)/2 for v in ser(G0)]                           # negative halves from the double sums of v92 (not the cone sums)
P3 = [-mpf(Gm1.get(e + 1, 0))/2 for e in range(NMAX + 1)]

def Gser(shift):                             # G(-q^shift; q) = sum (-1)^n q^{n shift + n(n+1)/2} (q)_n, as integer series
    S = [0]*(NMAX + 1); poch = [1] + [0]*NMAX
    n = 0
    while n*shift + n*(n + 1)//2 <= NMAX:
        e = n*shift + n*(n + 1)//2
        for t in range(NMAX + 1 - e): S[e + t] += (-1)**n*poch[t]
        n += 1
        for k in range(NMAX, n - 1, -1): poch[k] -= poch[k - n]
    return S
Gp1, Gp3 = Gser(0), Gser(1)
s1, s2 = sin(pi/5), sin(2*pi/5)
N = (2/sqrt(5))*matrix([[-s2, s1], [s1, s2]])

def U(tau, sgn=1, M=120):                    # Lemma P74 (ii); coefficients from the series
    u, v = tau.real, tau.imag
    out = []
    for kap, pos, neg, lo in [(mpf(11)/60, Gp1, P1, -mpf(11)/60), (mpf(59)/60, Gp3, P3, mpf(1)/60)]:
        s = mpc(0)
        for k in range(M):
            m = kap + k                      # q^kap * sum pos_k q^k
            if pos[k]: s += pos[k]*besselk(0, 2*pi*m*v)*exp(2j*pi*m*u)
            am = k + lo                      # Q^{-11/60} P1 resp. Q^{1/60} P3: frequency -(k + lo)
            if neg[k] and am > 0: s += sgn*neg[k]*besselk(0, 2*pi*am*v)*exp(-2j*pi*am*u)
        out.append(sqrt(v)*s)
    return matrix(out)
for tau in [mpc('0.3', '1.1'), mpc('-0.45', '0.95'), mpc('0.12', '1.3')]:
    a = U(-1/tau); b = N*U(tau); c = U(-1/tau, -1); d = N*U(tau, -1)
    print(f'B. tau = {nstr(tau, 3)}: |U(-1/tau) - N U(tau)| = {nstr(mp.norm(a - b), 3)} (|U| = {nstr(mp.norm(b), 3)});'
          f'  control, negative halves with the other sign: {nstr(mp.norm(c - d), 3)}')

# C. the period function above the axis, continued across x = 1, against the cone sums below
def evalser(c, z, off):                     # sum c_k z^k
    return sum(ck*z**k for k, ck in enumerate(c) if ck)
def Gplus(x):
    q = exp(2j*pi*x)
    return matrix([exp(2j*pi*x*mpf(11)/60)*evalser(Gp1, q, 0), exp(2j*pi*x*mpf(59)/60)*evalser(Gp3, q, 0)])
P1c = [mpf(v)/2 for v in P1x2]; P3c = [mpf(v)/2 for v in P3x2]  # cone sums themselves
def fvec(x, sgn=1):                         # f = (Q^{-11/60} P1, Q^{1/60} P3), Q = e^{-2 pi i x}
    Q = exp(-2j*pi*x)
    return sgn*matrix([exp(2j*pi*x*mpf(11)/60)*evalser(P1c, Q, 0), exp(-2j*pi*x/60)*evalser(P3c, Q, 0)])
Psi_up = lambda x: Gplus(x) - N*Gplus(-1/x)/x
Psi_dn = lambda x, sgn=1: -fvec(x, sgn) + N*fvec(-1/x, sgn)/x
eps = [mpf(k)/100 for k in range(8, 30, 1)]           # Im x = 0.08 ... 0.29 above the axis, then Lagrange extrapolation
def lagrange(xs, ys, t):
    tot = 0
    for i, xi in enumerate(xs):
        L = 1
        for j, xj in enumerate(xs):
            if j != i: L *= (t - xj)/(xi - xj)
        tot += L*ys[i]
    return tot
for x0 in [mpf(1), mpf('0.7'), mpf('1.6')]:
    vals = [Psi_up(x0 + 1j*e) for e in eps]
    for t in [mpf('-0.08')]:
        ext = matrix([lagrange(eps, [v[i] for v in vals], t) for i in range(2)])
        dn, ctl = Psi_dn(x0 + 1j*t), Psi_dn(x0 + 1j*t, -1)
        ext2 = matrix([lagrange(eps[::2], [v[i] for v in vals[::2]], t) for i in range(2)])
        print(f'C. x = {nstr(x0, 2)} + {nstr(t, 2)}i: Psi continued from above against -f + x^-1 N f(-1/x): {nstr(mp.norm(ext - dn), 3)}'
              f' (|Psi| = {nstr(mp.norm(dn), 3)}; extrapolation error, half the nodes: {nstr(mp.norm(ext - ext2), 3)});  control +f: {nstr(mp.norm(ext - ctl), 3)}')
