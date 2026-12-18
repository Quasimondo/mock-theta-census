"""Independent check of addendum v237 (Claude Opus, 18 Dec 2026). Own code; nothing from fixed_z_growth.py, no sympy.

A. Lemma P316 (a), (b) at all fractions with odd 5 | m <= 55, h = +-1 (mod 5): N(1/zeta; zeta), the derivative
   identity and the sum formula for S'_{m-1}(1; zeta); (c): (z dA/dz) at z = zeta by a finite difference of the
   amplitude built directly (with the holomorphic branch w(z)), against the closed form; (d) at m = 5.
B. Theorem 249: |F(zeta; zeta e^{-t})| against (pi t/(5m))^{1/2} phi^{1/m} |S'_{m-1}(1; zeta)| e^{pi^2/(60 m^2 t)} at
   cusps not used in v237 (11/15, 14/25, 16/35, 19/45), m^2 t = 0.016, 0.008, 0.004.
C. Observation M99 (a) extended: S'_{m-1}(1; zeta) != 0 at all fractions with odd 5 | m <= 125, h = +-1 (v237: <= 85).
"""
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, diff
mp.dps = 50
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def e(s): return exp(2j * pi * s)
phi = (1 + sqrt(5)) / 2

def ST(x, q, K):
    S = [mpc(0), mpc(1)]; T = [mpc(1), mpc(0)]          # index k + 1
    for k in range(1, K + 1):
        S.append(S[-1] + x * q**(k-1) * S[-2]); T.append(T[-1] + x * q**(k-1) * T[-2])
    return S, T                                         # S[k+1] = S_k
def dST(x, q, K):
    """derivatives in x of S_k, T_k by the recurrence."""
    S, T = ST(x, q, K)
    dS = [mpc(0), mpc(0)]; dT = [mpc(0), mpc(0)]
    for k in range(1, K + 1):
        dS.append(dS[-1] + q**(k-1) * S[k-1] + x * q**(k-1) * dS[-2])
        dT.append(dT[-1] + q**(k-1) * T[k-1] + x * q**(k-1) * dT[-2])
    return S, T, dS, dT
def fracs(mmax):
    for m in range(5, mmax + 1, 10):
        for h in range(1, m):
            if gcd(h, m) == 1 and h % 5 in (1, 4): yield h, m

print("A. Lemma P316")
wa = wb = wsum = 0; n = 0
for h, m in fracs(55):
    zeta = e(mpf(h) / m); n += 1
    S, T, dS, dT = dST(1 / zeta, zeta, m)
    Nm = [[S[m+1], T[m+1]], [S[m], T[m]]]
    want = [[-1/phi, 0], [zeta*sqrt(5), phi]]
    wa = max(wa, max(abs(Nm[i][j] - want[i][j]) for i in range(2) for j in range(2)))
    S1, T1, dS1, dT1 = dST(mpc(1), zeta, m)
    Sp = dS1[m]                                        # S'_{m-1}(1)
    wb = max(wb, abs(dS[m+1] / zeta + m / sqrt(5) - Sp))
    ssum = sum((-1)**j * zeta**(-(j*(j+1)//2)) * S1[j+1] * S1[j+2] for j in range(m - 1)) / phi
    wsum = max(wsum, abs(ssum - Sp))
ok(wa < 1e-40, "P316 (a): N(1/zeta; zeta) = (-1/phi 0; zeta sqrt5 phi) at all %d fractions, odd 5 | m <= 55, h = +-1: %.1e" % (n, wa))
ok(wb < 1e-40 and wsum < 1e-40, "P316 (b): zeta^{-1} S'_m(1/zeta) + m/sqrt5 = S'_{m-1}(1) and the sum formula, same fractions: %.1e, %.1e" % (wb, wsum))

def amp(z, zeta, m, wfun):
    w = wfun(z); y = w ** (mpf(1) / m)
    s = mpc(0); P = mpc(1)
    for r in range(m):
        if r: P *= 1 + zeta**r * y
        s += zeta**(r*(r+1)//2) * (z*y)**r * P
    return s
wc = 0
for h, m in [(1, 5), (4, 15), (11, 15), (6, 25)]:
    zeta = e(mpf(h) / m)
    # the branch with w(zeta) = 1/phi: w = (-1 + sqrt(1 + 4 z^{-m}))/2 near z^m = 1
    wfun = lambda z: (-1 + sqrt(1 + 4 * z**(-m))) / 2
    dA = diff(lambda z: amp(z, zeta, m, wfun), zeta) * zeta
    w = 1/phi; y = phi ** (-mpf(1)/m)
    A1 = amp(mpc(1), zeta, m, wfun)
    S1, T1, dS1, dT1 = dST(mpc(1), zeta, m)
    closed = -m / ((1 + w) * zeta * y**2 * (1 + y) * A1.conjugate()) * dS1[m]
    wc = max(wc, abs(dA - closed) / abs(closed))
ok(wc < 1e-30, "P316 (c): z dA/dz at z = zeta (numerical derivative of the amplitude) = the closed form, 4 fractions: %.1e (relative)" % wc)
zeta = e(mpf(1)/5); S, T, dS, dT = dST(mpc(1), zeta, 5)
ok(abs(dS[5] - (1/zeta - 1)) < 1e-45 and abs(abs(dS[5]) - 2*sin(pi/5)) < 1e-45, "P316 (d): S'_4(1; e(1/5)) = zeta^{-1} - 1, modulus 2 sin(pi/5)")

print("B. Theorem 249")
def F(z, q):
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 + q**n
        term = z**n * q**(n*(n+1)//2) * P; s += term
        if n > 50 and abs(q)**(n*(n+1)/2) * abs(P) < mpf(10)**-45: return s
        n += 1
rows = []
for h, m in [(11, 15), (14, 25), (16, 35), (19, 45)]:
    zeta = e(mpf(h) / m)
    S1, T1, dS1, dT1 = dST(mpc(1), zeta, m)
    C = sqrt(pi / (5*m)) * phi**(mpf(1)/m) * abs(dS1[m])
    rr = []
    for Tm in (mpf('0.016'), mpf('0.008'), mpf('0.004')):
        t = Tm / m**2
        rr.append(abs(F(zeta, zeta * exp(-t))) / (C * sqrt(t) * exp(pi**2 / (60 * Tm))))
    rows.append((h, m, rr))
    print("   %d/%d: |F|/prediction at m^2t = 0.016, 0.008, 0.004: %s" % (h, m, ', '.join('%.6f' % float(x) for x in rr)))
ok(all(abs(r[2][2] - 1) < abs(r[2][0] - 1) and abs(r[2][2] - 1) < 2e-3 for r in rows),
   "Theorem 249 at 4 cusps not used in v237: the ratio tends to 1 (within 2e-3 at m^2t = 0.004)")

print("C. Observation M99 (a)")
mp.dps = 30
mn = None; cnt = 0
for h, m in fracs(125):
    zeta = e(mpf(h) / m)
    S1, T1, dS1, dT1 = dST(mpc(1), zeta, m)
    v = abs(dS1[m]); cnt += 1
    mn = v if mn is None or v < mn else mn
ok(mn > 1, "M99 (a): S'_{m-1}(1; zeta) != 0 at all %d fractions with odd 5 | m <= 125, h = +-1 (min modulus %.6f)" % (cnt, mn))
print("\n%d of %d checks passed" % (N_OK, N_ALL))
