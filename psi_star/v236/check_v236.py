"""Independent check of addendum v236 (Claude Opus, 18 Dec 2026). Own code; nothing from antiquantum.py.

A. Lemma P314 (a): the series f1(z; zeta) summed directly (no block formula) against 2z F_[m](z; zeta)/(2z^m - 1),
   odd m <= 21, random z with |z| = 1 and |z| = 1.4; (b): radial continuity O(t) at two new roots.
B. Theorem 247 (b): F(z; zeta e^{-t}) - F_[m](z; zeta)/(1 - 2z^m) = O(t) and B(z; zeta e^{-t}) -> 0 at new (m, h, alpha),
   including alpha = 1/2 and negative alpha.
C. Lemma P315 (a): the exact S-law at new points of H, with my own eight q-series; (c): the four decay laws
   at new cusps (m = 15, 25, 35).
D. Theorem 248: (a) the limits of psi1, psi0 at m = 25, 35; (b) the reversals of F0(-omega), F1(-omega), odd m <= 25.
E. Corollary 101: (a) the finite identities at all primitive roots of odd order m <= 31; (b) the four radial limits at m = 25.
"""
import random
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, log, fabs
mp.dps = 60
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def e(s): return exp(2j * pi * s)
TOL = mpf(10) ** -50

def F(z, q):              # sum z^n q^{n(n+1)/2} (-q;q)_n
    s = mpc(0); P = mpc(1); n = 0; qn = mpc(1)
    while True:
        if n: P *= 1 + q**n
        term = z**n * q**(n*(n+1)//2) * P; s += term
        if n > 30 and abs(term) < TOL and abs(q)**(n*(n+1)/2) * abs(P) * max(1, abs(z))**n < TOL: return s
        n += 1
def Fm(z, zeta, m):        # F_[m](z; zeta)
    s = mpc(0); P = mpc(1)
    for n in range(m):
        if n: P *= 1 + zeta**n
        s += z**n * zeta**(n*(n+1)//2) * P
    return s
def f1z(z, q, nmax=None):  # sum z^{-n} q^{n^2+n}/(-q;q)_n, summed term by term
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 + q**n
        term = z**(-n) * q**(n*n + n) / P; s += term
        if nmax and n >= nmax: return s
        if not nmax and n > 40 and abs(term) < TOL: return s
        n += 1
def psi1(q): return F(1, q)
def psi0(q): return q * F(q, q)
def f1(q): return f1z(1, q)
def f0(q):                 # sum q^{n^2}/(-q;q)_n
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 + q**n
        term = q**(n*n) / P; s += term
        if n > 40 and abs(term) < TOL: return s
        n += 1
def phi0(q):               # sum q^{n^2} (-q;q^2)_n
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 + q**(2*n - 1)
        term = q**(n*n) * P; s += term
        if n > 20 and abs(q)**(n*n) * max(1, abs(P)) < TOL: return s
        n += 1
def phi1(q):               # sum q^{(n+1)^2} (-q;q^2)_n
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 + q**(2*n - 1)
        term = q**((n+1)**2) * P; s += term
        if n > 20 and abs(q)**((n+1)**2) * max(1, abs(P)) < TOL: return s
        n += 1
def F0(q):                 # sum q^{2n^2}/(q;q^2)_n
    s = mpc(0); P = mpc(1); n = 0
    while True:
        if n: P *= 1 - q**(2*n - 1)
        term = q**(2*n*n) / P; s += term
        if n > 20 and abs(term) < TOL: return s
        n += 1
def F1(q):                 # sum q^{2n^2+2n}/(q;q^2)_{n+1}
    s = mpc(0); P = 1 - q; n = 0
    while True:
        if n: P *= 1 - q**(2*n + 1)
        term = q**(2*n*n + 2*n) / P; s += term
        if n > 20 and abs(term) < TOL: return s
        n += 1

print("A. Lemma P314")
random.seed(11); worst = 0
for m in range(1, 22, 2):
    for h in [1, (m - 1)//2 or 1]:
        if gcd(h, m) != 1: continue
        zeta = e(mpf(h) / m)
        for r in (1, mpf('1.4')):
            z = r * e(mpf(random.random()))
            lhs = f1z(z, zeta)
            worst = max(worst, abs(lhs - 2*z*Fm(z, zeta, m)/(2*z**m - 1)))
ok(worst < mpf(10)**-45, "P314 (a): f1(z; zeta) summed term by term = 2z F_[m]/(2z^m - 1), odd m <= 21, |z| = 1 and 1.4: %.1e" % worst)
res = []
for (h, m, z) in [(2, 9, e(mpf('0.31'))), (3, 11, mpc(1))]:
    zeta = e(mpf(h) / m); lim = f1z(z, zeta)
    d = [abs(f1z(z, zeta * exp(-tt)) - lim) / tt for tt in (mpf('2e-4'), mpf('1e-4'), mpf('5e-5'), mpf('2.5e-5'))]
    res.append((d, abs(d[3] - d[2]) / abs(d[2] - d[1])))
for d, r in res: print("   |f1(z; zeta e^-t) - f1(z; zeta)|/t at t = 2e-4 ... 2.5e-5: %s (steps shrink by %.2f)" % (', '.join('%.1f' % x for x in d), r))
ok(all(r < 0.7 for d, r in res), "P314 (b): |f1(z; zeta e^{-t}) - f1(z; zeta)|/t converges (O(t)) at 2/9 (z = e(0.31)) and 3/11 (z = 1)")

print("B. Theorem 247 (b)")
a0 = mpf('0.1073658418')
cases = [(1, 3, mpf('0.05')), (2, 5, mpf('0.09')), (3, 7, mpf(-0.3)/7), (4, 9, mpf('0.5')/9), (5, 11, mpf('0.2')/11), (1, 1, mpf('0.37'))]
lines = []; good = True
for h, m, a in cases:
    alpha = (m * a + mpf(1)/2) % 1 - mpf(1)/2
    if alpha == -mpf(1)/2: alpha = mpf(1)/2
    assert a0 < abs(alpha) <= mpf(1)/2
    zeta = e(mpf(h) / m); z = e(a); lim = Fm(z, zeta, m) / (1 - 2*z**m)
    ds = []; Bs = []
    for T in (mpf('0.04'), mpf('0.02'), mpf('0.01')):
        t = T / m**2; q = zeta * exp(-t)
        Fv = F(z, q); ds.append(abs(Fv - lim) / t); Bs.append(abs(Fv + f1z(z, q) / (2*z)))
    good &= ds[-1] < 2 * ds[0] + 1 and Bs[-1] < Bs[0]
    lines.append("%d/%d alpha=%.3f: |F - lim|/t = %.3g, %.3g, %.3g; |B| = %.1e -> %.1e" % (h, m, alpha, ds[0], ds[1], ds[2], Bs[0], Bs[-1]))
for l in lines: print("   " + l)
ok(good, "Theorem 247 (b) at 6 new (h/m, alpha): F -> F_[m]/(1 - 2z^m) with error O(t), and B decreasing")

print("C. Lemma P315")
s1, s2 = sin(pi/5), sin(2*pi/5)
def Bvec(x):
    q = e(x); return [e(x*mpf(11)/60) * (2*psi1(q) + f1(q)), e(-x/60) * (2*psi0(q) + f0(q))]
def Dvec(y):
    p = exp(1j*pi*y)
    return [2*exp(1j*pi*y*mpf(-1)/120) * (phi0(-p) + F0(p) - 1), 2*exp(1j*pi*y*mpf(71)/120) * (phi1(-p)/p - F1(p))]
worst = 0
for x in [mpc('0.17', '0.31'), mpc('-0.41', '0.6'), mpc('0.03', '1.2'), mpc('0.29', '0.08')]:
    t = -2j*pi*x; B = Bvec(x); D = Dvec(-1/x); c = sqrt(pi/t) * 2/sqrt(5)
    rhs = [c*(s2*D[0] + s1*D[1]), c*(s1*D[0] - s2*D[1])]
    worst = max(worst, max(abs(B[i] - rhs[i]) / max(1, abs(B[i])) for i in range(2)))
ok(worst < mpf(10)**-40, "P315 (a): B(x) = (pi/t)^{1/2} S D(-1/x) at 4 new points of H: %.1e" % worst)
rat = []
for h, m in [(7, 15), (11, 15), (3, 25), (14, 25), (12, 35)]:
    zeta = e(mpf(h) / m)
    for Tm in (mpf('0.5'), mpf('0.35')):
        t = Tm / m**2; q = zeta * exp(-t)
        if h % 5 in (2, 3):
            v = abs(2*psi1(q) + f1(q)); pred = 4*sqrt(pi/(m*t))*exp(-71*pi**2/(60*m**2*t))
            v2 = abs(phi1(q) + q*F1(-q)); pred2 = 2*sqrt(pi/(m*t))*exp(-71*pi**2/(120*m**2*t))
        else:
            v = abs(2*psi0(q) + f0(q)); pred = 4*sqrt(pi/(m*t))*exp(-71*pi**2/(60*m**2*t))
            v2 = abs(phi0(q) + F0(-q) - 1); pred2 = 2*sqrt(pi/(m*t))*exp(-71*pi**2/(120*m**2*t))
        rat.append((h, m, Tm, v/pred, v2/pred2))
for r in rat: print("   %d/%d m^2t=%s: ratios %.6f, %.6f" % (r[0], r[1], mp.nstr(r[2], 3), r[3], r[4]))
ok(all(abs(r[3] - 1) < 1e-2 and abs(r[4] - 1) < 1e-2 for r in rat), "P315 (c): all four decay laws at 5 new cusps, ratios within 1e-2 of 1")

print("D. Theorem 248")
lim_ok = True
for h, m in [(2, 25), (13, 25), (12, 35), (1, 25), (11, 25), (16, 35)]:
    zeta = e(mpf(h) / m)
    if h % 5 in (2, 3): fn, partial = psi1, (lambda z_: Fm(1, z_, m))
    else: fn, partial = psi0, (lambda z_: z_ * Fm(z_, z_, m))
    L = -partial(zeta)
    errs = [abs(fn(zeta * exp(-T / m**2)) - L) / (T / m**2) for T in (mpf('0.02'), mpf('0.01'))]
    lim_ok &= errs[1] < 1.2 * errs[0] + 1e-30
    print("   %d/%d: |%s(zeta e^-t) + (.)_[m](zeta)|/t = %.4g, %.4g" % (h, m, 'psi1' if h % 5 in (2, 3) else 'psi0', errs[0], errs[1]))
ok(lim_ok, "Theorem 248 (a): psi1 -> -(psi1)_[m] at h = +-2, psi0 -> -(psi0)_[m] at h = +-1, error O(t), m = 25, 35")
worst = 0
for m in range(1, 26, 2):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        w = e(mpf(h) / m)
        P = mpc(1); s0 = mpc(0); s1_ = mpc(0)
        for n in range(m):
            if n: P *= 1 + w**(2*n - 1)
            s0 += w**(n*n) * P; s1_ += w**((n+1)**2) * P
        worst = max(worst, abs(F0(-w) - 1 - s0), abs(F1(-w) - s1_ / w))
ok(worst < mpf(10)**-45, "Theorem 248 (b): F0(-w) = 1 + (phi0)_[m](w), F1(-w) = w^{-1}(phi1)_[m](w) at all primitive roots of odd order <= 25: %.1e" % worst)

print("E. Corollary 101")
worst = 0
for m in range(1, 32, 2):
    for h in range(1, m + 1):
        if gcd(h, m) != 1: continue
        zeta = e(mpf(h) / m); w = -zeta**2
        P = mpc(1); a0_ = mpc(0); a1_ = mpc(0)
        for n in range((m - 1)//2 + 1):
            if n: P *= 1 + w**(2*n - 1)
            a0_ += w**(n*n) * P; a1_ += w**((n+1)**2) * P
        worst = max(worst, abs(a0_ - zeta * Fm(zeta, zeta, m)), abs(a1_ + zeta * Fm(1, zeta, m)))
ok(worst < mpf(10)**-45, "Corollary 101 (a): phi0(-zeta^2) = (psi0)_[m](zeta), phi1(-zeta^2) = -zeta (psi1)_[m](zeta), all primitive roots of odd order <= 31: %.1e" % worst)
res = []
for h, m in [(1, 25), (2, 25)]:
    zeta = e(mpf(h) / m); w = zeta**2
    for T in (mpf('0.02'), mpf('0.01')):
        r_ = exp(-T / m**2); q = r_ * w
        if h % 5 in (1, 4):
            p0 = zeta * Fm(zeta, zeta, m)
            res.append(max(abs(F0(q) - (1 - p0)), abs((2*F0(q) - phi0(-q)) - (2 - 3*p0))) / (T / m**2))
        else:
            p1 = Fm(1, zeta, m)
            chi1 = 2*F1(q) + phi1(-q)/q
            res.append(max(abs(F1(q) + p1/zeta), abs(chi1 + 3*p1/zeta)) / (T / m**2))
ok(res[1] < 1.2*res[0] and res[3] < 1.2*res[2], "Corollary 101 (b): F0, chi0 at omega = zeta^2 (h = 1/25) and F1, chi1 (h = 2/25) tend to the stated limits with error O(t): %.3g, %.3g; %.3g, %.3g" % tuple(res))
print("\n%d of %d checks passed" % (N_OK, N_ALL))
