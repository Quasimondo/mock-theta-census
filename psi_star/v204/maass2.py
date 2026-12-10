"""Addendum v204: the cone sums of the second family are the two halves of the Maass forms of
Bringmann, Lovejoy and Rolen for F_2(k, l), F_4(k, l) (arXiv:1603.01783).

Second family: p = 2k+2, p' = 2k+1, A = diag(2p, -2p'), Q(r) = p r1^2 - p' r2^2, B(r, s) = 2p r1 s1 - 2p' r2 s2,
b = (1/(4p), 1/(4p')), a = (al/(2p), be/(2p')) with al even in [0, 2k], be odd in [1, 2k-1].
X = 2p n + al, Y = 2p' nu + be:  Q(a + (n, nu)) = (p' X^2 - p Y^2)/(4 p p').
N+_(al,be)(q) = sum_{p'|X| > p|Y|} (-1)^(n+nu) q^((p'X^2 - pY^2 - p'al^2 + p be^2)/(8pp')),
N-_(al,be)(Q) = sum_{|X| < |Y|}    (-1)^(n+nu) Q^((pY^2 - p'X^2 + p'al^2 - p be^2)/(8pp')).

A. exact power series, k <= 3, all l:  F_2(k, l; q) = (1/2) N+_(2k,be),  F_4(k, l; q) = -N+_(0,be),  be = 2k+1-2l
   (F_2 = average of even and odd partial sums; F_4 with (q^2;q^2)_{n-1}).
B. Lemma P225 (i): weights and phases from the definition of Zwegers' function as quoted in v95 section 1,
   on a box of lattice points, k <= 4.
C. the K-Bessel series: Phi_{a,b}(-1/tau) against the right side of Zwegers' formula (S) with Phi in place of
   Phi-hat.  First the first family (k = 1, 2; known, v99) as a test of the program, then the second family
   (k = 1, 2, 3; every component).
D. k = 1: u_(2,1)(tau) is half of Cohen's form at 4 tau: u(-1/(32 tau)) = conj(u(tau)).

python3 maass2.py      (a few seconds)
"""
import sys, math, cmath
from fractions import Fraction as Fr
import numpy as np
from scipy.special import k0
ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print("  [%s] %s %s" % ("pass" if ok else "FAIL", name, extra), flush=True)

# ------------------------------------------------------------------ exact series
def pmul(a, b, L):
    c = [0]*L
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), L - i)):
                y = b[j]
                if y: c[i + j] += x*y
    return c
def shift(a, e, L): return ([0]*e + list(a))[:L] if e < L else [0]*L
GA = {}
def gauss(A, B, L):
    if B < 0 or B > A: return [0]*L
    if B == 0 or B == A: return [1] + [0]*(L - 1)
    key = (A, B, L)
    if key not in GA:
        x = gauss(A - 1, B - 1, L); y = shift(gauss(A - 1, B, L), B, L)
        GA[key] = [u + v for u, v in zip(x, y)]
    return GA[key]
def H(n, k, l, b, L):
    """H_n(k, l; b; q) = sum_{0 <= n_1 <= ... <= n_{k-1} <= n} prod_j q^(n_j^2 + (1-b) n_j)
       [n_{j+1} - n_j - b j + sum_{r <= j} (2 n_r + chi(l > r)); n_{j+1} - n_j],  n_k = n"""
    if k == 1: return [1] + [0]*(L - 1)
    tot = [0]*L
    def rec(j, prev, ns, e, pol):
        # ns = (n_1..n_j) chosen; pol = product of the binomials for the steps completed so far
        if j == k - 1:
            seq = ns + [n]; jj = k - 1
            top = seq[jj] - seq[jj-1] - b*jj + sum(2*seq[r-1] + (1 if l > r else 0) for r in range(1, jj + 1))
            g = pmul(pol, gauss(top, seq[jj] - seq[jj-1], L), L)
            g = shift(g, e, L)
            for i in range(L): tot[i] += g[i]
            return
        for m in range(prev, n + 1):
            e2 = e + m*m + (1 - b)*m
            if e2 >= L: break
            ns2 = ns + [m]; pol2 = pol
            if j >= 1:
                jj = j
                top = ns2[jj] - ns2[jj-1] - b*jj + sum(2*ns2[r-1] + (1 if l > r else 0) for r in range(1, jj + 1))
                pol2 = pmul(pol, gauss(top, ns2[jj] - ns2[jj-1], L), L)
            rec(j + 1, m, ns2, e2, pol2)
    rec(0, 0, [], 0, [1] + [0]*(L - 1))
    return tot
def F2(k, l, L):
    """twice F_2: sum of two consecutive partial sums of sum (-1)^n (q^2;q^2)_n H_n(k,l;0;q)"""
    N = L + 3
    s = [0]*L; po = [1] + [0]*(L - 1); ps = []
    for n in range(N + 1):
        t = pmul(po, H(n, k, l, 0, L), L)
        s = [u + (-1)**n*v for u, v in zip(s, t)]; ps.append(s)
        om = [0]*L; om[0] = 1
        if 2*n + 2 < L: om[2*n + 2] = -1
        po = pmul(po, om, L)
    a = [u + v for u, v in zip(ps[-1], ps[-2])]; b = [u + v for u, v in zip(ps[-2], ps[-3])]
    return a, a == b
def F4(k, l, L):
    """F_4 = 2 sum_{n >= 1} (q^2;q^2)_{n-1} (-q)^n H_n(k,l;1;q)"""
    s = [0]*L; po = [1] + [0]*(L - 1)
    for n in range(1, L):
        t = shift(pmul(po, H(n, k, l, 1, L), L), n, L)
        s = [u + 2*(-1)**n*v for u, v in zip(s, t)]
        om = [0]*L; om[0] = 1
        if 2*n < L: om[2*n] = -1
        po = pmul(po, om, L)
    return s
def cones(k, al, be, L):
    """N+ and N- as lists of coefficients below q^L"""
    p, pp = 2*k + 2, 2*k + 1
    R = int(math.sqrt(8*L)) + 6
    Np = [0]*L; Nm = [0]*L
    for n in range(-R, R + 1):
        for v in range(-R, R + 1):
            X = 2*p*n + al; Y = 2*pp*v + be
            num = pp*X*X - p*Y*Y - pp*al*al + p*be*be
            assert num % (8*p*pp) == 0
            e = num//(8*p*pp); sg = 1 - 2*((n + v) % 2)
            assert abs(X) != abs(Y) and pp*abs(X) != p*abs(Y)
            if pp*abs(X) > p*abs(Y):
                assert e >= 0
                if e < L: Np[e] += sg
            elif abs(X) < abs(Y):
                assert e <= 0
                if -e < L: Nm[-e] += sg
    return Np, Nm
print("A. positive halves as exact power series")
for k, L in ((1, 120), (2, 70), (3, 40)):
    ok = True; stable = True
    for l in range(1, k + 1):
        be = 2*k + 1 - 2*l
        f2, st = F2(k, l, L); stable &= st
        Np, _ = cones(k, 2*k, be, L)
        ok &= (f2 == Np)                      # 2 F_2 = N+
        f4 = F4(k, l, L); Np0, _ = cones(k, 0, be, L)
        ok &= (f4 == [-x for x in Np0])
    report("k = %d, all l: 2 F_2 = N+_(2k,be) and F_4 = -N+_(0,be) below q^%d (averages stable: %s)" % (k, L, stable), ok and stable)
_, Nm = cones(1, 2, 1, 40); _, Nm0 = cones(1, 0, 1, 40)
print("     k = 1: N-_(2,1) =", Nm[:12], " N-_(0,1) =", Nm0[:12])

# ------------------------------------------------------------------ B
print("B. weights and phases from the quoted definition")
def sgn(x): return (x > 0) - (x < 0)
for k in range(1, 5):
    p, pp = 2*k + 2, 2*k + 1; M = 4*k + 3
    A1, A2 = M + 1, M - 1                           # A = diag(M+1, 1-M)
    assert (A1, A2) == (2*p, 2*pp)
    # c_l = ((-1)^l (M-1), M+1)/sqrt(M^2-1); c_l-perp with B(c, c-perp) = 0: (1, -+1) up to a positive factor
    c = {1: (-(M - 1), M + 1), 2: ((M - 1), M + 1)}
    cperp = {1: (1, -1), 2: (1, 1)}
    Bf = lambda r, s: A1*r[0]*s[0] - A2*r[1]*s[1]
    ok = all(Bf(c[i], cperp[i]) == 0 for i in (1, 2))
    ok &= all(Fr(A1*x[0]**2 - A2*x[1]**2, 2*(M*M - 1)) == -1 for x in c.values())       # Q(c) = -1
    ok &= Bf(c[1], c[2]) < 0
    ok &= all(A1*x[0]**2 - A2*x[1]**2 > 0 for x in cperp.values())                       # Q(c-perp) > 0
    b = (Fr(1, 4*p), Fr(1, 4*pp))
    for al in range(0, 2*k + 1, 2):
        for be in range(1, 2*k, 2):
            for n in range(-6, 7):
                for v in range(-6, 7):
                    r = (Fr(al, 2*p) + n, Fr(be, 2*pp) + v)
                    X = 2*p*n + al; Y = 2*pp*v + be
                    rho = Fr(1 - sgn(Bf(r, c[1])*Bf(r, c[2])), 2)
                    rhop = Fr(1 - sgn(Bf(r, cperp[1])*Bf(r, cperp[2])), 2)
                    ok &= rho == (1 if pp*abs(X) > p*abs(Y) else 0)
                    ok &= rhop == (1 if abs(X) < abs(Y) else 0)
                    Qr = p*r[0]**2 - pp*r[1]**2
                    ok &= Qr == Fr(pp*X*X - p*Y*Y, 4*p*pp) and Qr != 0
                    ok &= (Bf(r, b) - Bf((Fr(al, 2*p), Fr(be, 2*pp)), b)) == Fr(n - v, 2)
    report("k = %d: c-perp = (1, -+1); rho = 1 on p'|X| > p|Y|, rho-perp = 1 on |X| < |Y|, no points on the edges; Q(r) = (p'X^2 - pY^2)/(4pp'); e(B(r,b)) = (-1)^(n+nu) e(B(a,b))" % k, ok)

# ------------------------------------------------------------------ C
def Phi(A1, A2, a, b, tau, cut=8.0, R=9):
    """Zwegers' Phi_{a,b}(tau) for A = diag(A1, -A2) (definition as quoted in v95 section 1; sgn(t2 - t1) = +1)"""
    u, v = tau.real, tau.imag
    n = np.arange(-R, R + 1)[:, None]; m = np.arange(-R, R + 1)[None, :]
    r1 = a[0] + n + 0.0*m; r2 = a[1] + m + 0.0*n
    Qr = (A1*r1*r1 - A2*r2*r2)/2
    # B(r, c1) B(r, c2) is a positive multiple of r2^2 - r1^2;  B(r, c1p) B(r, c2p) = A1^2 r1^2 - A2^2 r2^2
    d = np.abs(r1) - np.abs(r2); dp = A1*np.abs(r1) - A2*np.abs(r2)
    eps = 1e-9
    rho = np.where(d > eps, 1.0, np.where(d < -eps, 0.0, 0.5))
    rhop = np.where(dp < -eps, 1.0, np.where(dp > eps, 0.0, 0.5))
    w = rho + rhop
    keep = (w > 0) & (np.abs(Qr) <= cut) & (np.abs(Qr) > 1e-12)
    Br = A1*r1*b[0] - A2*r2*b[1]
    q = Qr[keep]
    return math.sqrt(v)*np.sum(w[keep]*np.exp(2j*np.pi*(q*u + Br[keep]))*k0(2*np.pi*np.abs(q)*v))
def S_test(A1, A2, a, b, tau):
    lhs = Phi(A1, A2, a, b, -1/tau)
    rhs = 0
    for j in range(A1):
        for l in range(A2):
            rhs += Phi(A1, A2, (-b[0] + j/A1, -b[1] + l/A2), a, tau)
    rhs *= cmath.exp(2j*math.pi*(A1*a[0]*b[0] - A2*a[1]*b[1]))/math.sqrt(A1*A2)
    return abs(lhs - rhs), abs(lhs)
print("C. Phi_{a,b}(-1/tau) against (S) with Phi on the right")
TAUS = (complex(0.3, 0.9), complex(-0.4, 1.1))
for k in (1, 2):
    p, pp = 2*k + 3, 2*k + 1; worst = 0; size = 0
    for al in range(1, 2*k + 2, 2):
        for be in range(1, 2*k, 2):
            for tau in TAUS:
                d, s = S_test(p, pp, (al/(2*p), be/(2*pp)), (1/(2*p), 1/(2*pp)), tau); worst = max(worst, d); size = max(size, s)
    report("first family (test of the program), k = %d, %d components, two tau: largest difference %.1e (largest |Phi| %.2f)" % (k, k*(k + 1), worst, size), worst < 1e-11)
for k in (1, 2, 3):
    p, pp = 2*k + 2, 2*k + 1; worst = 0; size = 0; rows = []
    for al in range(0, 2*k + 1, 2):
        for be in range(1, 2*k, 2):
            dd = 0
            for tau in TAUS:
                d, s = S_test(2*p, 2*pp, (al/(2*p), be/(2*pp)), (1/(4*p), 1/(4*pp)), tau); dd = max(dd, d); size = max(size, s)
            rows.append("(%d,%d): %.1e" % (al, be, dd)); worst = max(worst, dd)
    report("second family, k = %d, %d components, two tau: largest difference %.1e (largest |Phi| %.2f)" % (k, (k + 1)*k, worst, size), worst < 1e-11)
    print("     " + "  ".join(rows))

# ------------------------------------------------------------------ D
print("D. k = 1 and Cohen's form")
def U(k, al, be, tau, cut=8.0):
    p, pp = 2*k + 2, 2*k + 1
    a = (al/(2*p), be/(2*pp)); b = (1/(4*p), 1/(4*pp))
    return Phi(2*p, 2*pp, a, b, tau, cut)*cmath.exp(-2j*math.pi*(2*p*a[0]*b[0] - 2*pp*a[1]*b[1]))
worst = 0
for tau in (complex(0.02, 0.17), complex(-0.05, 0.2), complex(0.1, 0.15)):
    worst = max(worst, abs(U(1, 2, 1, -1/(32*tau), 30.0) - U(1, 2, 1, tau, 30.0).conjugate()))
report("u_(2,1)(-1/(32 tau)) = conj(u_(2,1)(tau)) at three tau: largest difference %.1e" % worst, worst < 1e-11)
print("all checks passed:", all(ALL))
