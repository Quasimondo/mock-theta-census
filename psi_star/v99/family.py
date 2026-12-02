"""Addendum v99: for every k the Maass forms of Bringmann-Lovejoy-Rolen for F_1(k, l), F_3(k, l) lie in one
vector of k(k+1) Maass forms for SL_2(Z).

Quadratic form Q(r) = ((2k+3) r1^2 - (2k+1) r2^2)/2, p = 2k+3, p' = 2k+1.  Cosets a = (al/(2p), be/(2p')),
al = 1, 3, ..., 2k+1, be = 1, 3, ..., 2k-1.  u_{al,be}(tau) = sqrt(v) sum_{n,nu} w(r) (-1)^(n+nu) K_0(2 pi |Q(r)| v) e(Q(r) u),
r = a + (n, nu), X = 2p n + al, Y = 2p' nu + be, Q(r) = X^2/(8p) - Y^2/(8p'),
w = 1 on p'|X| > p|Y| (Q > 0), w = 1, 1/2 on |X| <, = |Y| (Q < 0), w = 0 otherwise.

A. W_k[(al,be),(al',be')] = (4/sqrt(p p')) cos(pi al al'/(2p)) cos(pi be be'/(2p')):  W_k^2 = 1 (k <= 6), W_1 = N.
B. U(-1/tau) = W_k U(tau) and U(tau+1) = diag(e(al^2/(8p) - be^2/(8p'))) U(tau) from the K-Bessel series, k = 2, 3.
C. k = 2, exactly as power series: the positive halves of the components al = 5 and al = 1 against
   q^{Q(a)} F_1(2, l; q) and q^{Q(a)} F_3(2, l; q), l = 1, 2 (be = 5 - 2l).
D. k = 2: the limits of the two halves at rational points against the finite sums of F_1(2, l), F_3(2, l) at the
   root of unity (Richardson in the height; double precision).

python3 family.py      (about two minutes)
"""
import sys, math
import numpy as np
from functools import lru_cache
from mpmath import mp, mpf, mpc, besselk, exp, pi, sqrt, cos, matrix, nstr

def comps(k):
    return [(al, be) for al in range(1, 2*k + 2, 2) for be in range(1, 2*k, 2)]

def Wmat(k, f=float):
    p, pp = 2*k + 3, 2*k + 1; C = comps(k)
    if f is float:
        return np.array([[4/np.sqrt(p*pp)*np.cos(np.pi*a*a2/(2*p))*np.cos(np.pi*b*b2/(2*pp)) for (a2, b2) in C] for (a, b) in C])
    return matrix([[4/sqrt(mpf(p*pp))*cos(pi*a*a2/(2*mpf(p)))*cos(pi*b*b2/(2*mpf(pp))) for (a2, b2) in C] for (a, b) in C])

print("A. the matrix W_k")
for k in range(1, 7):
    W = Wmat(k)
    print("   k = %d: %d components, max |W^2 - 1| = %.1e, max |W - W^T| = %.1e" % (k, len(W), np.max(np.abs(W @ W - np.eye(len(W)))), np.max(np.abs(W - W.T))))
s1, s2 = np.sin(np.pi/5), np.sin(2*np.pi/5)
W1 = Wmat(1)                      # order of components: (1,1), (3,1); N of v93 has the order (3,1), (1,1)
print("   k = 1 against N of v93: %.1e" % np.max(np.abs(W1[::-1, ::-1] - 2/np.sqrt(5)*np.array([[-s2, s1], [s1, s2]]))))

def lattice(k, al, be, cut):
    """(coefficients, |Q|) of the positive and of the negative cone for the coset (al, be)"""
    p, pp = 2*k + 3, 2*k + 1
    Rn = int(np.sqrt(cut)) + 3; Rv = int(np.sqrt(p*cut/pp)) + 3
    n = np.arange(-Rn, Rn + 1)[:, None]; v = np.arange(-Rv, Rv + 1)[None, :]
    X = 2*p*n + al; Y = 2*pp*v + be
    Qr = X.astype(float)**2/(8*p) - Y.astype(float)**2/(8*pp)
    sg = np.where((n + v) % 2 == 0, 1.0, -1.0)
    pos = (pp*np.abs(X) > p*np.abs(Y)) & (Qr <= cut)
    ins = (np.abs(X) < np.abs(Y)) & (-Qr <= cut); bd = (np.abs(X) == np.abs(Y)) & (-Qr <= cut)
    return (sg[pos], Qr[pos]), (np.concatenate((sg[ins], sg[bd]/2)), np.concatenate((-Qr[ins], -Qr[bd])))

# ---------------------------------------------------------------- B
mp.dps = 25
print("B. the vector from the K-Bessel series")
for k in (2, 3):
    C = comps(k); p, pp = 2*k + 3, 2*k + 1
    LAT = [lattice(k, al, be, 14.0) for (al, be) in C]
    def U(tau):
        x, y = tau.real, tau.imag
        out = []
        for (cp, ep), (cn, en) in LAT:
            s = sum(mpf(float(c))*besselk(0, 2*pi*mpf(float(e))*y)*exp(2j*pi*mpf(float(e))*x) for c, e in zip(cp, ep))
            s += sum(mpf(float(c))*besselk(0, 2*pi*mpf(float(e))*y)*exp(-2j*pi*mpf(float(e))*x) for c, e in zip(cn, en))
            out.append(sqrt(y)*s)
        return matrix(out)
    W = Wmat(k, mpf)
    for tau in (mpc('0.3', '0.9'), mpc('-0.4', '1.1')):
        u0 = U(tau); uS = U(-1/tau); uT = U(tau + 1)
        dS = max(abs(v) for v in (uS - W*u0))
        dT = max(abs(uT[i] - exp(2j*pi*(mpf(al*al)/(8*p) - mpf(be*be)/(8*pp)))*u0[i]) for i, (al, be) in enumerate(C))
        print("   k = %d, tau = %s: |U(-1/tau) - W U(tau)| = %s, |U(tau+1) - D U(tau)| = %s, max |u| = %s" % (k, nstr(tau, 3), nstr(dS, 2), nstr(dT, 2), nstr(max(abs(v) for v in u0), 3)), flush=True)

# ---------------------------------------------------------------- C  (k = 2, exact series)
ORD = 160
def pmul(a, b):
    c = [0]*(ORD + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:ORD + 1 - i]):
                if y: c[i + j] += x*y
    return c
def pshift(a, e):
    return ([0]*e + a)[:ORD + 1] if e <= ORD else [0]*(ORD + 1)
@lru_cache(maxsize=None)
def gauss(A, B):
    """Gaussian binomial [A; B]_q as a tuple of coefficients, truncated at ORD"""
    if B < 0 or B > A: return tuple([0]*(ORD + 1))
    if B == 0 or B == A: return tuple([1] + [0]*ORD)
    x = list(gauss(A - 1, B - 1)); y = pshift(list(gauss(A - 1, B)), B)
    return tuple(u + v for u, v in zip(x, y))
def H2(n, l, b):
    """H_n(2, l; b; q) = sum_{m <= n} q^{m^2 + (1-b) m} [n + m - b + chi(l > 1); n - m]_q"""
    tot = [0]*(ORD + 1)
    for m in range(0, n + 1):
        e = m*m + (1 - b)*m
        if e > ORD: break
        g = pshift(list(gauss(n + m - b + (1 if l > 1 else 0), n - m)), e)
        tot = [u + v for u, v in zip(tot, g)]
    return tot
def F13(j, l):
    """F_1(2, l; q) (j = 1) and F_3(2, l; q) (j = 3) to order ORD"""
    tot = [0]*(ORD + 1); po = [1] + [0]*ORD      # (q;q)_n resp. (q;q)_{n-1}
    n = 0 if j == 1 else 1
    while n*(n + 1)//2 <= ORD:
        term = pshift(pmul(po, H2(n, l, 0 if j == 1 else 1)), n*(n + 1)//2)
        tot = [u + (-1)**n*v for u, v in zip(tot, term)]
        nxt = n + 1 if j == 1 else n
        om = [0]*(ORD + 1); om[0] = 1
        if nxt <= ORD: om[nxt] -= 1
        po = pmul(po, om)
        n += 1
    return tot
print("C. k = 2: positive halves as exact power series to q^%d" % ORD)
k = 2; p, pp = 7, 5
for j, al in ((1, 5), (3, 1)):
    for l in (1, 2):
        be = 5 - 2*l
        Fs = F13(j, l)
        # positive cone of the coset: exponents Q(r) = Q(a) + integer
        (cp, ep), _ = lattice(k, al, be, ORD + 2.0)
        Qa = al*al/(8*p) - be*be/(8*pp)
        co = [0]*(ORD + 1)
        for c, e in zip(cp, ep):
            m = int(round(e - Qa))
            assert abs(e - Qa - m) < 1e-9
            if 0 <= m <= ORD: co[m] += int(c)
        # F_3 = sum from n = 1 starts at q^1: compare with a shift if needed
        best = None
        for sh in (0, 1):
            for sgn in (1, -1):
                if all(co[i] == sgn*(Fs[i + sh] if i + sh <= ORD else 0) for i in range(ORD - 1)):
                    best = (sh, sgn)
        print("   F_%d(2, %d): component (al, be) = (%d, %d);  positive cone sum = sign * q^(Q(a) - shift) * F  with (shift, sign) = %s;  F = %s ..." % (j, l, al, be, best, Fs[:8]))

# ---------------------------------------------------------------- D
def polyval(c, x):
    r = 0
    for v in reversed(c): r = r*x + v
    return r
def finite(j, l, x0, al, be):
    """e(Q(a) x0) times the finite sum of F_j(2, l) at xi = e(x0) (sign and shift as found in C)"""
    from fractions import Fraction as Fr
    x0 = Fr(x0); k0 = x0.denominator; xi = np.exp(2j*np.pi*float(x0))
    tot = 0; po = 1
    n = 0 if j == 1 else 1
    top = k0 if j == 1 else k0 + 1
    while n < top:
        # H_n at xi, from the exact polynomial (degree can exceed ORD for large n; recompute without truncation)
        tot += (-1)**n*xi**(n*(n + 1)//2)*po*H2_at(n, l, 0 if j == 1 else 1, xi)
        po *= (1 - xi**(n + 1 if j == 1 else n))
        n += 1
    return tot
def gauss_at(A, B, q):
    if B < 0 or B > A: return 0
    num = 1; den = 1
    # evaluate by the recursion to avoid 0/0 at roots of unity
    row = [1] + [0]*B
    for a in range(1, A + 1):
        new = [1] + [0]*B
        for b_ in range(1, min(a, B) + 1):
            new[b_] = row[b_ - 1] + q**b_*(row[b_] if b_ <= a - 1 else 0)
        row = new
    return row[B]
def H2_at(n, l, b, q):
    return sum(q**(m*m + (1 - b)*m)*gauss_at(n + m - b + (1 if l > 1 else 0), n - m, q) for m in range(0, n + 1))
def rich(T):
    T = list(T)
    for m in range(1, len(T)):
        T = [(2**m*T[i + 1] - T[i])/(2**m - 1) for i in range(len(T) - 1)]
    return T[0]
print("D. k = 2: limits at x0 of N+_a(e(x)) from above and of -N-_a(e(-x)) from below, against e(Q(a) x0) * sign * xi^(-shift) * F_j(2, l; xi)")
from fractions import Fraction as Fr
SIGN = {1: (0, 1), 3: (0, -1)}     # (shift, sign) as found in part C
for x0 in (Fr(0), Fr(1, 2), Fr(1, 3), Fr(2, 5)):
    k0 = x0.denominator; xf = float(x0); xi = np.exp(2j*np.pi*xf)
    eps = [0.004/k0**2/2**i for i in range(6)]
    row = []
    for j, al in ((1, 5), (3, 1)):
        for l in (1, 2):
            be = 5 - 2*l; Qa = al*al/(8*p) - be*be/(8*pp)
            (cp, ep), (cn, en) = lattice(k, al, be, 37/(2*np.pi*eps[-1]))
            up = rich([np.sum(cp*np.exp(2j*np.pi*ep*complex(xf, e))) for e in eps])
            dn = rich([-np.sum(cn*np.exp(-2j*np.pi*en*complex(xf, -e))) for e in eps])
            sh, sgn = SIGN[j]
            fin = np.exp(2j*np.pi*Qa*xf)*sgn*xi**(-sh)*finite(j, l, x0, al, be)
            row.append("F_%d(2,%d): %.1e, %.1e (|.| = %.3g)" % (j, l, abs(up - fin), abs(dn - fin), abs(fin)))
    print("   x0 = %s:  " % x0 + ";  ".join(row), flush=True)
