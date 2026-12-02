"""Addendum v100: a first search for a q-hypergeometric form of the negative halves at k = 2 (not found).

Notation of v99: p = 2k+3, p' = 2k+1; the component of F_1(k, l) is (al, be) = (2k+1, 2k-2l+1);
T_{k,l}(Q) = -Q^{Q(a)} N^-_a(Q), the series that is asymptotic to F_1(k, l; 1/Q) at every root of unity (Corollary 6).

A. The targets: T_{1,1}, T_{2,1}, T_{2,2} to Q^24, and T/(Q;Q)_inf.
B. The formal series: F_1(k, l; 1/Q) = sum_{n >= r >= 0} Q^{n - k r^2 - (k+1) r} (1 - Q^{2r+1}) theta_r (Q)_n/((Q)_{n-r}(Q)_{n+r+1}),
   theta_r = sum_{|nu| <= r} (-1)^nu Q^{(p' nu^2 + (2k-2l+1) nu)/2}   (the Bailey pair of the paper at base 1/Q).
   Candidate: replace theta_r by minus its tail tau_r = sum_{|nu| > r}:
       cand_{k,l} = - sum_r Q^{-k r^2 - (k+1) r} (1 - Q^{2r+1}) c_r tau_r,   c_r = sum_{n >= r} Q^n (Q)_n/((Q)_{n-r}(Q)_{n+r+1}).
   k = 1: cand = 2 T exactly (this is Theorem 95 (i) of v92 in another form: part C).  k = 2: cand is not a multiple of T.
C. k = 1: the finite identity behind B:  (Q)_n sum_{r <= n} Q^{(n+1)^2 - (r+1)^2} (1 - Q^{2r+1})/((Q)_{n-r}(Q)_{n+r+1}) = sum_{N <= n} Q^{(n+1)N}/(Q)_N.
D. k = 2: (T - cand)/theta_infinity for l = 1, 2 (if the candidate failed only by a multiple of the full theta series
   with a factor independent of l, these two would agree: they do not).
E. k = 2: least-squares fit of T by the pieces P_{d,s} = sum_r Q^{-k r^2-(k+1) r}(1 - Q^{2r+1}) c_r (-1)^nu Q^{e(nu)}, nu = s (r + d),
   -3 <= d <= 6, s = +-1 (weights depending on the offset d only). k = 1 returns -1/2 for d >= 1; k = 2 has no solution.

python3 search.py      (about one minute; exact rational power series to Q^46)
"""
from fractions import Fraction as Fr
import numpy as np
ORD = 46
Z = lambda: [Fr(0)]*(ORD + 1)
def mul(a, b):
    c = Z()
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:ORD + 1 - i]):
                if y: c[i + j] += x*y
    return c
def inv(a):
    r = Z(); r[0] = Fr(1)/a[0]
    for n in range(1, ORD + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1))/a[0]
    return r
_p = {0: [Fr(1)] + [Fr(0)]*ORD}; _ip = {}
def poch(n):
    if n not in _p:
        f = Z(); f[0] = Fr(1)
        if n <= ORD: f[n] = Fr(-1)
        _p[n] = mul(poch(n - 1), f)
    return _p[n]
def ipoch(n):
    if n not in _ip: _ip[n] = inv(poch(n))
    return _ip[n]
def shift(a, e): return ([Fr(0)]*e + a)[:ORD + 1]
fmt = lambda s, n=25: ' '.join(str(c) for c in s[:n])

def target(k, l):
    """T_{k,l} = -Q^{Q(a)} N^-_a for (al, be) = (2k+1, 2k-2l+1): the cone |X| <= |Y|, weight 1/2 on the boundary"""
    p, pp = 2*k + 3, 2*k + 1; al, be = 2*k + 1, 2*k - 2*l + 1
    Qa = Fr(al*al, 8*p) - Fr(be*be, 8*pp); co = {}
    R = int((ORD*4*p*pp)**0.5/(2*pp)) + 4
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = Fr(Y*Y, 8*pp) - Fr(X*X, 8*p) + Qa
            assert e.denominator == 1
            if e <= ORD: co[int(e)] = co.get(int(e), Fr(0)) - (Fr(1) if abs(X) < abs(Y) else Fr(1, 2))*(-1)**(n + v)
    return [co.get(i, Fr(0)) for i in range(ORD + 1)]
_c = {}
def c_r(r):
    if r not in _c:
        tot = Z()
        for n in range(r, ORD + 1):
            tot = [u + v for u, v in zip(tot, shift(mul(poch(n), mul(ipoch(n - r), ipoch(n + r + 1))), n))]
        _c[r] = [tot[i] - (tot[i - 2*r - 1] if i >= 2*r + 1 else 0) for i in range(ORD + 1)]      # times (1 - Q^{2r+1})
    return _c[r]
def piece(k, l, select):
    """sum over r and the nu selected by select(r, nu) of Q^{-k r^2 - (k+1) r} (1 - Q^{2r+1}) c_r (-1)^nu Q^{e(nu)}"""
    pp = 2*k + 1; lin = 2*k - 2*l + 1; tot = {}
    for r in range(0, 45):
        base = -k*r*r - (k + 1)*r
        for nu in range(-70, 71):
            if not select(r, nu): continue
            e = (pp*nu*nu + lin*nu)//2
            if base + e + r > ORD: continue
            f = c_r(r)
            for i, v in enumerate(f):
                if v and base + e + i <= ORD: tot[base + e + i] = tot.get(base + e + i, Fr(0)) + (-1)**nu*v
    return tot
def aslist(d):
    assert not d or min(d) >= 0
    return [d.get(i, Fr(0)) for i in range(ORD + 1)]
def theta(k, l):
    pp = 2*k + 1; lin = 2*k - 2*l + 1; t = Z()
    for nu in range(-40, 41):
        e = (pp*nu*nu + lin*nu)//2
        if e <= ORD: t[e] += (-1)**nu
    return t

print("A. the targets")
TG = {}
for (k, l) in ((1, 1), (2, 1), (2, 2)):
    TG[k, l] = target(k, l)
    print("   T_{%d,%d} = %s" % (k, l, fmt(TG[k, l])))
    print("      T/(Q)_inf = %s" % fmt(mul(TG[k, l], ipoch(ORD)), 20))
print("B. the candidate with theta tails")
CD = {}
for (k, l) in ((1, 1), (2, 1), (2, 2)):
    CD[k, l] = [-x for x in aslist(piece(k, l, lambda r, nu: abs(nu) > r))]
    print("   cand_{%d,%d} = %s" % (k, l, fmt(CD[k, l])))
print("   k = 1: cand = 2 T to Q^%d: %s" % (ORD, all(a == 2*b for a, b in zip(CD[1, 1], TG[1, 1]))))
for l in (1, 2):
    ratios = set(a/b for a, b in zip(CD[2, l], TG[2, l]) if b)
    print("   k = 2, l = %d: number of different quotients cand/T among the non-zero coefficients: %d" % (l, len(ratios)))
print("C. the finite identity for k = 1, n = 0, ..., 8")
ok = True
for n in range(0, 9):
    lhs = Z()
    for r in range(0, n + 1):
        e = (n + 1)**2 - (r + 1)**2
        if e > ORD: continue
        t = shift(mul(ipoch(n - r), ipoch(n + r + 1)), e)
        t = [t[i] - (t[i - 2*r - 1] if i >= 2*r + 1 else 0) for i in range(ORD + 1)]
        lhs = [u + v for u, v in zip(lhs, t)]
    lhs = mul(lhs, poch(n))
    rhs = Z()
    for Nn in range(0, n + 1):
        if (n + 1)*Nn <= ORD: rhs = [u + v for u, v in zip(rhs, shift(ipoch(Nn), (n + 1)*Nn))]
    ok = ok and lhs == rhs
print("   holds to Q^%d: %s" % (ORD, ok))
print("D. k = 2: (T - cand)/theta_infinity")
for l in (1, 2):
    print("   l = %d: %s" % (l, fmt(mul([a - b for a, b in zip(TG[2, l], CD[2, l])], inv(theta(2, l))), 16)))
print("E. least squares with weights depending on d = |nu| - r and the sign of nu")
for (k, l) in ((1, 1), (2, 1), (2, 2)):
    keys = [(d, s) for d in range(-3, 7) for s in (1, -1)]
    P = {key: piece(k, l, lambda r, nu, key=key: (nu == key[1]*(r + key[0])) and r + key[0] >= 0 and not (r + key[0] == 0 and key[1] == -1)) for key in keys}
    emin = min(min(t) for t in P.values() if t)
    rows = list(range(emin, ORD + 1))
    A = np.array([[float(P[key].get(e, 0)) for key in keys] for e in rows])
    b = np.array([float(TG[k, l][e]) if e >= 0 else 0.0 for e in rows])
    x = np.linalg.lstsq(A, b, rcond=None)[0]
    print("   k, l = %d, %d: residual %.2e;  weights for d = 1..5, s = +: %s" % (k, l, np.linalg.norm(A @ x - b), ', '.join('%.3f' % x[keys.index((d, 1))] for d in range(1, 6))))
