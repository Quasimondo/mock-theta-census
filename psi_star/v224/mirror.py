#!/usr/bin/env python3
"""
Addendum v224: the other side of the odd-even series (a numerical experiment).

  G(s; q) = sum_m s^m q^{m(m+1)/2}/(q^2; q^2)_m,   O(q) = G(1; q) = sum OE(n) q^n,   and term by term O(1/q) = G(-1; q) =: sum g(n) q^n.
  g(n) = (odd-even partitions of n with an even number of parts) - (those with an odd number of parts).

Part A: the identities (term by term; coefficients to q^400; a direct count for n <= 30)
Part B: q = 1: G(-1; e^{-eps}) against (2/sqrt 5)^{1/2} e^{-pi^2/(20 eps)} sum alpha_j (-eps)^j
Part C: the coefficients g(n) against (-1)^n times the series of q = -1 with the factor (1 - i) in the place of (1 + i)
Part D: G(-1; q) is not a false theta function: the size and the number of its nonzero coefficients
Usage: python3 mirror.py      (about 40 seconds; mpmath)
"""
import sys, os, time
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, sin, cos, clsin, besseli, nstr, re

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v214"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v45"))
from large_orders import engine

def Gser(sgn, N):
    """coefficients of G(s; q) to q^N for s = 1, -1 (integers), and for s = i as pairs (real, imaginary)"""
    P = [0]*(N + 1); P[0] = 1; m = 0; re_ = [0]*(N + 1); im_ = [0]*(N + 1)
    while m*(m + 1)//2 <= N:
        if m > 0:
            for j in range(2*m, N + 1): P[j] += P[j - 2*m]
        sh = m*(m + 1)//2
        if sgn == 'i': cr, ci = [(1, 0), (0, 1), (-1, 0), (0, -1)][m % 4]
        else: cr, ci = sgn**m, 0
        for j in range(sh, N + 1): re_[j] += cr*P[j - sh]; im_[j] += ci*P[j - sh]
        m += 1
    return (re_, im_) if sgn == 'i' else re_

# ------------------------------------------------------------------ Part A
print("A. identities")
mp.dps = 40
q = mpf('0.7'); ok = True
for m in range(0, 12):
    qi = 1/q; d1 = mpf(1); d2 = mpf(1)
    for k in range(1, m + 1): d1 *= (1 - qi**(2*k)); d2 *= (1 - q**(2*k))
    ok &= abs(qi**(m*(m + 1)//2)/d1 - (-1)**m*q**(m*(m + 1)//2)/d2) < mpf(10)**(-30)*abs(q**(m*(m + 1)//2)/d2)
report("term by term: (1/q)^{m(m+1)/2}/(q^{-2}; q^{-2})_m = (-1)^m q^{m(m+1)/2}/(q^2; q^2)_m (m <= 11, q = 0.7), so O(1/q) = G(-1; q)", ok)
NA = 400; g = Gser(-1, NA); oe = Gser(1, NA); gr, gi = Gser('i', NA)
ok = all((-1)**n*g[n] == gr[n] + gi[n] and (-1)**n*oe[n] == gr[n] - gi[n] for n in range(NA + 1))
report("to q^400: G(-1; -q) = (1-i)/2 G(i; q) + (1+i)/2 G(-i; q) and O(-q) = (1+i)/2 G(i; q) + (1-i)/2 G(-i; q)", ok)
def count(n, least, par, k):
    if n == 0: return {k: 1}
    out = {}
    for p in range(least, n + 1):
        if p % 2 == par:
            for kk, c in count(n - p, p + 1, 1 - par, k + 1).items(): out[kk] = out.get(kk, 0) + c
    return out
ok = True
for n in range(31):
    c = count(n, 1, 1, 0); ok &= (sum(v for k, v in c.items() if k % 2 == 0) - sum(v for k, v in c.items() if k % 2 == 1) == g[n]) and sum(c.values()) == oe[n]
report("g(n) = (odd-even partitions of n with an even number of parts) - (with an odd number), counted directly for n <= 30; g(0..24) = %s" % g[:25], ok)

# the two neighbours of O in the family: G(q^{-1/2}; q) and G(q^{1/2}; q) are Rogers's sums (with p = q^{1/2})
p = mpf('0.45'); s1 = s2 = mpf(0); den = mpf(1)
for m in range(0, 40):
    if m > 0: den *= (1 - p**(4*m))
    s1 += p**(m*m)/den; s2 += p**(m*(m + 2))/den
def poch(a, b, n=400):
    out = mpf(1)
    for k in range(n): out *= (1 - a*b**k)
    return out
r1 = 1/(poch(-p**2, p**2)*poch(p, p**5)*poch(p**4, p**5)); r2 = 1/(poch(-p**2, p**2)*poch(p**2, p**5)*poch(p**3, p**5))
report("the neighbours (p = q^{1/2} = 0.45): G(q^{-1/2}; q) = sum p^{m^2}/(p^4; p^4)_m = 1/((-p^2; p^2)_inf (p; p^5)_inf (p^4; p^5)_inf) and G(q^{1/2}; q) = sum p^{m(m+2)}/(p^4; p^4)_m = 1/((-p^2; p^2)_inf (p^2; p^5)_inf (p^3; p^5)_inf): differences %s, %s"
       % (nstr(abs(s1 - r1), 3), nstr(abs(s2 - r2), 3)), abs(s1 - r1) < mpf(10)**(-30) and abs(s2 - r2) < mpf(10)**(-30))

# ------------------------------------------------------------------ Part B
print("B. q = 1")
NJ = 40; co1 = engine(1, NJ); com = engine(-1, NJ)
mp.dps = 60
y5 = (sqrt(5) - 1)/2; y3 = mpc(-0.5, -sqrt(3)/2)
al = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y5)*mpf(2)**j for j, (u, v) in enumerate(co1)]
be = [(mpf(u.numerator)/u.denominator + (mpf(v.numerator)/v.denominator)*y3)*mpf(2)**j for j, (u, v) in enumerate(com)]
A0 = pi**2/20; c5 = sqrt(2/sqrt(5)); V = clsin(2, pi/3); A1 = mpc(0, V/2); c3 = sqrt(2/sqrt(3))
def Gval(s, eps, dps):
    mp.dps = dps; qq = exp(-eps); tot = mpf(0); den = mpf(1); m = 0
    while True:
        if m > 0: den *= (1 - qq**(2*m))
        t = s**m*qq**(m*(m + 1)//2)/den; tot += t; m += 1
        if m*eps > 4 and abs(t) < mpf(10)**(-dps + 10): break
    mp.dps = 60; return +tot
rows = []; okB = True
for eps, dps in ((mpf(1)/8, 80), (mpf(1)/16, 120), (mpf(1)/32, 200), (mpf(1)/64, 380)):
    gv = Gval(-1, eps, dps); ov = Gval(1, eps, 60)
    R = gv*exp(A0/eps)/c5; R1 = ov*exp(-A0/eps)/c5; out = []
    for J in (1, 2, 4, 8):
        d = R - sum(al[j]*(-eps)**j for j in range(J)); nx = al[J]*(-eps)**J; out.append("%s" % nstr(d/nx, 4)); okB &= abs(d/nx) < 1.5
        d1 = R1 - sum(al[j]*eps**j for j in range(J)); okB &= abs(d1/(al[J]*eps**J)) < 1.5
    rows.append("eps = 1/%d: G(-1; e^{-eps}) = %s, eps log|G| = %s, R = %s; (R - sum_{j<J} alpha_j (-eps)^j)/(the term j = J) for J = 1, 2, 4, 8: %s" % (int(1/eps), nstr(gv, 12), nstr(eps*log(abs(gv)), 6), nstr(R, 12), ", ".join(out)))
par = all((v == 0) if j % 2 == 0 else (u == v/2) for j, (u, v) in enumerate(co1))
report("R(eps) = G(-1; e^{-eps}) e^{pi^2/(20 eps)} (2/sqrt 5)^{-1/2} against the series of O at q = 1 with -eps in the place of eps (-pi^2/20 = %s; alpha_1 = %s, alpha_2 = %s); alpha_j is rational for even j and a rational multiple of sqrt 5 for odd j (j <= %d): %s"
       % (nstr(-A0, 6), nstr(al[1], 10), nstr(al[2], 10), NJ, par), okB and par, " | ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part C
print("C. the coefficients")
NMAX = 6401; g = Gser(-1, NMAX); oe = Gser(1, NMAX)
mp.dps = 60
def term(j, n): return c3*be[j]*(A1/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A1*n))
def Zn(J, n): return sum(term(j, n) for j in range(J))
def Mn(J, n): return sum(c5*al[j]*(A0/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A0*n)) for j in range(J))
rows = []; okC = True
for n in (100, 400, 401, 1600, 1601, 6400, 6401):
    J = min(30, int(sqrt(n)/2) + 2); z = Zn(J, n); w = sqrt(V*n)
    Wt = re((1 - 1j)*z); W = re((1 + 1j)*z)
    lead = (V/(6*pi**2))**mpf('0.25')*mpf(n)**(-mpf(3)/4)*exp(w)*sin(w + 3*pi/8)
    r1 = (g[n] - (-1)**n*Wt)/exp(w/2); r2 = (oe[n] - Mn(J, n) - (-1)**n*W)/exp(w/2)
    rows.append("n = %d: g(n) = %s, (-1)^n g(n)/(leading term) = %s, (g - (-1)^n W~_J) e^{-sqrt(Vn)/2} = %s; for comparison (OE - M_J - (-1)^n W_J) e^{-sqrt(Vn)/2} = %s" % (n, nstr(mpf(g[n]), 8), nstr((-1)**n*g[n]/lead, 6), nstr(r1, 4), nstr(r2, 4)))
    okC &= abs(r1) < 1 and abs(r2) < 1
report("g(n) against (-1)^n W~_J(n), W~_J = Re[(1 - i) Z_J], and OE(n) against M_J + (-1)^n W_J, W_J = Re[(1 + i) Z_J], Z_J(n) = (2/sqrt 3)^{1/2} sum_{j<J} beta_j (A_1/n)^{(j+1)/2} I_{j+1}(2 sqrt(A_1 n)); leading term (V/(6 pi^2))^{1/4} n^{-3/4} e^{sqrt(Vn)} sin(sqrt(Vn) + 3 pi/8)",
       okC, " | ".join(rows) + "   [%.0f s]" % (time.time() - T0))

# ------------------------------------------------------------------ Part D
print("D. not a false theta function")
nz = sum(1 for c in g[:401] if c != 0); big = max(abs(c) for c in g[:401])
h = [g[n] + (g[n - 1] if n else 0) for n in range(401)]
report("of the coefficients g(0..400), %d are not zero, the largest modulus is %d; (1 + q) G(-1; q) = %s ... (largest modulus to q^400: %d)" % (nz, big, h[:36], max(abs(c) for c in h)), nz > 380 and big > 10**6)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
