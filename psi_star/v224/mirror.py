#!/usr/bin/env python3
"""
Addendum v224: the other side of the odd-even series (a numerical experiment).

  G(s; q) = sum_m s^m q^{m(m+1)/2}/(q^2; q^2)_m,   O(q) = G(1; q) = sum OE(n) q^n,   and term by term O(1/q) = G(-1; q) =: sum g(n) q^n.
  g(n) = (odd-even partitions of n with an even number of parts) - (those with an odd number of parts).

Part A: the identities (term by term; coefficients to q^400; a direct count for n <= 30)
Part B: q = 1: G(-1; e^{-eps}) against (2/sqrt 5)^{1/2} e^{-pi^2/(20 eps)} sum alpha_j (-eps)^j
Part C: the coefficients g(n) against (-1)^n times the series of q = -1 with the factor (1 - i) in the place of (1 + i)
Part D: G(-1; q) is not a false theta function: the size and the number of its nonzero coefficients
Part E: the literature (Kalita, Kundu, Storzer, Wang, arXiv:2607.01210, Theorem B as read on 12 Dec 2026): their v_3, v_4, v_5 are T, 1 - P and G(-1; q);
        the constants of their leading terms against the exact coefficients
Part F: Corollary 90 and Observation M91: the second term of p(n) = -V_4(n) and the positions of the sign changes, t_m + 17 sqrt(3)/216
        (against J. Kalita, arXiv:2607.20858, where the positions are floor(t_m))
Part G: Observation M92: the same for V_1(n) (against M. El Bachraoui, arXiv:2604.08013): the two-term formula and the positions of the triples of
        consecutive coefficients of the same sign, t_m + 0.5115 (even family) and u_m - 0.4313 (odd family), for n < 80000
Usage: python3 mirror.py      (about 20 seconds; mpmath)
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
# ------------------------------------------------------------------ Part E
print("E. the series v_3, v_4, v_5 of arXiv:2607.01210")
NE = 12000
def inv1p(P, k, N):                                      # P/(1 + q^k)
    for i in range(k, N + 1): P[i] -= P[i - k]
v3 = [0]*(NE + 1); P = [0]*(NE + 1); P[0] = 1; m = 0     # v_3 = T = sum (-1)^n q^{n(n+1)/2}/(-q; q)_n^2
while m*(m + 1)//2 <= NE:
    if m > 0: inv1p(P, m, NE); inv1p(P, m, NE)
    sh = m*(m + 1)//2
    for i in range(sh, NE + 1): v3[i] += (-1)**m*P[i - sh]
    m += 1
v4 = [0]*(NE + 1); P = [0]*(NE + 1); P[0] = 1; m = 0; k = 0   # v_4 = sum (-1)^n q^{2n^2}/(-q; q^2)_{2n} = 1 - P
while 2*m*m <= NE:
    while k < 2*m: k += 1; inv1p(P, 2*k - 1, NE)
    for i in range(2*m*m, NE + 1): v4[i] += (-1)**m*P[i - 2*m*m]
    m += 1
v1 = [0]*(NE + 1); P = [0]*(NE + 1); P[0] = 1; m = 0     # v_1 = sum q^{n(n+1)/2}/(-q^2; q^2)_n
while m*(m + 1)//2 <= NE:
    if m > 0: inv1p(P, 2*m, NE)
    sh = m*(m + 1)//2
    for i in range(sh, NE + 1): v1[i] += P[i - sh]
    m += 1
okE = all(v3[n] == (-1)**n*v1[n] - 2*v4[n] + (2 if n == 0 else 0) for n in range(3701))      # their (10): v_3(q) = v_1(-q) - 2 v_4(q) + 2
okE &= all(g[n] == Gser(-1, 60)[n] for n in range(61))
rows = []
for n in (400, 900, 1600, 2500, 3600):
    w = sqrt(V*n); base = (-1)**n*exp(w)/sqrt(mpf(n))*cos(w + pi/4)
    r3 = v3[n]/(-base/mpf(3)**mpf('0.25')); r4 = v4[n]/(base/(2*mpf(3)**mpf('0.25')))
    rows.append("n = %d: %s, %s" % (n, nstr(r3, 6), nstr(r4, 6))); okE &= abs(r3 - 1) < 0.2 and abs(r4 - 1) < 0.2
lo = []
for n in range(3000, 3700):
    w = sqrt(V*n); L = (-1)**n*exp(w)/sqrt(mpf(n))/(2*mpf(3)**mpf('0.25')); c = cos(w + pi/4)
    lo.append((abs(c), n, (v4[n]/L - c)*sqrt(mpf(n))))
lo.sort(); dev = [(n, nstr(a, 3), nstr(d, 4)) for a, n, d in lo[:4]]
allv = [abs(d) for a, n, d in lo]
report("the form of the remainder: (V_4(n)/L(n) - cos(sqrt(Vn) + pi/4)) sqrt(n), L(n) = (-1)^n alpha_4 n^{-1/2} e^{sqrt(Vn)}, for 3000 <= n < 3700: at most %s in modulus (smallest %s); at the four n with the smallest |cos| (n, |cos|, value): %s; "
       "so V_4 = L (cos + O(n^{-1/2})), and at a zero of the cosine V_4 is of the size n^{-1} e^{sqrt(Vn)}; the circle of the radius e^{-lambda}, lambda = sqrt(V)/(2 sqrt n): at the end of their major arc (slope sqrt 2) |e^{W/z}| e^{n lambda} = e^{%s sqrt(Vn)}"
       % (nstr(max(allv), 3), nstr(min(allv), 3), dev, nstr(mpf(1)/2 + sqrt(2)/3, 4)), max(allv) < 0.2 and all(0.05 < abs(d) < 0.09 for a, n, d in lo[:4]))
report("v_3 = v_1(-q) - 2 v_4 + 2 to q^%d (their (10)); V_3(n) and V_4(n) divided by (-1)^n alpha_j n^{-1/2} e^{sqrt(Vn)} cos(sqrt(Vn) + pi/4) with alpha_3 = -3^{-1/4}, alpha_4 = 1/(2 3^{1/4}) (their Theorem B)" % 3700, okE, "; ".join(rows))
# ------------------------------------------------------------------ Part F
print("F. the second term and the positions of the sign changes")
kap = 17*sqrt(3*V)/432; DEL = 17*sqrt(mpf(3))/216
dev2 = []
for n in list(range(3000, 3700, 7)) + list(range(11000, 11900, 9)):
    w = sqrt(V*n); L = (-1)**n*exp(w)/sqrt(mpf(n))/(2*mpf(3)**mpf('0.25'))
    two = (1 + kap/sqrt(mpf(n)))*cos(w + pi/4) + kap/sqrt(mpf(n))*sin(w + pi/4)
    dev2.append(abs((v4[n]/L - two)*n))
report("Corollary 90: (V_4(n)/L(n) - [(1 + kappa/sqrt n) cos(sqrt(Vn) + pi/4) + (kappa/sqrt n) sin(sqrt(Vn) + pi/4)]) n, kappa = 17 sqrt(3V)/432 = %s, for 200 values of n between 3000 and 11900: at most %s"
       % (nstr(kap, 8), nstr(max(dev2), 3)), max(dev2) < 0.5)
pairs = [n for n in range(40, NE) if v4[n]*v4[n + 1] > 0]
tm = lambda m: pi**2/V*(m + mpf(1)/4)**2
rows = []; mism = []; shifts = []; okF = True; used = set()
m = 2
while tm(m) + 3 < NE:
    t = tm(m); act = [n for n in pairs if abs(n - t) < 3]
    okF &= len(act) == 1 and act[0] == int(mp.floor(t + DEL)); used.update(act)
    if act and act[0] != int(mp.floor(t)): mism.append("m = %d: t_m = %s, pair at %d" % (m, nstr(t, 8), act[0]))
    if act:
        n = act[0]; ga = (-1)**n*v4[n]*sqrt(mpf(n))*exp(-sqrt(V*n)); gb = (-1)**(n + 1)*v4[n + 1]*sqrt(mpf(n + 1))*exp(-sqrt(V*(n + 1)))
        shifts.append(n + ga/(ga - gb) - t)
    m += 1
okF &= used == set(pairs) and len(mism) == 2
report("Observation M91: V_4(n) V_4(n+1) > 0 for exactly %d values of n in [40, %d): n = floor(t_m + 17 sqrt(3)/216), m = 2, ..., %d, t_m = pi^2 (4m+1)^2/(16 V); floor(t_m) is a different number for: %s; "
       "the zero of the linear interpolant of (-1)^n V_4(n) sqrt(n) e^{-sqrt(Vn)} between the two members of a pair, minus t_m: %s, %s, %s at m = 5, 15, %d (17 sqrt(3)/216 = %s)"
       % (len(pairs), NE, m - 1, "; ".join(mism), nstr(shifts[3], 6), nstr(shifts[13], 6), nstr(shifts[-1], 6), m - 1, nstr(DEL, 8)), okF and abs(shifts[-1] - DEL) < 2e-4)
# ------------------------------------------------------------------ Part G
print("G. V_1(n): the second term and the triples")
NG = 80000
w1 = [0]*(NG + 1); P = [0]*(NG + 1); P[0] = 1; m = 0
while m*(m + 1)//2 <= NG:
    if m > 0: inv1p(P, 2*m, NG)
    sh = m*(m + 1)//2
    for i in range(sh, NG + 1): w1[i] += P[i - sh]
    m += 1
ap = (3*(2 + sqrt(mpf(3))))**(-mpf(1)/4); am = (3*(2 - sqrt(mpf(3))))**(-mpf(1)/4)
pp = mpf(1)/3 + 77*sqrt(mpf(3))/216; pm = 77*sqrt(mpf(3))/216 - mpf(1)/3; rp = pp*sqrt(V)/4; rm = pm*sqrt(V)/4
Dev = 77*sqrt(mpf(3))/216 - (sqrt(mpf(3)) - sqrt(mpf(2)))/3; Dod = 77*sqrt(mpf(3))/216 - (sqrt(mpf(3)) + sqrt(mpf(2)))/3
okG = abs((ap*pp + am*pm)/(ap + am) - Dev) < mpf(10)**(-40) and abs((ap*pp - am*pm)/(ap - am) - Dod) < mpf(10)**(-40)
devs = []
for n in list(range(20000, 20400)) + list(range(79000, 79400)):
    x = sqrt(V*n)/2; sc = exp(x)/(2*sqrt(mpf(n))); k = n//2
    if n % 2 == 0: two = (-1)**k*((ap + am)*(cos(x) - sin(x)) + 2*(ap*rp + am*rm)*cos(x)/sqrt(mpf(n)))
    else: two = -(-1)**k*((ap - am)*(cos(x) + sin(x)) + 2*(ap*rp - am*rm)*sin(x)/sqrt(mpf(n)))
    devs.append(abs((w1[n]/sc - two)*n))
okG &= max(devs) < 5
sg = lambda v: (v > 0) - (v < 0)
trip = [n for n in range(250, NG - 2) if sg(w1[n]) == sg(w1[n + 1]) == sg(w1[n + 2]) != 0]
alpha = 4*pi**2/V; used = set(); out = {}
for fam, off, D in (("even", mpf(1)/4, Dev), ("odd", mpf(3)/4, Dod)):
    m = 1; cnt = good = paper = inM = failM = 0; ex = []
    while True:
        t = alpha*(m + off)**2
        if t + 4 > NG: break
        if t > 250:
            if fam == "even": Npap = 2*int(mp.floor(t/2)); Nnew = 2*int(mp.floor((t + D)/2))
            else: Npap = 2*int(mp.floor((t - 1)/2)) + 1; Nnew = 2*int(mp.floor((t + D - 1)/2)) + 1
            act = [n for n in trip if abs(n - t) < 4]; used.update(act); cnt += 1
            good += act == [Nnew]; paper += act == [Npap]
            if abs(t - mp.nint(t)) >= mpf(1)/4:
                inM += 1
                if act != [Npap]: failM += 1; ex.append("m = %d: %s, there %d, the triple begins at %d" % (m, nstr(t, 8), Npap, act[0]))
        m += 1
    out[fam] = (cnt, good, paper, inM, failM, ex); okG &= good == cnt
okG &= used == set(trip)
sig = lambda n0: ", ".join("%d: %s" % (n, "+" if w1[n] > 0 else "-") for n in range(n0, n0 + 5))
report("Observation M92: the two-term formula for V_1: (V_1(n)/(e^{x}/(2 sqrt n)) - the two terms) n, x = sqrt(Vn)/2, for 800 values of n near 20000 and 79000: at most %s; "
       "V_1(n), V_1(n+1), V_1(n+2) have the same sign for exactly %d values of n in [250, %d); even family (t_m = alpha (m + 1/4)^2, alpha = 4 pi^2/V = %s): %d values of m, the triple begins at 2 floor((t_m + %s)/2) in %d cases, at 2 floor(t_m/2) (the paper) in %d; "
       "of the %d with dist(t_m, Z) >= 1/4 the paper's index fails for %d: %s; odd family (u_m = alpha (m + 3/4)^2): %d values of m, the shifted index (shift %s) in %d cases, the paper's in %d; of the %d with dist >= 1/4 it fails for %d: %s; signs: %s; %s"
       % (nstr(max(devs), 3), len(trip), NG, nstr(alpha, 8), out["even"][0], nstr(Dev, 8), out["even"][1], out["even"][2], out["even"][3], out["even"][4], "; ".join(out["even"][5]),
          out["odd"][0], nstr(Dod, 8), out["odd"][1], out["odd"][2], out["odd"][3], out["odd"][4], "; ".join(out["odd"][5]), sig(28881), sig(25788)), okG and out["even"][4] >= 3 and out["odd"][4] >= 3)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
