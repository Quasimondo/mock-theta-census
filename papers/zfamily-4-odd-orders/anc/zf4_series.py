#!/usr/bin/env python3
"""Checks for Sections 2 to 9 of
'A two-variable family containing the fifth-order mock theta functions, IV: roots of unity of odd order'.
mpmath only, 30 digits; run without arguments (about 3 minutes).

 1  Lemma 5.1: the saddle (V' = 0, V'' = -beta), R(0) = pi^2/60, R(1/2) = -pi^2/3, R decreasing, a_0, and the
    inequalities (c), (d), (e) on grids
 2  Lemma 3.1: |E(u, tau)| |1 - u| / tau is bounded (points on and inside the unit circle)
 3  Lemma 3.2 (a): f_r(j) is the term n = jm + r of the series; (b): f_r = e^{V/T}(a_r + O(t))
 4  Lemma 4.1 for a test function, three choices of the heights
 5  Theorem 2.1 (a): |F / leading term - 1| / t settles as t -> 0 (|alpha| < a_0, A != 0); (b): F bounded for |alpha| > a_0
 6  Theorem 2.2: (F - finite sum)/t settles (even order)
 7  Lemma 8.1 (a) exactly as numbers, (b): (f_1(z; zeta e^-t) - f_1(z; zeta))/t settles
 8  Theorem 8.2: (F - saddle term - F_[m]/(1 - 2 z^m))/t settles; the value F_[m]/3 at z^m = -1
 9  Lemma 9.1 (a), (c); Lemma 9.2 (b), (c); Theorem 9.4 (b), (c) at a zero, (d), (e)
10  Lemma 9.3 and Corollary 9.5 (a), (b) for all odd m <= 25 and all h; (c) at three roots
"""
from mpmath import mp, mpf, mpc, exp, pi, log, sqrt, polylog, quad, findroot, re, im, arg, floor
from math import gcd
import time
mp.dps = 30
t0 = time.time(); results = []
def report(name, ok, note=''):
    results.append(bool(ok)); print(('PASS  ' if ok else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
phi = (1 + sqrt(5))/2
ns = lambda v, d=4: mp.nstr(v, d)

def F(z, q):
    s = mpc(0); t = mpc(1); qn = mpc(1); n = 0
    while True:
        s += t; n += 1; qn *= q; t = t*z*qn*(1 + qn)
        if abs(t) < mpf(10)**(-40) and n > 50: return s
def root_w(al):
    d = sqrt(1 + 4*exp(-2j*pi*al)); r1 = (-1 + d)/2; r2 = (-1 - d)/2
    return r1 if abs(r1) < 1 else r2
def U(X): return -X*X/2 + polylog(2, -exp(-X)) + pi**2/12
def V(al, X): return 2j*pi*al*X + U(X)
def data(m, h, a):
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a); al = m*a - floor(m*a + mpf(1)/2)
    w = root_w(al); Xs = -log(w); y = exp(-Xs/m); beta = (1 + 2*w)/(1 + w)
    return zeta, z, al, w, Xs, y, beta, V(al, Xs)
def amp(m, zeta, z, y): return sum(zeta**(r*(r+1)//2)*mp.fprod(z*y*(1 + zeta**k*y) for k in range(1, r+1)) for r in range(m))
def gfac(m, zeta, Y, half_log): return exp(-half_log/(2*m))*mp.fprod(((1 + zeta**rho*Y)/(1 + zeta**rho))**(mpf(rho)/m - mpf(1)/2) for rho in range(1, m+1))
def Fm(m, zeta, z): return sum(z**n*zeta**(n*(n+1)//2)*mp.fprod(1 + zeta**k for k in range(1, n+1)) for n in range(m))
def lead(m, h, a, t):
    zeta, z, al, w, Xs, y, beta, Vs = data(m, h, a)
    return sqrt(2*pi/(m*m*t*beta))*exp(Vs/(m*m*t))*gfac(m, zeta, y, Xs)*amp(m, zeta, z, y)
def lqp(u, Q):
    """log (u; Q)_infinity as the sum of the principal logarithms of its factors (0 < Q < 1, |u| <= 1, u != 1)"""
    J = int(mp.ceil(85/(-log(Q)))) + 2
    s = mpc(0); Qj = mpf(1)
    for j in range(J):
        s += log(1 - u*Qj); Qj *= Q
    return s
def settles(vals, tol=0.15): return abs(vals[-1] - vals[-2]) <= tol*abs(vals[-1]) + mpf(10)**(-12)

# ------------------------------------------------------------------ 1
print('--- 1  Lemma 5.1')
worst = 0
for al in [mpf(k)/40 for k in range(0, 20)]:
    w = root_w(al); Xs = -log(w)
    d1 = 2j*pi*al - Xs + log(1 + exp(-Xs)); d2 = -(1 + 2*exp(-Xs))/(1 + exp(-Xs)) + (1 + 2*w)/(1 + w)
    worst = max(worst, abs(d1), abs(d2), abs(arg(w) + arg(1 + w) + 2*pi*al))
    assert re(Xs) > 0 and 0 <= im(Xs) < 2*pi/3
report('1  (a) V\'(X*) = 0, V\'\'(X*) = -beta, arg w + arg(1 + w) = -2 pi alpha, 20 values of alpha', worst < mpf(10)**(-25), ns(worst, 2))
R = lambda al: re(V(al, -log(root_w(al))))
report('1  (b) R(0) = pi^2/60 and R(1/2 - 1e-12) near -pi^2/3', abs(R(0) - pi**2/60) < mpf(10)**(-25) and abs(R(mpf(1)/2 - mpf(10)**(-12)) + pi**2/3) < mpf(10)**(-5))
vals = [R(mpf(k)/200) for k in range(0, 100)]
report('1  (b) R strictly decreasing on a grid of 100 points', all(vals[i] > vals[i+1] for i in range(99)))
a0 = findroot(R, mpf('0.1'))
report('1  a_0 = 0.1073658418...', abs(a0 - mpf('0.1073658418')) < mpf(10)**(-9), mp.nstr(a0, 15))
okc = okd = oke = True
for al in (mpf(0), mpf('0.1'), mpf('0.3'), mpf('0.5')):
    for si in range(0, 13):
        s = mpf(si)/4
        oke = oke and U(s) <= pi**2/60 + mpf(10)**(-25) and U(s) <= s*log(2) + mpf(10)**(-25) and U(s) <= pi**2/12 - s*s/2
        for yi in range(-11, 12):
            yy = mpf(yi)*pi/12*mpf('0.999')
            X = mpc(s, yy)
            if abs(yy) <= 2*pi/3:
                okc = okc and re(-(1 + 2*exp(-X))/(1 + exp(-X))) <= -2 + 2/sqrt(3) + mpf(10)**(-25)
            okd = okd and re(V(al, X)) <= U(s) - 2*pi*al*yy + mpf(3)/4*yy*yy + mpf(10)**(-20)
report('1  (c), (d), (e) on grids (4 values of alpha, 13 of s, 23 of y)', okc and okd and oke)

# ------------------------------------------------------------------ 2
print('--- 2  Lemma 3.1')
worst = 0
rho_ = lambda v: 1/(1 - exp(-v)) - 1/v - mpf(1)/2
for tau in (mpf('0.2'), mpf('0.05'), mpf('0.01')):
    Q = exp(-2*tau)
    for u in (mpc('0.3', '0.4'), exp(2j), exp(mpc(0, '0.3')), mpf(-1), mpc('-0.6', '0.8')):
        E = -lqp(u, Q) - polylog(2, u)/(2*tau) + log(1 - u)/2
        worst = max(worst, abs(E)*abs(1 - u)/tau)
report('2  |E| |1 - u| / tau bounded (15 points)', worst < 1, 'largest ' + ns(worst))

# ------------------------------------------------------------------ 3
print('--- 3  Lemma 3.2')
def fr(m, h, a, t, r, x):
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a); al = m*a - floor(m*a + mpf(1)/2); Q = exp(-m*t)
    pr = mpc(1)
    for rho in range(1, m+1):
        eps = 1 if rho <= r else 0
        u0 = -zeta**rho*exp(-rho*t); ux = -zeta**rho*exp(-(rho + m*eps)*t)*exp(-m*t*x)
        pr *= exp(lqp(u0, Q) - lqp(ux, Q))
    return zeta**(r*(r+1)//2)*z**r*exp(2j*pi*al*x)*exp(-t*(m*x + r)*(m*x + r + 1)/2)*pr
worst = 0
for (m, h, a) in [(3, 1, mpf('0.17')), (5, 2, mpf('0.31')), (7, 3, mpf('0.44'))]:
    t = mpf('0.01'); zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a); q = zeta*exp(-t)
    for j in (0, 1, 3):
        for r in range(m):
            n = j*m + r
            term = z**n*q**(n*(n+1)//2)*mp.fprod(1 + q**k for k in range(1, n+1))
            worst = max(worst, abs(fr(m, h, a, t, r, j) - term)/abs(term))
report('3  (a) f_r(j) = term of n = jm + r (3 cases, j = 0, 1, 3, all r)', worst < mpf(10)**(-24), ns(worst, 2))
vals = []
m, h, a = 5, 2, mpf('0.31'); zeta, z, al, w, Xs, y, beta, Vs = data(m, h, a); X = mpc('0.7', '0.5'); r = 3
for T in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
    t = T/(m*m); Y = exp(-X/m)
    ar = zeta**(r*(r+1)//2)*(z*Y)**r*mp.fprod(1 + zeta**rho*Y for rho in range(1, r+1))*gfac(m, zeta, Y, X)
    vals.append(abs(fr(m, h, a, t, r, X/T)/(exp(V(al, X)/T)*ar) - 1)/t)
report('3  (b) |f_r / (e^{V/T} a_r) - 1| / t settles', settles(vals), ', '.join(ns(v) for v in vals))

# ------------------------------------------------------------------ 4
print('--- 4  Lemma 4.1')
f = lambda x: exp(mpc('-0.9', '0.7')*x)/(1 + x*x)
ssum = sum(f(j) for j in range(1, 120))
def Gam(c, g):
    c = mpf(c)
    v = quad(lambda yy: 1j*g(mpf(1)/2 + 1j*yy), [0, c]) if c != 0 else 0
    return v + quad(lambda s: g(s + 1j*c), [mpf(1)/2, 1, 2, 3, 5, 8, 12, 18, 26, 40, 60, 90, 120])
worst = 0
for (e0, ep, em) in [(0, '0.3', '0.3'), ('0.2', '0.4', '0.1'), ('-0.25', '0.15', '0.35')]:
    val = Gam(e0, f) + Gam(ep, lambda x: f(x)*exp(2j*pi*x)/(1 - exp(2j*pi*x))) + Gam(-mpf(em), lambda x: f(x)*exp(-2j*pi*x)/(1 - exp(-2j*pi*x)))
    worst = max(worst, abs(val - ssum))
report('4  summation formula, three choices of eta_0, eta_+, eta_-', worst < mpf(10)**(-15), ns(worst, 2))

# ------------------------------------------------------------------ 5, 6
print('--- 5  Theorem 2.1')
for (m, h, a) in [(1, 0, mpf('0.04')), (3, 1, mpf('0.02')), (5, 2, mpf('0.21')), (7, 3, mpf('0.15')), (9, 4, mpf('-0.005'))]:
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a); vals = []
    for T in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
        t = T/(m*m); vals.append(abs(F(z, zeta*exp(-t))/lead(m, h, a, t) - 1)/t)
    report('5  (a) (m, h, a) = (%d, %d, %s): |F/leading - 1|/t' % (m, h, ns(a)), settles(vals), ', '.join(ns(v) for v in vals))
for (m, h, a) in [(3, 1, mpf('0.05')), (5, 2, mpf('0.06')), (7, 3, mpf('0.07'))]:
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a)
    vals = [abs(F(z, zeta*exp(-T/(m*m)))) for T in (mpf('0.02'), mpf('0.01'), mpf('0.005'))]
    report('5  (b) (m, h, a) = (%d, %d, %s), |alpha| > a_0: |F| stays bounded' % (m, h, ns(a)), max(vals) < 50 and settles(vals, 0.05), ', '.join(ns(v) for v in vals))
print('--- 6  Theorem 2.2')
for (m, h, a) in [(2, 1, mpf('0.37')), (4, 1, mpf('0.13')), (6, 5, mpf('0.4')), (8, 3, mpf('0.71'))]:
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a)
    S = sum(z**n*zeta**(n*(n+1)//2)*mp.fprod(1 + zeta**k for k in range(1, n+1)) for n in range(m//2))
    vals = [abs(F(z, zeta*exp(-t)) - S)/t for t in (mpf('0.002'), mpf('0.001'), mpf('0.0005'))]
    report('6  (m, h, a) = (%d, %d, %s): |F - finite sum|/t' % (m, h, ns(a)), settles(vals), ', '.join(ns(v) for v in vals))

# ------------------------------------------------------------------ 7, 8
print('--- 7  Lemma 8.1')
def f1(z, q):
    s = mpc(0); n = 0; po = mpc(1)
    while True:
        term = z**(-n)*q**(n*n + n)/po; s += term; n += 1; po *= (1 + q**n)
        if abs(term) < mpf(10)**(-35) and n > 30: return s
for (m, h, a, ts) in [(3, 1, mpf('0.3'), ('0.002', '0.001', '0.0005')), (5, 3, mpf('0.11'), ('0.002', '0.001', '0.0005')), (7, 2, mpf('0'), ('0.00012', '0.00006', '0.00003'))]:
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a)
    blocks = sum((2*z**m)**(-k) for k in range(0, 200))
    direct = blocks*sum(z**(-n)*zeta**(n*n + n)/mp.fprod(1 + zeta**k for k in range(1, n+1)) for n in range(m))
    exact = 2*z*Fm(m, zeta, z)/(2*z**m - 1)
    vals = [abs(f1(z, zeta*exp(-mpf(t))) - exact)/mpf(t) for t in ts]
    report('7  (m, h, a) = (%d, %d, %s): (a) to %s; (b) |f_1(z; zeta e^-t) - f_1(z; zeta)|/t' % (m, h, ns(a), ns(abs(direct - exact), 2)),
           abs(direct - exact) < mpf(10)**(-24) and settles(vals), ', '.join(ns(v) for v in vals))
m = 5; zeta = exp(2j*pi/5)
report('7  the constant of Bajpai et al. at z = 1, m = 5: -1/2 - sum_{n=1}^{m} = -F_[m](1; zeta)',
       abs(-mpf(1)/2 - sum(zeta**(n*(n+1))/mp.fprod(1 + zeta**k for k in range(1, n+1)) for n in range(1, m+1)) + Fm(m, zeta, 1)) < mpf(10)**(-25))
print('--- 8  Theorem 8.2')
for (m, h, a) in [(3, 1, mpf('0.05')), (5, 2, mpf('0.23')), (3, 2, mpf('0.1')), (7, 3, mpf('0.2'))]:
    zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a); vals = []
    for T in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
        t = T/(m*m); vals.append(abs(F(z, zeta*exp(-t)) - lead(m, h, a, t) - Fm(m, zeta, z)/(1 - 2*z**m))/t)
    report('8  (a) (m, h, a) = (%d, %d, %s): |F - saddle - F_[m]/(1 - 2z^m)|/t' % (m, h, ns(a)), settles(vals, 0.05), ', '.join(ns(v) for v in vals))
m, h, a = 3, 1, mpf(1)/6; zeta = exp(2j*pi*mpf(h)/m); z = exp(2j*pi*a)
vals = [abs(F(z, zeta*exp(-t)) - Fm(m, zeta, z)/3)/t for t in (mpf('0.002'), mpf('0.001'), mpf('0.0005'))]
report('8  z^m = -1 (m = 3): |F - F_[m]/3|/t', settles(vals, 0.05), ', '.join(ns(v) for v in vals))
m, h, a = 5, 1, mpf('0.012'); zeta, z, al, w, Xs, y, beta, Vs = data(m, h, a); vals = []
for T in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
    t = T/(m*m); L = lead(m, h, a, t); vals.append(abs(F(z, zeta*exp(-t)) - L - Fm(m, zeta, z)/(1 - 2*z**m))/(t*abs(L)))
report('8  (a) with 0 < |alpha| < a_0 (m = 5, alpha = 0.06): the remainder relative to the saddle term, divided by t', settles(vals), ', '.join(ns(v) for v in vals))

# ------------------------------------------------------------------ 9
print('--- 9  Section 9, general z')
def ST(k, q, xi):
    S = [mpc(0), mpc(1)]; T = [mpc(1), mpc(0)]
    for kk in range(1, k+1):
        S.append(S[-1] + xi*q**(kk-1)*S[-2]); T.append(T[-1] + xi*q**(kk-1)*T[-2])
    return S, T                                    # S[k + 1] = S_k
def cyc(m, zeta, z, y):
    c = [mpc(1)]
    for r in range(m): c.append(c[-1]*z*y*zeta**(r+1)*(1 + zeta**(r+1)*y))
    return c, [sum(c[r]*zeta**(j*r) for r in range(m)) for j in range(m)]
worst = [0]*6
for (m, h, a) in [(5, 1, mpf('0.03')), (7, 2, mpf('0.41')), (9, 4, mpf('0.27')), (15, 4, mpf('0.012')), (11, 5, mpf('-0.19'))]:
    zeta, z, al, w, Xs, y, beta, Vs = data(m, h, a)
    c, W = cyc(m, zeta, z, y)
    Om = lambda j: (z*y)**j*zeta**(j*(j+1)//2)*W[j % m]
    S, T = ST(m, zeta, 1/z); Sm, Tm, Sm1, Tm1 = S[m+1], T[m+1], S[m], T[m]
    worst[0] = max(worst[0], abs(c[m] - 1), max(abs(Om(j) - Om(j+1) - zeta**(-(j+1))*Om(j+2)/z) for j in range(-3, m+3)), abs(Om(m+2) - Om(2)/(1 + w)))
    worst[1] = max(worst[1], abs(Sm + Tm1 - 1), abs(Sm*Tm1 - Sm1*Tm + z**(-m)))
    worst[2] = max(worst[2], abs(Sm*Om(0) + Tm*Om(1) - (1 + w)*Om(0)), abs(Sm1*Om(0) + Tm1*Om(1) - (1 + w)*Om(1)))
    ct, Wt = cyc(m, 1/zeta, z, y)
    worst[3] = max(worst[3], abs(W[0]*Wt[0] - m*(w + Sm)/((1 + w)*z*y*(1 + y))))
    worst[4] = max(worst[4], abs(W[0] - amp(m, zeta, z, y)))
    wp = -1 - w; yp = exp(log(wp)/m); cp, Wp = cyc(m, 1/zeta, z, yp)
    # (e): Omega' is proportional to the Omega of (zeta^-1, w', y'): compare the ratios of the first two entries
    Omp = lambda j: (-z)**j*zeta**(-j*(j-1)//2)*Om(1 - j)
    Omq = lambda j: (z*yp)**j*(1/zeta)**(j*(j+1)//2)*Wp[j % m]
    worst[5] = max(worst[5], abs(Omp(0)*Omq(1) - Omp(1)*Omq(0))/(abs(Omp(0)*Omq(1)) + abs(Omp(1)*Omq(0))))
report('9  Lemma 9.1 (a), (c): period, recurrence, factor 1/(1 + w)', worst[0] < mpf(10)**(-22), ns(worst[0], 2))
report('9  Lemma 9.2 (c): S_m + T_{m-1} = 1, determinant -xi^m', worst[1] < mpf(10)**(-22), ns(worst[1], 2))
report('9  Theorem 9.4 (b): the eigenvector equations', worst[2] < mpf(10)**(-22), ns(worst[2], 2))
report('9  Theorem 9.4 (d): the product formula', worst[3] < mpf(10)**(-22), ns(worst[3], 2))
report('9  W_0 = A', worst[4] < mpf(10)**(-25), ns(worst[4], 2))
report('9  Theorem 9.4 (e): Omega\' proportional to the Omega of (1/zeta, w\', y\')', worst[5] < mpf(10)**(-22), ns(worst[5], 2))
okb = True
for k in range(0, 9):
    qq = mpc('0.31', '0.2'); xi = mpc('-0.7', '0.45'); S, T = ST(k, qq, xi)
    okb = okb and abs(S[k+1]*T[k] - S[k]*T[k+1] - (-xi)**k*qq**(k*(k-1)//2)) < mpf(10)**(-25)
    bin_ = lambda n, i: mp.fprod((1 - qq**(n - i + l))/(1 - qq**l) for l in range(1, i+1)) if 0 <= i <= n else 0
    okb = okb and abs(S[k+1] - sum(xi**i*qq**(i*i)*bin_(k - i, i) for i in range(0, k+1))) < mpf(10)**(-25)
report('9  Lemma 9.2 (a), (b) at a generic (q, xi), k <= 8', okb)

# ------------------------------------------------------------------ 10
print('--- 10  the point z = 1')
bad = 0; count = 0
for m in range(3, 26, 2):
    for h in range(1, m):
        if gcd(h, m) > 1: continue
        count += 1
        zeta = exp(2j*pi*mpf(h)/m); w = 1/phi; y = phi**(-mpf(1)/m)
        S, T = ST(m, zeta, 1); Sm, Tm = S[m+1], T[m+1]
        if m % 5 in (1, 4): eS, eg = 1, 1
        elif m % 5 in (2, 3): eS, eg = 0, 1/phi
        elif h % 5 in (1, 4): eS, eg = phi, sqrt(sqrt(5)/phi)
        else: eS, eg = -1/phi, 0
        A = amp(m, zeta, 1, y); g = gfac(m, zeta, y, log(phi)); A1 = amp(m, zeta, zeta, y)
        ok = abs(Sm - eS) < mpf(10)**(-20) and abs(abs(Tm) - (0 if m % 5 == 0 else 1)) < mpf(10)**(-20)
        ok = ok and abs(abs(g*A) - sqrt(mpf(m)/2)*eg) < mpf(10)**(-20) and abs(abs(g)**2 - y*(1 + y)/2) < mpf(10)**(-25)
        ok = ok and ((abs(A1) < mpf(10)**(-20)) == (m % 5 == 0 and h % 5 in (1, 4)))
        bad += (not ok)
report('10  Lemma 9.3 and Corollary 9.5 (a), (b): all %d fractions h/m with odd m <= 25' % count, bad == 0)
for (m, h, kap) in [(3, 1, sqrt(phi/sqrt(5))/phi), (9, 2, sqrt(phi/sqrt(5))), (5, 1, mpf(1))]:
    zeta = exp(2j*pi*mpf(h)/m); vals = []
    for T in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
        t = T/(m*m); vals.append((abs(F(1, zeta*exp(-t)))/(sqrt(pi/(m*t))*exp(pi**2/(60*m*m*t))) - kap)/t)
    report('10  Corollary 9.5 (c) at h/m = %d/%d: (|psi_1| / growth - kappa)/t' % (h, m), settles([abs(v) for v in vals]), ', '.join(ns(v) for v in vals))

print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
