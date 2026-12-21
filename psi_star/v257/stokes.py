"""Addendum v257: the Stokes line of the dual series (proof of Observation M102 of v254). Claude Fable 5.2, 21 Dec 2026.

The proofs do not use this script. It tests the statements against direct summation.

 H(theta, c; tau) = sum_{k>=0} e^{i theta k - tau (k^2 + c k)} prod_{j<k} (1 + e^{-(2j+1) tau}),
 S_theta(u) = -u^2 + i theta u + (Li_2(-e^{-2u}) + pi^2/12)/2,   Y_+ = e^{i theta/2}(e^{i theta/2} + sqrt(4 + e^{i theta}))/2,
 u_+ = Log(Y_+)/2,  sigma(theta) = Re S_theta(u_+),  saddle term = sqrt(pi (Y_+ + 1)/(tau (Y_+ + 2))) e^{-c u_+} e^{S_theta(u_+)/tau}.

 0  the dual series of v18 are H: W(T; p) = H(theta, 2-2a; tau), W(p^2 T; p) = H(theta, 4-2a; tau), tau = pi i (1/x - X).
 1  Lemma P347 (c), (d): S'(u_+) = 0, theta/4 <= Im u_+ <= theta/2, |Y_+| >= 1, sigma' = -Im u_+, theta_c.
 2  Lemma P347 (a), (b): Re S(iv) = 3v^2/2 - theta v; concavity of r -> Re S(r + iv) for |v| <= 1.25; monotone at |v| = pi/3.
 3  Lemma P348: |log f(kappa) - S(u)/tau + c u| <= 3 |tau| on the paths (real and complex tau).
 4  Lemma P349: the three contour integrals reproduce the sum; A_0 + A_+ + A_- = 1/(1 - e^L).
 5  Theorem 286, real tau: H - 1/(1 - 2e^{i theta}) - saddle term.
 6  Theorem 286 on the radial path to an odd root (complex tau, Im tau = -|tau|^2/(pi X)).
 7  Theorem 287 (1): F(z; zeta e^{-s}) -> S_X(z)/(1 - 2 z^X) for |theta| > theta_c, by direct summation.
 8  Theorem 287 (2): log|F| - 2 sigma/(X^2 s) - log(1/s)/2 converges for |theta| < theta_c.
"""
import time
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, polylog, findroot, quad, inf, arg
T0 = time.time(); res = []
def report(k, text, ok):
    res.append(ok); print("Check %d: %s: %s" % (k, text, "PASS" if ok else "FAIL"), flush=True)
mp.dps = 30
def Yp(th):
    h = exp(1j * th / 2); return h * (h + sqrt(4 + h * h)) / 2
def S(th, u): return -u * u + 1j * th * u + (polylog(2, -exp(-2 * u)) + pi ** 2 / 12) / 2
def Sp(th, u): return -2 * u + 1j * th + log(1 + exp(-2 * u))
def sig(th): return S(th, log(Yp(th)) / 2).real
def H(th, c, tau):
    s = mpc(0); prod = mpc(1); k = 0
    while True:
        if k: prod *= 1 + exp(-(2 * k - 1) * tau)
        t = exp(1j * th * k - tau * (k * k + c * k)) * prod; s += t
        if k > 6 / abs(tau) and abs(t) < mpf(10) ** -(mp.dps - 5): break
        k += 1
    return s
def saddle(th, c, tau):
    Y = Yp(th); u = log(Y) / 2
    return sqrt(pi * (Y + 1) / (tau * (Y + 2))) * exp(-c * u) * exp(S(th, u) / tau)
def f(kap, th, c, tau):
    # e^{i theta kappa - tau(kappa^2 + c kappa)} (-e^{-tau}; Q)_inf / (-e^{-(2 kappa + 1) tau}; Q)_inf, Q = e^{-2 tau}; product by hand
    Q = exp(-2 * tau); y = exp(-2 * kap * tau); t = exp(-tau); r = mpc(1); eps = mpf(10) ** -(mp.dps + 3)
    while abs(t) * max(1, abs(y)) > eps:
        r *= (1 + t) / (1 + y * t); t *= Q
    return exp(1j * th * kap - tau * (kap * kap + c * kap)) * r
thc = findroot(sig, 0.67)

# 0
w = 0
for X, a, eps in ((3, mpf('0.23'), mpf('1e-3')), (5, mpf('0.61'), mpf('4e-4')), (1, mpf('0.4'), mpf('3e-3'))):
    x = 1 / mpf(X) + 1j * eps; p = exp(-1j * pi / x); T = exp(1j * pi * (2 * a - 1) / x); tau = 1j * pi * (1 / x - X)
    th = arg(exp(2j * pi * a * X))
    def Wd(TT):
        s = mpc(0); pr = mpc(1); k = 0
        while True:
            if k: pr *= 1 - p ** (2 * k - 1)
            t = (-TT) ** k * p ** (k * k + k) * pr; s += t
            if k > 6 / abs(tau) and abs(t) < mpf(10) ** -25: break
            k += 1
        return s
    w = max(w, abs(Wd(T) / H(th, 2 - 2 * a, tau) - 1), abs(Wd(p * p * T) / H(th, 4 - 2 * a, tau) - 1), abs(abs(tau.imag) / abs(tau) ** 2 - 1 / (pi * X)))
report(0, "dual series = H with tau = pi i (1/x - X), and |Im tau| = |tau|^2/(pi X); largest deviation %s" % mp.nstr(w, 3), w < mpf(10) ** -18)

# 1
w = 0; vr = 0; vm = 0; ok = True; prev = None
for k in range(0, 2001):
    th = pi * k / 2000; Y = Yp(th); u = log(Y) / 2
    w = max(w, abs(Sp(th, u)), abs(Y * Y - exp(1j * th) * (Y + 1)))
    ok = ok and th / 4 - mpf(10) ** -20 <= u.imag <= th / 2 + mpf(10) ** -20 and abs(Y) >= 1 - mpf(10) ** -20
    if k: vr = max(vr, u.imag / th)
    vm = max(vm, u.imag)
d = max(abs((sig(th + mpf('1e-8')) - sig(th - mpf('1e-8'))) / mpf('2e-8') + (log(Yp(th)) / 2).imag) for th in (mpf('0.2'), mpf('0.7'), mpf('1.9'), mpf('3')))
ok = ok and w < mpf(10) ** -25 and d < mpf(10) ** -10 and abs(sig(0) - pi ** 2 / 120) < mpf(10) ** -25 and abs(sig(pi) + pi ** 2 / 6) < mpf(10) ** -25
report(1, "saddle on 2001 values of theta in [0, pi]: |S'(u_+)| <= %s; theta/4 <= Im u_+ <= theta/2 (observed: <= %s theta, <= %s = pi/3); |Y_+| >= 1; sigma' = -Im u_+; sigma(0) = pi^2/120, sigma(pi) = -pi^2/6; theta_c = %s" % (mp.nstr(w, 2), mp.nstr(vr, 6), mp.nstr(vm, 8), mp.nstr(thc, 13)), ok)

# 2
mp.dps = 20; w = 0; worst = -inf; mono = -inf
for th in (mpf('0.3'), mpf('1.7'), pi):
    for k in range(1, 151):
        v = pi / 2 * k / 151
        w = max(w, abs(S(th, 1j * v).real - (1.5 * v * v - th * v)), abs(S(th, -1j * v).real - (1.5 * v * v + th * v)))
for iv in range(-25, 26):
    v = mpf(iv) / 20; c2 = mp.cos(2 * v)
    for ir in range(0, 121):
        x = exp(-mpf(ir) / 10)
        worst = max(worst, -2 * (1 + 3 * c2 * x + 2 * x * x) / (1 + 2 * c2 * x + x * x))
for ir in range(0, 601):
    r = mpf(ir) / 100; mono = max(mono, -2 * r + log(1 - exp(-2 * r) + exp(-4 * r)) / 2)
report(2, "Re S(+-iv) = 3v^2/2 -+ theta v to %s; largest rho'' for |v| <= 1.25, 0 <= r <= 12: %s (bound used in the proof: -0.13); largest rho' at |v| = pi/3: %s (<= 0)" % (mp.nstr(w, 2), mp.nstr(worst, 4), mp.nstr(mono, 3)), w < mpf(10) ** -15 and worst <= mpf('-0.13') and mono <= 0)

# 3
mp.dps = 25; w = 0
for tau in (mpf('0.05'), mpf('0.02'), mpc('0.02', '-0.00012'), mpc('0.008', '-0.00002')):
    for th, c in ((mpf('0.3'), mpf('1.3')), (mpf('2.2'), mpf('3.1'))):
        vs = (log(Yp(th)) / 2).imag
        pts = [-mpf(1) / 2 + 1j * y for y in [vs / abs(tau) * j / 4 for j in range(5)]] + [-mpf(1) / 2 + 1j * vs / abs(tau) + r / abs(tau) for r in (mpf('0.1'), mpf('0.5'), 1, 2)]
        pts += [-mpf(1) / 2 + 1j * sgn * pi / 3 / abs(tau) * j / 4 for j in range(1, 5) for sgn in (1, -1)] + [-mpf(1) / 2 + 1j * sgn * pi / 3 / abs(tau) + r / abs(tau) for r in (mpf('0.3'), 1) for sgn in (1, -1)]
        for kap in pts:
            u = tau * kap
            E = log(f(kap, th, c, tau) * exp(-S(th, u) / tau + c * u))
            w = max(w, abs(E) / abs(tau))
report(3, "Lemma P348 on 68 points of the paths, 4 values of tau: largest |E|/|tau| = %s (bound 3)" % mp.nstr(w, 4), w <= 3)

# 4
mp.dps = 20; w = 0
for th, c, tau in ((mpf('1.5'), mpf('1.3'), mpf('0.06')), (mpf('0.4'), mpf('0.7'), mpc('0.07', '-0.0005'))):
    vs = (log(Yp(th)) / 2).imag; at = abs(tau); X1 = 8 / sqrt(at)
    def path(h, ker):
        g = lambda k: f(k, th, c, tau) * ker(k)
        v = quad(lambda y: g(-mpf(1) / 2 + 1j * y) * 1j, mp.linspace(0, h, 5)) if h else 0
        return v + quad(lambda x: g(-mpf(1) / 2 + 1j * h + x), mp.linspace(0, X1, 9))
    tot = path(vs / at, lambda k: 1) + path(pi / 3 / at, lambda k: 1 / (exp(-2j * pi * k) - 1)) + path(-pi / 3 / at, lambda k: 1 / (exp(2j * pi * k) - 1))
    w = max(w, abs(tot - H(th, c, tau)) / abs(H(th, c, tau)))
mp.dps = 25
for th in (mpf('0.5'), mpf('2'), pi):
    L = log(2) + 1j * th
    A0 = -exp(-L / 2) / L
    Ap = quad(lambda y: exp(L * (-mpf(1) / 2 + 1j * y)) * (-1 / (1 + exp(2 * pi * y))) * 1j, [0, 1, 4, 12, 40])
    Am = quad(lambda y: exp(L * (-mpf(1) / 2 - 1j * y)) * (-1 / (1 + exp(2 * pi * y))) * (-1j), [0, 1, 4, 12, 40])
    w = max(w, abs(A0 + Ap + Am - 1 / (1 - exp(L))))
report(4, "sum formula on the paths of the proof (two parameter sets, one with complex tau) and A_0 + A_+ + A_- = 1/(1 - 2e^{i theta}); largest deviation %s" % mp.nstr(w, 3), w < mpf(10) ** -10)

# 5, 6
def table(taus, c):
    rows = []; ok = True
    for th in (mpf(0), mpf('0.3'), mpf('0.6'), thc, mpf('0.75'), mpf(1), mpf('1.5'), mpf('2.5'), pi):
        e = 1 / (1 - 2 * exp(1j * th)); r = []
        for tau in taus:
            h = H(th, c, tau); sd = saddle(th, c, tau)
            r.append((abs(h - e - sd), abs(sd)))
        rel = [a / max(1, b) for a, b in r]
        ok = ok and rel[-1] < rel[0] and rel[-1] < mpf('0.02')
        rows.append("%s: %s" % (mp.nstr(th, 4), ", ".join("%s|%s" % (mp.nstr(a, 2), mp.nstr(b, 2)) for a, b in r)))
    return ok, "; ".join(rows)
mp.dps = 30
ok, txt = table([mpf('0.04'), mpf('0.02'), mpf('0.01'), mpf('0.005')], mpf('1.3'))
report(5, "|H - 1/(1 - 2e^{i theta}) - saddle term| | |saddle term| at tau = 0.04, 0.02, 0.01, 0.005, c = 1.3 (theta: values): %s" % txt, ok)
X = 3; taus = [X * X * s / (2 * (1 + 1j * X * s / (2 * pi))) for s in (mpf('8e-3'), mpf('4e-3'), mpf('2e-3'), mpf('1e-3'))]
ok, txt = table(taus, mpf('1.54'))
report(6, "the same on the radial path to e^{2 pi i/3} (tau = X^2 s/(2(1 + iXs/2pi)), s = 8e-3 ... 1e-3), c = 1.54: %s" % txt, ok)

# 7, 8
def F(a, X, s):
    z = exp(2j * pi * a); q = exp(2j * pi / mpf(X) - s); tot = mpc(0); poch = mpc(1); qn = mpc(1); n = 0
    while True:
        if n: qn *= q; poch *= 1 + qn
        t = z ** n * q ** (n * (n + 1) // 2) * poch; tot += t
        if n > 12 / (X * s) and abs(t) < mpf(10) ** -30: break
        n += 1
    return tot
def SX(a, X):
    z = exp(2j * pi * a); zt = exp(2j * pi / mpf(X)); tot = mpc(0); poch = mpc(1)
    for n in range(X):
        if n: poch *= 1 + zt ** n
        tot += z ** n * zt ** (n * (n + 1) // 2) * poch
    return tot
mp.dps = 70; ok = True; out = []
for X in (3, 5):
    for th in (mpf(1), mpf('2.2'), pi):
        a = (th + 2 * pi) / (2 * pi * X); lim = SX(a, X) / (1 - 2 * exp(1j * th)); d = []
        for tau in (mpf('0.02'), mpf('0.01'), mpf('0.005')):
            d.append(abs(F(a, X, 2 * tau / X ** 2) - lim))
        ok = ok and d[2] < d[1] < d[0] and d[2] < mpf('0.05'); out.append("X = %d, theta = %s: %s" % (X, mp.nstr(th, 3), ", ".join(mp.nstr(v, 2) for v in d)))
report(7, "|F(z; zeta e^{-s}) - S_X/(1 - 2z^X)| at X^2 s/2 = 0.02, 0.01, 0.005: %s" % "; ".join(out), ok)
ok = True; out = []
for X, th in ((3, mpf('0.3')), (5, mpf('0.5')), (3, mpf(0))):
    a = (th + 2 * pi) / (2 * pi * X); sg = sig(th); D = []
    for tau in (mpf('0.02'), mpf('0.01'), mpf('0.005'), mpf('0.0025')):
        s = 2 * tau / X ** 2; D.append(log(abs(F(a, X, s))) - 2 * sg / (X * X * s) - log(1 / s) / 2)
    dd = [abs(D[i + 1] - D[i]) for i in range(3)]
    ok = ok and dd[2] < dd[1] < dd[0] and dd[2] < mpf('0.01'); out.append("X = %d, theta = %s, sigma = %s: steps %s" % (X, mp.nstr(th, 2), mp.nstr(sg, 5), ", ".join(mp.nstr(v, 2) for v in dd)))
report(8, "log|F| - 2 sigma/(X^2 s) - log(1/s)/2 at X^2 s/2 = 0.02, 0.01, 0.005, 0.0025, successive differences: %s" % "; ".join(out), ok)
print("%d checks, %s; %.0f s" % (len(res), "ALL PASS" if all(res) else "SOME FAIL", time.time() - T0))
