"""Jang-Loebrich section 4.4 against Theorem 260 of addendum v242 (Claude Opus, 20 Dec 2026).

JL (arXiv:1504.05365v3, section 4.4) treat ||alpha|| = 1/6 with hB' = 1 mod k' through the
Gordon-McIntosh identity g3(x, x^6) = -1/(2x) + (x/2) g3(x^3, x^6) + (x^2;x^2)^4/(2x (x;x)^2 (x^6;x^6))
and claim that the last (eta-quotient) term vanishes as x -> zeta_{6k'}, so that g3 itself has the
radial limit -1/(2 zeta_{6k'}) + (2 zeta_{6k'}/3) sum_j zeta_{k'}^{j(j-1)} / (zeta_{2k'}; zeta_{k'})_j^2.
This is the cusp A = 1, B = 6, a/b = 0, h/k = 1/(6k') of v242 (eps = +1, A/B = 1/6).
Checked here, for k' = 1, 2, 4, 5, 7, along x = zeta_{6k'} e^{-s}:
  (i) the identity itself (to 1e-180 and better);
  (ii) the eta-quotient term does NOT vanish: it grows like s^{-1/2} (factor sqrt 2 per halving of s;
      its order at every cusp of denominator 6k' is 4*4/2 - 2 - 36/6 = 0, weight 1/2), so g3 diverges;
  (iii) JL's constant equals the v242 value [u^0](e^{u} G_{k'}(X0 e^u; Q0)) to 1e-30, and
      g3 - M^eps/2 - (that value) -> 0 like O(s).
So JL's printed value is the limit of g3 minus half the modular form M^eps, as v242 says; the
limits agree (uniqueness), and the statement 'lim g3 = ...' of JL section 4.4 needs that subtraction.
Run: python3 check_v242_jl44.py   (about 10 min)
"""
from mpmath import mp, mpf, mpc, exp, pi, log, nstr, fabs
mp.dps = 60
fails = 0
def ok(c, msg):
    global fails
    print(("PASS " if c else "FAIL ") + msg)
    if not c: fails += 1
def e(s): return exp(2j*pi*s)
def poch(a, q, n):
    p = mpc(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def T2(m, x1, x2, q0): return sum(q0**r*poch(x1, q0, r)*poch(q0*x2, q0, r) for r in range(m))
def Dm(m, x1, x2): return (1-x1**m)*(1-x2**m)
def Gm(m, x, q0): return -T2(m, x, 1/x, q0)/(1-Dm(m, x, 1/x))
def laurent(f, rho, n=128):
    c1 = mpc(0); c0 = mpc(0)
    for k in range(n):
        u = rho*e(mpf(k)/n); fu = f(u); c1 += fu*u/n; c0 += fu/n
    return c1, c0
def jth(x, q):
    s = mpc(0); n = 0
    while True:
        for nn in ((n, -n) if n else (0,)): s += (-1)**nn*q**(nn*(nn-1)//2)*x**nn
        if n > 5 and abs(q)**(n*(n-1)//2 - 3*n) < mpf(10)**(-mp.dps-5): return s
        n += 1
def qinf(q, N=None):
    s = mpc(1); n = 1
    while True:
        s += (-1)**n*(q**(n*(3*n-1)//2)+q**(n*(3*n+1)//2))
        if abs(q)**(n*(3*n-1)//2) < mpf(10)**(-mp.dps-5): return s
        n += 1
def g3(X, Q):
    s = mpc(0); P = mpc(1); n = 1
    while True:
        P *= (1-X*Q**(n-1))*(1-Q**n/X); term = Q**(n*(n-1))/P; s += term
        if n > 20 and abs(term) < mpf(10)**(-mp.dps-5): return s
        n += 1
def M(X, Q, Qh): return qinf(Q)**2*jth(Qh, Q)**2/(X*jth(X*Qh, Q)**2*jth(X, Q))
for kp in (1, 2, 4, 5, 7):
    x0 = e(mpf(1)/(6*kp)); q0 = e(mpf(1)/kp)
    JL = -1/(2*x0) + 2*x0/3*sum(q0**(j*(j-1))/poch(e(mpf(1)/(2*kp)), q0, j)**2 for j in range(1, kp+1))
    R, C0 = laurent(lambda u: Gm(kp, x0*exp(u), q0), mpf(1)/(20*kp))
    _, V242 = laurent(lambda u: exp(3*(mpf(1)/2-mpf(1)/6)*u)*Gm(kp, x0*exp(u), q0), mpf(1)/(20*kp))
    ok(abs(JL - V242) < mpf(10)**-30, "k' = %d: JL value = v242 value (%s)" % (kp, nstr(abs(JL - V242), 3)))
    mods = []; diffs = []
    print("k' =", kp, " JL value", nstr(JL, 12), "  v242 value", nstr(V242, 12), " R =", nstr(R, 6))
    for s in (mpf('0.02')/kp**2, mpf('0.01')/kp**2, mpf('0.005')/kp**2, ):
        mp.dps = 40 + int(3/(s*kp**2))
        x = x0*exp(-s); Q = x**6; Qh = exp(1j*pi*6*(mpf(1)/(6*kp) + 1j*s/(2*pi)))
        G = g3(x, Q); MM = M(x, Q, Qh)
        mod = qinf(x**2)**4/(2*x*qinf(x)**2*qinf(x**6))
        idn = -1/(2*x) + x/2*g3(x**3, Q) + mod
        print("   s=%s |g3|=%s  g3-JL=%s  g3-M/2-v242=%s  modterm=%s  identity err=%s" % (
            nstr(s, 3), nstr(abs(G), 6), nstr(abs(G-JL), 4), nstr(abs(G-MM/2-V242), 4), nstr(abs(mod), 4), nstr(abs(G-idn), 3)))
        ok(abs(G - idn) < mpf(10)**-100, "  Gordon-McIntosh identity at s = %s" % nstr(s, 3))
        mods.append(abs(mod)); diffs.append(abs(G - MM/2 - V242))
        mp.dps = 60
    r1 = mods[-1] / mods[-2]; r2 = diffs[-2] / diffs[-1]
    ok(fabs(r1 - mp.sqrt(2)) < 0.01, "  eta-quotient term grows like s^(-1/2): ratio %s (sqrt 2 = 1.4142)" % nstr(r1, 5))
    ok(fabs(r2 - 2) < 0.05 and diffs[-1] < 0.01, "  g3 - M/2 - v242 value = O(s): ratio %s" % nstr(r2, 4))
print("%s" % ("all checks passed" if fails == 0 else "%d checks FAILED" % fails))
