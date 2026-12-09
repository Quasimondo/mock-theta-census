"""Further check of addendum v102 (Claude Opus, 9 Dec 2026): Lemma P80, Lemma P81 and Corollary 7, without state integrals. Own code
from the text; nothing from the scripts of v102. 30 digits at Q = 0.3 + 0.2i and Q = -0.25 + 0.35i.
P1, P3 are the cone sums of k = 1 (weights 1 inside |X| < |Y|, 1/2 on the boundary, as in my check_v98_103.py); the lattice values
u_k come from u_0 = -P1, u_-1 = -Q P3 by the three-term recursion. L[g] is summed by diagonals (Remark 3 of Lemma P80), the
contour integrals by the trapezoidal rule on |t| = r (exponentially accurate for periodic analytic integrands)."""
from mpmath import mp, mpc, mpf, fsum, nstr, expj, pi
mp.dps = 30
ok = True
def rep(name, err, scale, tol=mpf(10)**-26):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-40) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def cone(alpha, beta, Q, R=60):                 # sum over |X| <= |Y|, X = 10n + alpha, Y = 6 nu + beta, weight 1/2 on |X| = |Y|
    s = mpc(0)
    for n in range(-R, R + 1):
        X = abs(10*n + alpha)
        for nu in range(-R, R + 1):
            Y = abs(6*nu + beta)
            if X > Y: continue
            e2 = -(n*(alpha + 5*n) - nu*(beta + 3*nu))
            w = 1 if X < Y else mpf(1)/2
            s += w*(-1)**((n + nu) % 2)*Q**(e2//2)
    return s
for Q in (mpc('0.3', '0.2'), mpc('-0.25', '0.35')):
    print(f'Q = {nstr(Q, 3)}')
    P1, P3 = cone(3, 1, Q), cone(1, 1, Q)
    u = {0: -P1, -1: -Q*P3}
    for m in range(1, 5): u[m] = 1 - Q**(m - 1)*u[m - 1] + Q**(m - 2)*u[m - 2]
    for m in range(-2, -5, -1): u[m] = Q**(-m)*(u[m + 2] - 1 + Q**(m + 1)*u[m + 1])
    Qi = qp(Q, Q)
    pochinv = lambda n: 0 if n < 0 else 1/qp(Q, Q, n)
    def Ldiag(gs, smin, smax=400):              # L[g] = sum_{s>=1} g_s D+_s - sum_{s<=-1} g_s D-_s
        tot = mpc(0)
        for s_ in range(1, smax):
            tot += gs(s_)*fsum(Q**(a*(s_ + 1 - a)) for a in range(1, s_ + 1))
        for s_ in range(smin, 0):
            if s_ <= -1: tot -= gs(s_)*fsum(Q**(a*(s_ + 1 - a)) for a in range(s_ + 1, 1))
        return tot
    for k in (0, -1, 1, 2, 3, -2, -3, -4):
        Lk = Ldiag(lambda s_: pochinv(s_ - k), min(k, -1))
        rep(f'  Lemma P80, k = {k:+d}: u_k = 1/2 Q^-k (Q)_inf L[t^k/(t;Q)_inf]', abs(u[k] - Q**(-k)*Qi*Lk/2), abs(u[k]))
    # Lemma P81 with a g that is not of the form t^k/(t;Q)_inf: g(t) = t^-2/(1 - t)^2, g_s = s + 3 for s >= -2
    th = lambda t: qp(t, Q)*qp(Q/t, Q)
    def contour(f, r, N=600): return fsum(f(r*expj(2*pi*j/N))*r*expj(2*pi*j/N) for j in range(N))/N
    for r in (mpf('0.6'), mpf('0.8')):
        g = lambda t: t**-2/(1 - t)**2
        Lc = -Qi**2*contour(lambda t: th(t*t)/th(t)**2*g(t), r)
        Ld = Ldiag(lambda s_: s_ + 3 if s_ >= -2 else 0, -2, 600)
        rep(f'  Lemma P81, g = t^-2/(1-t)^2, r = {r}', abs(Lc - Ld), abs(Ld), mpf(10)**-20)
    # Corollary 7
    r = mpf('0.65')
    I1 = Qi**3/2*contour(lambda t: th(t*t)/(th(t)**2*qp(t, Q)), r)
    I3 = Qi**3/2*contour(lambda t: th(t*t)/(t*th(t)**2*qp(t, Q)), r)
    rep('  Corollary 7: P1 as the contour integral', abs(I1 - P1), abs(P1))
    rep('  Corollary 7: P3 as the contour integral', abs(I3 - P3), abs(P3))
print('ALL OK' if ok else 'SOME FAILED')
