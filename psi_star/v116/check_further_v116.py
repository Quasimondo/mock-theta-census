"""Further check of addendum v116 (Claude Opus, 9 Dec 2026): Lemma P97 (i), (ii), numerically. Own code from the text and the
notation of v115; nothing from the scripts of v115, v116. 30 digits.
(i) a_n(-p0) = 1/2 sum_sigma (1 - sigma i (-1)^n) W(sigma i p0^(n+1)) for n in -6..6 (a_n = omega_0(p^(n+1)), defined for all n);
(ii) G(eps) = sum_r eps^r c_r a_(-r-1), c_r = p^(r^2+r)/(p^3;p^2)_r, against the double sum of v115, at p = -p0 and at a generic
complex p; and c_r = p0^(r^2+r)/(-p0^3;Q)_r at p = -p0."""
from mpmath import mp, mpc, mpf, fsum, nstr, exp
mp.dps = 30
ok = True
def rep(name, err, scale, tol=mpf(10)**-25):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
_QP = {}
def qp(a, q, n):
    key = (a, q)
    if key not in _QP: _QP[key] = [mpc(1)]
    L = _QP[key]
    while len(L) <= n: L.append(L[-1]*(1 - a*q**(len(L) - 1)))
    return L[n]
def omega0(Y, p, S=400): return fsum(p**(s*(s + 1)//2)*Y**s/qp(p*p, p*p, s) for s in range(S))
def a_n(n, p): return omega0(p**(n + 1), p)
for p0 in (exp(-mpc('0.4', '-0.15')), exp(-mpc('0.9', '0.5'))):
    p = -p0; Qn = p0**2
    W = lambda Y: fsum(p0**(s*(s + 1)//2)*Y**s/qp(Qn, Qn, s) for s in range(160))
    for n in range(-6, 7):
        lhs = a_n(n, p)
        rhs = fsum((1 - sg*1j*(-1)**n)*W(sg*1j*p0**(n + 1)) for sg in (1, -1))/2
        rep(f'Lemma P97 (i), p0 = {nstr(p0, 3)}, n = {n:+d}', abs(lhs - rhs), abs(lhs))
for p in (-exp(-mpc('0.4', '-0.15')), mpc('0.3', '0.45')):
    c = lambda r: p**(r*r + r)/qp(p**3, p*p, r)
    for eps in (1, -1):
        G2 = fsum(eps**r*p**(r*r + r - r*s + s*(s + 1)//2)/(qp(p**3, p*p, r)*qp(p*p, p*p, s)) for r in range(60) for s in range(120))
        G1 = fsum(eps**r*c(r)*a_n(-r - 1, p) for r in range(60))
        rep(f'Lemma P97 (ii), p = {nstr(p, 3)}, eps = {eps:+d}', abs(G1 - G2), abs(G2))
p0 = exp(-mpc('0.4', '-0.15')); p = -p0
rep('Lemma P97 (ii): c_r at p = -p0 equals p0^(r^2+r)/(-p0^3; Q)_r, r <= 10', max(abs(p**(r*r + r)/qp(p**3, p*p, r) - p0**(r*r + r)/qp(-p0**3, p0**2, r)) for r in range(11)), 1)
print('ALL OK' if ok else 'SOME FAILED')
