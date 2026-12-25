# Independent check of v274 (Claude Opus 5.5, 25 Dec 2026). Own code; nothing imported from verify_higher_depth.py.
#  1. Lemma P370 (i): sup over u >= y of |g^0(w(tau,u))| u^{r_+} e^{c u} stays bounded as X -> 0 in the cone, at the
#     cusps 1/3 and 2/5 (the author used 0 and 1/2), on the rays 1 deg, 10 deg, 60 deg, for theta (r = 1/2, Gamma_0(4))
#     and Delta (r = 12).
#  2. Lemma P371 (i) conventions on Zagier's class-number form (depth 1, shadow theta with constant term 1, l = 3/2):
#     g_can = c (conj(a_0) P_l[1] + I_{theta^0, l}[1]) with c = -i/(32 pi) from d/dtaubar of Zagier's completion, the
#     kernels evaluated from the addendum's definitions (quadrature), must equal Zagier's non-holomorphic part
#     1/(8 pi sqrt y) + (1/(4 sqrt pi)) sum_n n Gamma(-1/2, 4 pi n^2 y) q^{-n^2}; so f_can = sum H(n) q^n.
#  3. Theorem 305 (b): on the radial ray W = rho e^{i(pi - theta)}, Im(-1/W) = sin(theta)/rho <= sin(theta)/|X|, and the
#     radial bound (2) for s = j - 1/q - 744 at alpha = 0: |s#(W)| exp(-D sin(theta)/rho) bounded as rho -> 0, D = 2 pi
#     (for moderate rho the point passes near other cusps; the lemma allows a constant C(eps) there).
from mpmath import mp, mpf, mpc, exp, pi, sqrt, quad, gammainc, conj, inf, log, sin, cos
mp.dps = 25; I = mpc(0, 1)
res = []
def rep(name, ok, val=''):
    res.append(ok); print(('ok  ' if ok else 'FAIL'), name, val)
def theta0(w, N=None):   # theta(w) - 1 = 2 sum q^{n^2}
    s = mpc(0); n = 1
    while True:
        t = exp(2*pi*I*w*n*n)
        if abs(t) < mpf(10)**-30: break
        s += 2*t; n += 1
    return s
def Delta(w):
    q = exp(2*pi*I*w); p = mpc(1); n = 1
    while True:
        t = q**n
        if abs(t) < mpf(10)**-30: break
        p *= (1 - t); n += 1
    return q*p**24
# 1. cone bound
for name, g, r in [('theta', theta0, mpf(1)/2), ('Delta', Delta, mpf(12))]:
    for al in [mpf(1)/3, mpf(2)/5]:
        for deg in [1, 10, 60]:
            th = pi*deg/180; c = mpf(1)/4 if name == 'theta' else mpf(1)
            sups = []
            for R in [mpf('0.2'), mpf('0.05'), mpf('0.0125')]:
                X = R*exp(I*th); y = X.imag; x1 = X.real; best = mpf(0)
                us = [y*mpf(1.6)**k for k in range(60) if y*mpf(1.6)**k < 40]
                for u in us:
                    w = al + x1 + I*(2*u - y)
                    best = max(best, abs(g(w))*u**r*exp(c*u))
                sups.append(best)
            ok = sups[2] <= 3*max(sups[0], sups[1]) + mpf(10)**-20
            rep('P370 (i) %s, alpha = %s, ray %d deg: sup |g0| u^r+ e^{cu} at |X| = 0.2, 0.05, 0.0125' % (name, al, deg), ok, ' '.join(mp.nstr(v, 4) for v in sups))
# 2. Zagier
c = -I/(32*pi); l = mpf(3)/2
for tau in [mpc(0.17, 0.31), mpc(-0.4, 0.12)]:
    y = tau.imag
    P = 4*I*y**(-mpf(1)/2)                          # P_l[1](tau; y) = -2i P_{-3/2,0}(y) = -2i y^{-1/2}/(-1/2)
    Iker = 2*I*quad(lambda u: u**(-l)*conj(theta0(conj(tau - 2*I*u))), [y, y+1, y+5, inf])   # (theta^0)^vee(tau - 2iu)
    gcan = c*(1*P + Iker)
    q = exp(2*pi*I*tau)
    zag = 1/(8*pi*sqrt(y)) + 1/(4*sqrt(pi))*sum(n*gammainc(-mpf(1)/2, 4*pi*n*n*y)*q**(-n*n) for n in range(1, 40))
    rep('P371 (i) Zagier: g_can from the kernel definitions = Zagier non-holomorphic part, tau = %s' % mp.nstr(tau, 3), abs(gcan - zag)/abs(zag) < 1e-18, mp.nstr(abs(gcan - zag)/abs(zag), 3))
    # d/dtaubar of 1/(8 pi sqrt y) gives c y^{-3/2} times the constant term of conj(theta)
    h = mpf(10)**-8
    f = lambda t: 1/(8*pi*sqrt(t.imag))
    dbar = ((f(tau + h) - f(tau - h))/(2*h) + I*(f(tau + I*h) - f(tau - I*h))/(2*h))/2
    rep('   d/dtaubar (1/(8 pi sqrt y)) = c y^{-3/2}', abs(dbar - c*y**(-l)) < 1e-12, mp.nstr(abs(dbar - c*y**(-l)), 3))
# 3. radial ray, s = j - 1/q - 744 at alpha = 0; j(-1/W) = j(W), so s#(W) = conj(s(-conj W)) = conj(j(-1/(-conj W)) ...)
def j_(w):
    q = exp(2*pi*I*w)
    E4 = 1 + 240*sum(n**3*q**n/(1 - q**n) for n in range(1, 400) if abs(q**n) > mpf(10)**-30)
    return E4**3/Delta(w)
def s_(w):   # j(w) = j(-1/w): evaluate where the q-series converges
    q = exp(2*pi*I*w); jw = j_(-1/w) if (-1/w).imag > w.imag else j_(w)
    return jw - 1/q - 744
okr = True; okb = True; lines = []
for deg in [10, 30, 60]:
    th = pi*deg/180; vals = []
    for rho in [mpf('0.03'), mpf('0.01'), mpf('0.003')]:   # the claim is uniformity as rho -> 0 (C(eps) may be large)
        W = rho*exp(I*(pi - th)); w = -conj(W)                # alpha - conj(W) with alpha = 0
        okr = okr and (-1/W).imag <= sin(th)/rho*(1 + mpf(10)**-20)
        vals.append(abs(s_(w))*exp(-2*pi*sin(th)/rho))
    okb = okb and max(vals) < 2 and vals[2] <= vals[0]*1.01 + 1e-12
    lines.append('%d deg: %s' % (deg, ' '.join(mp.nstr(v, 5) for v in vals)))
rep('P305 (b): Im(-1/W) <= sin(theta)/rho on the radial ray', okr)
rep('P305 (b) (2): |s#(W)| exp(-2 pi sin(theta)/rho) at rho = 0.03, 0.01, 0.003 stays bounded (D_g = 2 pi)', okb, '; '.join(lines))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
