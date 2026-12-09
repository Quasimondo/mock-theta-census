"""Further check of v53 (Claude Opus, 9 Dec 2026): Lemma P6 (i), (ii) and Proposition P7 (i)-(iii).
Reuses the independent machinery of psi_star/v52/check_v51_52.py (characters, g^AB, ghat, quadrature on the
imaginary axis), which was written from v38/v52 and not from any script of v53.
 1. Lemma P6 (i): c0(x) S Pi(-1/x) = J0 Pi(4x) above the axis (both sides by quadrature).
 2. Lemma P6 (ii): above the axis M(x) (Theorem 16, q-series alone) = 2 kappa J0 Pi(4x); below the axis (Re x > 0)
    2 kappa J0 Pi(4x) (principal root) = c0 S Theta^AB(-1/x) + (Theta_B, Theta_A)(4x) (the form of Theorem 34 checked
    in v52), and the consequence 2 kappa J0 Y(4x) = c0 S Theta^AB(-1/x) with Y on the straight segment.
 3. Proposition P7 for two instances: h = ghat, rho = S (v51) and h = J0 g^AB(2w), rho = S J0 (v53 §3), k = 0.37 - 0.2i:
    (i) G(u) - c(u) rho G(-1/u) = N(u) below the axis, (ii) R(u) - c(u) rho R(-1/u) = N(u) above, the Wirtinger
    derivative dR/d(ubar) = k (2i Im u)^{-1/2} h(-ubar) (so d(H - R)/d(ubar) is the stated one), and c(u)c(-1/u) = -1
    below the axis (the uniqueness step).  Hypothesis (a) is verified numerically for both h first."""
import mpmath as mp, re, sys, os
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, '..', 'v52', 'check_v51_52.py')).read()
defs = src[:src.index('# (a)')] + src[src.index('# theta-type sums'):src.index('# (c), (c\')')]
defs += src[src.index('def poch'):src.index('def Phit')] + src[src.index('def psis'):src.index('c0 = lambda')]
exec(defs)
c0 = lambda x: mp.exp(I*pi/4)/mp.sqrt(2*x)
mp.mp.dps = 25
ok_all = True
def rep(name, val, tol):
    global ok_all
    ok = val < tol; ok_all &= ok
    print(('ok  ' if ok else 'FAIL') + f' {name}: {mp.nstr(val, 3)}')
vec = lambda a, b: mp.matrix([a, b])
Pi = lambda tau: per(gAB_iv, tau)
# 1
for x in (mp.mpc(0.4, 0.5), mp.mpc(-0.3, 0.6), mp.mpc(0.7, 1.1)):
    rep(f'1. Lemma P6 (i) at x = {mp.nstr(x, 3)}', mp.norm(c0(x)*(S*Pi(-1/x)) - J0*Pi(4*x)), 1e-18)
# 2 above
for x in (mp.mpc(0.4, 0.5), mp.mpc(-0.3, 0.6)):
    q = mp.exp(2*pi*I*x); p = mp.exp(-pi*I/x)
    p0, p1 = psis(q); f0, f1 = phis(-p)
    Psi = vec(2*mp.exp(2*pi*I*x*11/60)*p1, 2*mp.exp(-2*pi*I*x/60)*p0)
    Phi = vec(mp.exp(pi*I/(120*x))*f0, mp.exp(49*pi*I/(120*x))*f1)
    M = 2*c0(x)*(S*Phi) - Psi
    rep(f'2. Lemma P6 (ii) above the axis, x = {mp.nstr(x, 3)}: |M - 2 kappa J0 Pi(4x)|', mp.norm(M - 2*kappa*(J0*Pi(4*x))), 1e-18)
def ThetaAB(tau, nmax=1500):
    a = b = mp.mpc(0)
    for n in range(1, nmax):
        c = chiAB(n)
        if c[0] or c[1]:
            e = mp.exp(-I*pi*n*n*tau/120); a += c[0]*e; b += c[1]*e
    return vec(a, b)
def gAB_any(z):      # g^AB anywhere in the upper half-plane: Lemma P4 when -4/z is higher up
    return gAB(z) if mp.im(z) >= mp.im(-4/z) else (-I*z/2)**(-1.5)*(S*J0*gAB(-4/z))
def Yseg(tp):        # int_0^{-tp} gAB(z)(z + tp)^{-1/2} dz on the segment z = -lam tp, with 1 - lam = s^2
    f = lambda s_, k: gAB_any(-(1 - s_*s_)*tp)[k]*(s_*s_*tp)**(-0.5)*(-tp)*2*s_ if s_ < 1 else mp.mpc(0)
    return vec(*[mp.quad(lambda s_: f(s_, k), [0, 0.3, 0.7, 1]) for k in (0, 1)])
for x in (mp.mpc(0.6, -0.5), mp.mpc(1.2, -0.7), mp.mpc(0.3, -0.8)):
    T4 = ThetaAB(4*x); TB_TA = vec(-T4[1], T4[0])
    lhs = 2*kappa*(J0*Pi(4*x))
    rep(f'2. Lemma P6 (ii) below the axis, x = {mp.nstr(x, 3)}: |2 kappa J0 Pi(4x) - Thm 34 form|', mp.norm(lhs - (c0(x)*(S*ThetaAB(-1/x)) + TB_TA)), 1e-18)
    rep(f'   2 kappa J0 Y(4x) = c0 S Theta^AB(-1/x) at x = {mp.nstr(x, 3)}', mp.norm(2*kappa*(J0*Yseg(4*x)) - c0(x)*(S*ThetaAB(-1/x))), 1e-15)
# 3
c = lambda u: mp.exp(I*pi/4)*u**(-0.5)
inst = [('h = ghat, rho = S', ghat, ghat_iv, S),
        ('h = J0 gAB(2w), rho = S J0', lambda w: J0*gAB(2*w), lambda v: J0*gAB_iv(2*v), S*J0)]
k = mp.mpc(0.37, -0.2)
for name, h, h_iv, rho in inst:
    for w in (mp.mpc(0.3, 1.1), mp.mpc(-0.6, 0.9)):
        rep(f'3. {name}: hypothesis (a) at w = {mp.nstr(w, 3)}', mp.norm(h(-1/w) + (-I*w)**1.5*(rho*h(w))), 1e-18)
    def hany(w, h=h, rho=rho):          # (a) solved for h(w): h(w) = -(-iw)^{-3/2} rho h(-1/w)
        return h(w) if mp.im(w) >= mp.im(-1/w) else -(-I*w)**(-1.5)*(rho*h(-1/w))
    def N(u, h_iv=h_iv, hany=hany):     # k int_0^{i inf}, the path passing to the right of -u
        if mp.re(u) >= 0 or mp.im(u) >= 0:
            return k*vec(*[mp.quad(lambda v: h_iv(v)[j]*(I*v + u)**(-0.5)*I, [0, 0.25, 1, 4, mp.inf]) for j in (0, 1)])
        a = -u + 0.5               # 0 -> a (straight) -> a + i inf
        seg = [mp.quad(lambda l: hany(l*a)[j]*(l*a + u)**(-0.5)*a, [0, 0.5, 1]) for j in (0, 1)]
        up = [mp.quad(lambda t: hany(a + I*t)[j]*(a + I*t + u)**(-0.5)*I, [0, 1, 4, mp.inf]) for j in (0, 1)]
        return k*vec(seg[0] + up[0], seg[1] + up[1])
    def vert(a, u, hany=hany):          # k int_a^{a + i inf} h(w)(w+u)^{-1/2} dw
        return k*vec(*[mp.quad(lambda t: hany(a + I*t)[j]*(a + I*t + u)**(-0.5)*I, [0, 0.5, 2, mp.inf]) for j in (0, 1)])
    def G(u, hany=hany):                # k int_{-u}^{-u + i inf}, t = s^2 at the singular end
        return k*vec(*[mp.quad(lambda s_: hany(-u + I*s_*s_)[j]*(I*s_*s_)**(-0.5)*I*2*s_, [0, 0.7, 1.5, mp.inf]) for j in (0, 1)])
    R = lambda u: vert(-mp.conj(u), u)
    for u in (mp.mpc(0.3, -0.7), mp.mpc(-0.5, -0.6)):
        rep(f'3. P7 (i) {name}, u = {mp.nstr(u, 3)}: |G - c rho G(-1/u) - N|', mp.norm(G(u) - c(u)*(rho*G(-1/u)) - N(u)), 1e-15)
        rep(f'   c(u)c(-1/u) + 1 at u = {mp.nstr(u, 3)}', abs(c(u)*c(-1/u) + 1), 1e-20)
    for u in (mp.mpc(0.4, 0.6), mp.mpc(-0.7, 0.5)):
        rep(f'3. P7 (ii) {name}, u = {mp.nstr(u, 3)}: |R - c rho R(-1/u) - N|', mp.norm(R(u) - c(u)*(rho*R(-1/u)) - N(u)), 1e-15)
    u = mp.mpc(0.4, 0.6); e = mp.mpf('1e-6')
    dR = ((R(u + e) - R(u - e))/(2*e) + I*(R(u + I*e) - R(u - I*e))/(2*e))/2
    rep(f'3. P7 (ii) {name}: |dR/d(ubar) - k (2i Im u)^(-1/2) h(-ubar)|', mp.norm(dR - k*(2*I*mp.im(u))**(-0.5)*h(-mp.conj(u))), 1e-8)
print('ALL OK' if ok_all else 'SOME FAILED')
