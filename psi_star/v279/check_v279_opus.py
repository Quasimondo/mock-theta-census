# Independent check of addendum v279 (Claude Opus 5.5, 26 Dec 2026). Own code; nothing imported from verify_angle_full.py.
#  1. The saddles: r_0, eta_0 decreasing; the constants at a = 0.14; endpoint values pi^2/60, -71 pi^2/60; a_c;
#     the number -9.409 of Theorem 313 (3) (ii); Theorem 313 (2) against the true rate of K (consistency).
#  2. Lemma P383: Im(e^{-i eps} D) / min(d^2, d) on all five pieces, dense grid a in [0.002, 0.14], eps in [0, 89.5];
#     the sign of beta on C_4 (it is <= 0, not >= 0 as printed) and the corrected constant of Im D on C_4.
#  3. Lemma P384: the same on the horizontal line, a in [0.14, 1], eps in {60, 75, 90}; the sum-of-squares identities, the
#     identity for h(lambda_*), positivity of the two polynomials, the sign structure of Delta(a), and f_60(lambda_1(0.14)).
#  4. Lemma P385: the linear margins.
#  5. Corollary 147 end to end: F(z; q) from its q-series against T_grow + sum_{k<4} c_k t^k (+ T_ker) at new points
#     (eps >= 60 deg, and z = 1 at 20 and 80 deg), |x| halved.
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, polylog, re, im, conj, nstr, findroot, cos, sin, radians, fsum
import sympy as sp, math, sys
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
mp.dps = 30
phi = (1 + sqrt(5))/2
def W0(a):
    if a == 0: return -phi
    if a == 1: return 1/phi
    s = sqrt(1 + 4*exp(-2j*pi*a)); c = [(-1 + s)/2, (-1 - s)/2]
    return max(c, key=lambda W: im(W))
W1 = lambda a: conj(W0(1 - a))
def logW0(a):
    W = W0(a); return log(W)      # principal: Im in [0, pi] since Im W0 >= 0
def V(w, a): return -w**2/2 + 2j*pi*(1 - a)*w + polylog(2, -exp(w))
def Va(w, a): return -w**2/2 - 2j*pi*a*w + polylog(2, -exp(w))
# ---- 1.
A = [mpf(i)/1000 for i in range(1, 1000)]
r0 = [re(logW0(a)) for a in A]; e0 = [im(logW0(a)) for a in A]
rep('r_0, eta_0 strictly decreasing on (0, 1) (grid 0.001)', all(r0[i + 1] < r0[i] for i in range(len(A) - 1)) and all(e0[i + 1] < e0[i] for i in range(len(A) - 1)))
w = logW0(mpf('0.14'))
rep('a = 0.14: r_0 = 0.446162, pi - eta_0 = 0.245272, r_top = 0.02134, (pi-eta_0)/r_0 = 0.54974',
    abs(re(w) - mpf('0.446162')) < 1e-6 and abs(pi - im(w) - mpf('0.245272')) < 1e-6 and abs(re(w) - sqrt(3)*(pi - im(w)) - mpf('0.02134')) < 1e-5
    and abs((pi - im(w))/re(w) - mpf('0.54974')) < 1e-5, '%s %s' % (nstr(re(w), 8), nstr(pi - im(w), 8)))
e1 = abs(Va(-log(phi), 0) + pi**2/12 - pi**2/60)
e2 = abs(re(Va(log(phi) - 1j*pi + 1j*mpf(10)**-25, 1)) + pi**2/12 + 71*pi**2/60)
rep('endpoint values pi^2/60 and -71 pi^2/60', e1 < 1e-20 and e2 < 1e-15, '%s %s' % (nstr(e1, 3), nstr(e2, 3)))
f = lambda a: re(Va(log(W1(a)), a)) + pi**2/12
ac = findroot(f, mpf('0.107'))
rep('a_c = 0.1073658418...', abs(ac - mpf('0.1073658418')) < 1e-9, nstr(ac, 14))
rep('Re(V(w_0(0.11)) + pi^2/12) + pi^2/60 < -9.4', re(V(logW0(mpf('0.11')), mpf('0.11'))) + pi**2/12 + pi**2/60 < -9.4,
    nstr(re(V(logW0(mpf('0.11')), mpf('0.11'))) + pi**2/12 + pi**2/60, 8))
ok = all(re(Va(log(W1(a)), a)) + pi**2/12 <= -(2*a - mpf(11)/12)*pi**2 for a in [mpf(i)/100 for i in range(50, 100)])
rep('Thm 313 (2) is consistent: the true rate Re(V_a(w_1)) + pi^2/12 <= -(2a - 11/12) pi^2 on [1/2, 1)', ok)
ok = all(im(Va(log(W1(a)), a)) > 0 and abs(im(Va(log(W1(a)), a)) + im(V(logW0(a), a))) < 1e-20 for a in [mpf(i)/50 for i in range(1, 50)])
rep('Vol(z) = Im V_a(w_1) = -Im V(w_0) > 0', ok)
# ---- 2. Lemma P383
d = exp(1j*radians(150))
def Dfun(w, a, w0V): return V(w, a) - w0V
def pieces(a, eps):
    w0 = logW0(a); r_0, eta0 = re(w0), im(w0)
    stop, sbot = 2*(pi - eta0), -2*eta0
    rtop = re(w0 + stop*d); rbot = re(w0 + sbot*d); rU = -pi*tan_(eps)
    pts = []
    for i in range(1, 25): pts.append(rU - mpf(i)**1.6/4 + 2j*pi)                                  # C1
    umax = pi/cos(eps)
    for i in range(0, 25): pts.append(1j*pi + (umax*i/24)*1j*exp(1j*eps))                          # C2
    for i in range(0, 13): pts.append(rtop*i/12 + 1j*pi - 1j*mpf(10)**-20)                        # C3 (from inside the strip)
    for i in range(0, 41):
        s = stop + (sbot - stop)*i/40
        if abs(s) > 1e-12: pts.append(w0 + s*d)                                                     # C4
    for i in range(0, 20): pts.append(rbot + mpf(i)**1.5/2)                                       # C5
    return w0, pts
tan_ = lambda e: sin(e)/cos(e)
worst = 1e9; where = None
for a in [mpf('0.002'), mpf('0.01'), mpf('0.03'), mpf('0.06'), mpf('0.1'), mpf('0.12'), mpf('0.14')]:
    for edeg in [0, 15, 30, 45, 60, 70, 80, 85, 89.5]:
        eps = radians(edeg); w0, pts = pieces(a, eps); w0V = V(w0, a)
        for w in pts:
            dd = abs(w - w0); val = im(exp(-1j*eps)*Dfun(w, a, w0V))/min(dd**2, dd)
            if val < worst: worst, where = val, (float(a), edeg, complex(w))
rep('Lemma P383: Im(e^{-i eps} D)/min(d^2, d) > 0 on all five pieces', worst > 0, 'min %s at a, eps, w = %s' % (nstr(worst, 4), where))
# beta on C4, and Im(d^2 V'') >= 0.886
mb = -1e9; mi = 1e9; mr = -1e9
for a in [mpf('0.002'), mpf('0.05'), mpf('0.1'), mpf('0.14')]:
    w0 = logW0(a); eta0 = im(w0); stop, sbot = 2*(pi - eta0), -2*eta0
    for i in range(0, 201):
        s = stop + (sbot - stop)*i/200; z_ = exp(w0 + s*d); val = (1 + 2*z_)/(1 + z_)
        beta = -im(val); alpha = re(val); Vpp = -val
        mb = max(mb, beta); mi = min(mi, im(d**2*Vpp)); mr = max(mr, re(d**2*Vpp))
rep('C_4: beta <= 0 (the printed beta = e^u sin v/|1+zeta|^2 >= 0 has the wrong sign); Im(d^2 V\'\') >= 0.886; Re(d^2 V\'\') <= -0.75',
    mb <= 1e-25 and mi >= 0.886 and mr <= -0.75, 'max beta %s, min Im %s, max Re %s' % (nstr(mb, 3), nstr(mi, 5), nstr(mr, 5)))
# ---- 3. Lemma P384
x_, v2 = sp.symbols('x v2')
u_ = (1/x_ - 1 - x_)/2
vv2 = sp.simplify(x_ - u_**2)
id1 = sp.simplify(3*(x_**2 - x_ + 3)**2 - 4*x_**2*vv2 - (4*(x_**2 - x_ + 1)**2 + 8*(x_ - sp.Rational(3, 4))**2 + sp.Rational(39, 2)))
id2 = sp.simplify(3*(5*x_**2 - 3*x_ + 3)**2 - 4*x_**2*vv2 - (4*(4*x_**2 - 3*x_ + 2)**2 + 12*(x_**2 + x_/6)**2 + sp.Rational(47, 3)*(x_ - sp.Rational(12, 47))**2 + sp.Rational(516, 47)))
lst = (3*x_**2 - x_ + 1)/(4*x_*(x_**2 - 1))
id3 = sp.simplify(2*x_*lst**2 + 3*u_*lst + 1 - (x_**2 - x_ + 3)*vv2/(2*(x_**2 - 1)**2))
rep('P384: the two sum-of-squares identities and the identity for 2x l*^2 + 3u l* + 1 (exact)', id1 == 0 and id2 == 0 and id3 == 0, '%s %s %s' % (id1, id2, id3))
phi2 = float((3 + 5**0.5)/2)
p1 = sp.expand((x_**2 - 1)**2*(3*x_**2 - x_ + 1)**2 - 12*x_**2*(x_**2 - x_ + 3)**2*vv2)
p1 = sp.Poly(sp.together(p1*x_**2).expand() if sp.denom(sp.together(p1)) != 1 else p1, x_) if False else sp.together(p1)
num1 = sp.Poly(sp.numer(p1), x_); den1 = sp.denom(p1)
r1 = [r for r in sp.Poly(num1, x_).nroots() if abs(sp.im(r)) < 1e-12 and 1.85 <= sp.re(r) <= phi2]
p2 = sp.Poly(sp.expand((3*x_**2 - x_ + 1)**2 - 8*x_*(x_**2 - 1)**2), x_)
r2 = [r for r in p2.nroots() if abs(sp.im(r)) < 1e-12 and 1 < sp.re(r) <= 1.85]
pos1 = all(num1.eval(sp.Rational(185, 100) + k*sp.Rational(1, 100)) > 0 for k in range(0, 78))
pos2 = all(p2.eval(1 + k*sp.Rational(85, 10000)) > 0 for k in range(1, 101))
rep('P384: p_1 > 0 on [1.85, phi^2] and (3x^2-x+1)^2 - 8x(x^2-1)^2 > 0 on (1, 1.85] (no real roots there; grid)', not r1 and not r2 and pos1 and pos2,
    'denominator of p_1: %s' % den1)
# sign structure of Delta, x <= 1
bad = []; region = []
for i in range(1, 1000):
    a = mpf(i)/1000; W = W0(a); u, v, x = re(W), im(W), abs(W)**2
    c = 3*u - v/sqrt(3); D = c**2 - 8*x
    if D >= 0 and c < 0:
        region.append(float(a))
        if x <= 1: bad.append(float(a))
rep('P384: {Delta >= 0, 3u - v/sqrt3 < 0} is an interval (0, a_conv] with x > 1 there', not bad and region == [i/1000 for i in range(1, len(region) + 1)],
    'a_conv in [%.3f, %.3f]; note: 3u - v/sqrt3 < 0 also on x <= 1 up to a ~ 0.7 (Delta < 0 there), so the parenthetical claim "3u - v/sqrt3 >= 0 whenever x <= 1" is false, unused' % (region[-1], region[-1] + 0.001))
def f60(lam, a):
    W = W0(a); Z = lam*(1 + lam*W)/(1 + W); e = radians(60)
    return sin(e)*log(abs(Z)) + cos(e)*(im(log(1 + W)) - im(log(1 + lam*W)))
W = W0(mpf('0.14')); u, v, x = re(W), im(W), abs(W)**2; c = 3*u - v/sqrt(3)
lam1 = (-c - sqrt(c**2 - 8*x))/(4*x)
rep('f_60(lambda_1(0.14)) = -0.0119633', abs(f60(lam1, mpf('0.14')) + mpf('0.0119633')) < 1e-7, nstr(f60(lam1, mpf('0.14')), 9))
worst = 1e9; where = None
for i in range(0, 87):
    a = mpf('0.14') + mpf(i)/100
    if a > 1: a = mpf(1)
    w0 = logW0(a) if a < 1 else log(1/phi); w0V = V(w0, a)
    for edeg in [60, 75, 90]:
        eps = radians(edeg)
        for j in range(-200, 201):
            if j == 0: continue
            s_ = mpf(j)/20 if abs(j) <= 100 else mpf(j - 100*(1 if j > 0 else -1))*(mpf(1)/2) + (5 if j > 0 else -5)
            ww = w0 + s_
            val = im(exp(-1j*eps)*(V(ww, a) - w0V))/min(s_**2, abs(s_))
            if val < worst: worst, where = val, (float(a), edeg, float(s_))
rep('Lemma P384: Im(e^{-i eps} D)/min(s^2, |s|) > 0 on the horizontal line, a in [0.14, 1], eps = 60, 75, 90 (the text says numerically c_0 >= 0.24; the minimum is 0.2388, at a = 0.14, eps = 60, s = -1.85)',
    worst > 0.2, 'min %s at %s' % (nstr(worst, 5), where))
# ---- 4. Lemma P385
l1 = 2*math.pi*math.cos(math.radians(83)) - math.log(2)*math.sin(math.radians(83))
l2 = -2*math.pi*0.16*math.cos(math.radians(83)) + math.log(2)*math.sin(math.radians(83))
rep('Lemma P385 linear margins 0.07775, 0.56546', abs(l1 - 0.07775) < 2e-5 and abs(l2 - 0.56546) < 2e-5, '%.5f %.5f' % (l1, l2))
# ---- 5. Corollary 147 end to end
zs = sp.symbols('z'); K = 6
Dz = lambda f_: sp.together(zs*sp.diff(f_, zs))
def Dp1(f_, j):
    for _ in range(j): f_ = sp.together(Dz(f_) + f_)
    return f_
cc = [1/(1 - 2*zs)]
for k in range(1, K + 1):
    s__ = sum(sp.Rational((-1)**j + (-2)**j)/sp.factorial(j)*Dp1(cc[k - j], j) for j in range(1, k + 1))
    cc.append(sp.together(zs*s__/(1 - 2*zs)))
cnum = [sp.lambdify(zs, ck, 'mpmath') for ck in cc]
def Fq(z, q):
    s_ = mpc(0); term = mpc(1); n = 0; P = mpc(1)
    while True:
        tn = z**n*q**(n*(n + 1)/2)*P; s_ += tn
        if n > 50 and abs(tn) < mpf(10)**(-mp.dps + 5) and abs(q)**n < 0.5: break
        n += 1; P *= 1 + q**n
    return s_
def Tgrow(a, x):
    t = -2j*pi*x; W = W0(a) if a < 1 else 1/phi; w0 = log(W)
    return (1 + W)*sqrt(W)*sqrt(pi/(t*(1 + 2*W)))*exp((V(w0, a) + pi**2/12)/t)
def Tker(a, x):
    t = -2j*pi*x; b = sqrt(x); W = W1(a); w1 = log(W)
    P = exp(pi**2/(12*t) + t/6)/(sqrt(2)*b)
    return 1j*P*exp(-pi*1j*a)/(2*pi*b)*sqrt(2*pi*t*(1 + W)/(1 + 2*W))*exp(Va(w1, a)/t)
def rg(a, e): 
    W = W0(a) if a < 1 else 1/phi; Vv = V(log(W), a); return -cos(e)*im(Vv) + sin(e)*(re(Vv) + pi**2/12)
cases = [(mpf(1), 80), (mpf(1), 20), (mpf('0.97'), 70), (mpf('0.9'), 62), (mpf('0.03'), 80)]
for a, edeg in cases:
    eps = radians(edeg); z = exp(2j*pi*a); rows = []
    for X in [200, 400]:
        mp.dps = 40 + int(25*X/200)
        x = exp(1j*eps)/X; t = -2j*pi*x; q = exp(2j*pi*x)
        Fv = Fq(z, q); ser = fsum(cnum[k](z)*t**k for k in range(4))
        Tg = Tgrow(a, x); Tk = Tker(a, x) if a < 0.5 else mpc(0)
        rest = Fv - ser
        if abs(Tg) >= abs(Tk):
            dev = min(abs((rest - Tk)/Tg - 1), abs((rest - Tk)/(-Tg) - 1)); lab = 'T_grow'
        else:
            dev = min(abs((rest - Tg)/Tk - 1), abs((rest - Tg)/(-Tk) - 1)); lab = 'T_ker'
        rows.append((X, dev, lab, abs(Tg), abs(Tk), abs(cnum[4](z)*t**4)))
    mp.dps = 30
    ok = rows[1][1] < 0.75*rows[0][1] + 1e-6 and rows[1][1] < 0.05
    rep('Cor 147 at a = %s, eps = %d: (F - sum_{k<4} c_k t^k - other)/T -> 1 (dominant %s)' % (nstr(a, 3), edeg, rows[0][2]), ok,
        '; '.join('|x| = 1/%d: dev %s, |T_grow| %s, |T_ker| %s, |c_4 t^4| %s' % (X, nstr(dv, 3), nstr(g, 3), nstr(k_, 3), nstr(c4, 2)) for X, dv, _, g, k_, c4 in rows)
        + '; r_g = %s' % nstr(rg(a, eps), 4))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
