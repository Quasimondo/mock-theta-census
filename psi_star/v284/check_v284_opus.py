# Independent check of addendum v284 (Claude Opus 5.5, 27 Dec 2026). Own code, nothing imported from verify_bilateral_decay.py.
import sys, math, cmath
from mpmath import mp, mpf, mpc, exp as mexp, log as mlog, pi as mpi, sqrt as msqrt, polylog, clsin, findroot, re as mre, im as mim, cos as mcos, sin as msin, conj, arg as marg
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
mp.dps = 30
phi = (1 + msqrt(5))/2
def U(X):
    if mre(X) >= 0: return -X**2/2 + polylog(2, -mexp(-X)) + mpi**2/12
    return -X**2 - polylog(2, -mexp(X)) - mpi**2/12
def saddle(al):            # 0 <= al <= 1/2 (conjugate for negative)
    w = (-1 + msqrt(1 + 4*mexp(-2j*mpi*al)))/2
    X = -mlog(w); V = 2j*mpi*al*X + U(X)
    return w, X, V
# ---- Lemma P400 (2): concavity, saddle region, Phi*
mn = 9
for i in range(-200, 201):
    s = i/20
    for k in range(0, 41):
        y = -2*math.pi/3 + k*(4*math.pi/3)/40
        r_, c = math.exp(s), math.cos(y)
        mn = min(mn, (2 + 3*r_*c + r_*r_)/(1 + 2*r_*c + r_*r_))
# numerical second derivative of Re V_alpha at a few points, against the closed form
ok2 = True
for (al, X) in ((0.3, mpc(0.7, 1.1)), (0.5, mpc(-1.2, -2.0)), (0.1, mpc(2.0, 0.4))):
    h = mpf('1e-6'); f = lambda s_: mre(2j*mpi*al*(s_ + 1j*mim(X)) + U(s_ + 1j*mim(X)))
    d2 = (f(mre(X) + h) - 2*f(mre(X)) + f(mre(X) - h))/h**2
    r_, c = mexp(mre(X)), mcos(mim(X))
    ok2 &= abs(d2 + (2 + 3*r_*c + r_**2)/(1 + 2*r_*c + r_**2)) < 1e-4
ys = [abs(float(mim(saddle(mpf(i)/200)[1]))) for i in range(0, 101)]
Ph = [float(mre(saddle(mpf(i)/200)[2])) for i in range(0, 101)]
a0 = findroot(lambda a: mre(saddle(a)[2]), 0.107)
okb = True
for al in (0.05, 0.2, 0.35, 0.49):
    w, X, V = saddle(mpf(al))
    for ds in (-6, -3, -1, -0.3, 0.4, 1.5, 4, 8):
        okb &= mre(2j*mpi*al*(X + ds) + U(X + ds)) <= mre(V) - mpf(3)/8*ds**2 + 1e-20
w5, X5, V5 = saddle(mpf(1)/2)
rep('Lemma P400 (2): -d^2/ds^2 Re V_alpha >= 3/2 - sqrt3/3 on R x [-2pi/3, 2pi/3] (grid min %.6f), closed form checked by finite differences; |y*| <= 2pi/3; Re V on y = y* below Phi* - (3/8)(s - s*)^2; Phi* decreasing from pi^2/60 to -pi^2/3, zero a_0 = %s; X*(1/2) = 2pi i/3, V = -pi^2/3 + i Cl2' % (mn, mp.nstr(a0, 11)),
    abs(mn - (1.5 - math.sqrt(3)/3)) < 2e-3 and mn >= 1.5 - math.sqrt(3)/3 - 1e-9 and ok2 and max(ys) <= 2*math.pi/3 + 1e-12 and okb
    and all(Ph[i] > Ph[i + 1] for i in range(100)) and abs(Ph[0] - math.pi**2/60) < 1e-12 and abs(Ph[100] + math.pi**2/3) < 1e-12
    and abs(a0 - mpf('0.1073658418')) < 1e-10 and abs(X5 - 2j*mpi/3) < 1e-25 and abs(V5 - (-mpi**2/3 + 1j*clsin(2, mpi/3))) < 1e-25)
# ---- B(z; zeta e^{-t}) directly
def Bdir(zz, q, K):
    s = mpc(0); pc = mpc(1)
    for n in range(K):
        s += zz**n*q**(n*(n + 1)//2)*pc; pc *= (1 + q**(n + 1))
    s2 = mpc(0); pc = mpc(1)
    for k in range(K):
        s2 += zz**(-1 - k)*q**(k*(k + 1))/(2*pc); pc *= (1 + q**(k + 1))
    return s + s2
def gfun(Y, m, zeta):
    r_ = msqrt(Y)
    for rho in range(1, m + 1):
        r_ *= ((1 + zeta**rho*Y)/(1 + zeta**rho))**(mpf(rho)/m - mpf(1)/2)
    return r_
def Afun(m, zeta, zz, y):
    tot = mpc(0)
    for r in range(m):
        p_ = mpc(1)
        for k in range(1, r + 1): p_ *= (1 + zeta**k*y)
        tot += zeta**(r*(r + 1)//2)*(zz*y)**r*p_
    return tot
def law_generic(m, h, a, t):
    zeta = mexp(2j*mpi*h/m); zz = mexp(2j*mpi*a)
    al = (m*a) % 1
    if al > 0.5: al -= 1
    cj = al < 0
    w, X, V = saddle(abs(mpf(al)))
    if cj: w, X, V = conj(w), conj(X), conj(V)
    beta = (1 + 2*w)/(1 + w); T = m*m*t; y = mexp(-X/m)
    return msqrt(2*mpi/(T*beta))*mexp(V/T)*gfun(y, m, zeta)*Afun(m, zeta, zz, y), al
def law_antipodal(m, h, a, t):
    zeta = mexp(2j*mpi*h/m); zz = mexp(2j*mpi*a); T = m*m*t; C2 = clsin(2, mpi/3)
    yp, ym = mexp(-2j*mpi/(3*m)), mexp(2j*mpi/(3*m))
    Ap, Am = Afun(m, zeta, zz, yp), Afun(m, zeta, zz, ym)
    return msqrt(2*mpi/(T*msqrt(3)))*mexp(-mpi**2/(3*T))*(mexp(1j*C2/T + 1j*mpi/12)*gfun(yp, m, zeta)*Ap + mexp(-1j*C2/T - 1j*mpi/12)*gfun(ym, m, zeta)*Am), Ap, Am
# ---- Lemma P399: the summand f_r(x) of v231 on the whole strip
def qpinf(u, Q):
    r_ = mpc(1); Qk = mpc(1)
    for k in range(200000):
        f = u*Qk; r_ *= 1 - f; Qk *= Q
        if abs(f) < mpf(10)**(-mp.dps - 2) and k > 5: break
    return r_
def f_r(x, r, m, h, a, t):
    zeta = mexp(2j*mpi*h/m); zz = mexp(2j*mpi*a); Q = mexp(-m*t)
    al = (m*a) % 1
    if al > 0.5: al -= 1
    val = zeta**(r*(r + 1)//2)*zz**r*mexp(2j*mpi*al*x)*mexp(-t*(m*x + r)*(m*x + r + 1)/2)
    for rho in range(1, m + 1):
        eps = 1 if rho <= r else 0
        val *= qpinf(-zeta**rho*mexp(-rho*t), Q)/qpinf(-zeta**rho*mexp(-(rho + m*eps)*t)*mexp(-m*t*x), Q)
    return val, al
def term(n, zz, q):
    if n >= 0:
        pc = mpc(1)
        for k in range(1, n + 1): pc *= 1 + q**k
        return zz**n*q**(n*(n + 1)//2)*pc
    k = -1 - n; pc = mpc(1)
    for j in range(1, k + 1): pc *= 1 + q**j
    return zz**n*q**(n*(n + 1)//2)*q**(k*(k + 1)//2)/(2*pc)
ok1 = True
m, h, a, t = 3, 1, mpf('0.13'), mpf('0.05')
q = mexp(2j*mpi*h/m)*mexp(-t); zz = mexp(2j*mpi*a)
for r in range(m):
    for j in range(-4, 4):
        v, al = f_r(mpf(j), r, m, h, a, t)
        ok1 &= abs(v - term(j*m + r, zz, q)) < mpf(10)**-20*max(1, abs(v))
errs = []
for t in (mpf('0.004'), mpf('0.002')):
    mp.dps = 40
    T = m*m*t; worst = 0
    for X in (mpc(-1.5, 0.5), mpc(-3, -1.2), mpc(-0.4, 1.9), mpc(0.8, -2.0)):
        for r in range(m):
            v, al = f_r(X/T, r, m, h, a, t)
            zeta = mexp(2j*mpi*h/m); Y = mexp(-X/m); pr = mpc(1)
            for rho in range(1, r + 1): pr *= 1 + zeta**rho*Y
            asym = mexp((2j*mpi*al*X + U(X))/T)*zeta**(r*(r + 1)//2)*(zz*Y)**r*pr*gfun(Y, m, zeta)
            worst = max(worst, float(abs(v/asym - 1)))
    errs.append(worst); mp.dps = 30
rep('Lemma P399: f_r(j) = z^n q^{n(n+1)/2}(-q;q)_n for all j in [-4, 3] (m = 3), and f_r(x) = e^{V_alpha(X)/T} a_r(X)(1 + O(t)) at points with s < 0 and s > 0, |y| up to 2.0 (errors %.4f -> %.4f)' % tuple(errs),
    ok1 and 1.6 < errs[0]/errs[1] < 2.6)
rows = []; ok = True
for (m, h, a, ts) in ((1, 0, 0.3, (0.04, 0.02, 0.01)), (1, 0, 0.45, (0.04, 0.02, 0.01)), (1, 0, 0.08, (0.04, 0.02, 0.01)),
                      (3, 1, 0.1, (0.006, 0.003, 0.0015)), (3, 2, 0.2, (0.006, 0.003, 0.0015)), (5, 2, 0.05, (0.002, 0.001, 0.0005))):
    errs = []
    for t in ts:
        t = mpf(t); mp.dps = 30 + int(3/(m*m*float(t)))
        q = mexp(2j*mpi*h/m)*mexp(-t)
        K = int(math.sqrt(2*(mp.dps*2.4)/float(t))) + 40
        Bv = Bdir(mexp(2j*mpi*a), q, K); L, al = law_generic(m, h, a, t)
        errs.append(float(abs(Bv/L - 1))); mp.dps = 30
    ok &= 1.6 < errs[0]/errs[1] < 2.6 and 1.6 < errs[1]/errs[2] < 2.6
    rows.append('m=%d h=%d a=%.2f (alpha=%+.2f): %.4f %.4f %.4f' % (m, h, a, float(al), *errs))
rep('Theorem 327 (1): B(z; zeta e^{-t}) = (2pi/(T beta))^{1/2} e^{V_alpha(X*)/T}(g(y) A(h/m; z) + O(t)), relative errors halve (incl. alpha < a_0, inside and outside the decay arc)', ok, '; '.join(rows))
# antipodal: the error oscillates with the phase Cl2/T, so compare max |error|/(saddle size * t) over two windows of t
def win_max(m, h, a, T0, closed=False, n=8):
    vals = []
    for i in range(n):
        t = mpf(T0)*(1 + mpf(i)/n); mp.dps = 30 + int(3/(m*m*float(t)))
        q = mexp(2j*mpi*h/m)*mexp(-t); K = int(math.sqrt(2*(mp.dps*2.4)/float(t))) + 40
        Bv = Bdir(mexp(2j*mpi*mpf(a)), q, K)
        if closed:
            S = 2*msqrt(mpi/(t*msqrt(3)))*mexp(-mpi**2/(3*t)); L = S*mcos(clsin(2, mpi/3)/t - 5*mpi/12)
        else:
            L, Ap, Am = law_antipodal(m, h, mpf(a), t); T = m*m*t
            S = msqrt(2*mpi/(T*msqrt(3)))*mexp(-mpi**2/(3*T))*max(abs(Ap), abs(Am))
        vals.append(float(abs(Bv - L)/S/t)); mp.dps = 30
    return max(vals)
rows = []; ok = True
for (m, h, a, T0) in ((1, 0, 0.5, 0.02), (3, 1, 0.5, 0.003), (5, 1, 0.1, 0.001), (3, 1, 1/6, 0.003)):
    v1, v2 = win_max(m, h, a, T0), win_max(m, h, a, T0/2)
    ok &= 0.7 < v2/v1 < 1.4
    rows.append('m=%d h=%d a=%s: max err/t %.3f, %.3f' % (m, h, mp.nstr(mpf(a), 3), v1, v2))
rep('Theorem 327 (2): the two-saddle law at z^m = -1; the error oscillates with the phase Cl2/T, and max |error|/(saddle size * t) over t in [T0, 2T0] and [T0/2, T0] stays the same (O(t)); includes the one-saddle case (3, 1, e^{i pi/3})', ok, '; '.join(rows))
v1, v2, v3 = win_max(1, 0, 0.5, 0.02, True, 12), win_max(1, 0, 0.5, 0.01, True, 12), win_max(1, 0, 0.5, 0.005, True, 12)
rep('Theorem 327 (2) at m = 1, z = -1: psi_1^* - f_1^*/2 = 2(pi/(t sqrt3))^{1/2} e^{-pi^2/(3t)}(cos(Cl2/t - 5pi/12) + O(t)): max |error|/(size * t) over three windows', max(v1, v2, v3) < 1.3*min(v1, v2, v3), '%.3f %.3f %.3f' % (v1, v2, v3))
# ---- Corollary 153 (b) and Observation M115
om = mexp(1j*mpi/9)
L, Ap, Am = law_antipodal(3, 1, mpf(1)/6, mpf('0.01'))
okb = abs(Ap) < 1e-25 and abs(Am - (-om**5 + om**3 - om**2 + 1)) < 1e-25
zeros = []; both = False
for m in range(1, 26, 2):
    for h in range(m):
        if math.gcd(h, m) != 1: continue
        zeta = mexp(2j*mpi*h/m)
        for j in range(m):
            zz = mexp(1j*mpi*mpf(2*j + 1)/m)
            Ap_ = Afun(m, zeta, zz, mexp(-2j*mpi/(3*m))); Am_ = Afun(m, zeta, zz, mexp(2j*mpi/(3*m)))
            if abs(Ap_) < 1e-20: zeros.append((m, h, 2*j + 1, '+'))
            if abs(Am_) < 1e-20: zeros.append((m, h, 2*j + 1, '-'))
            if abs(Ap_) < 1e-20 and abs(Am_) < 1e-20: both = True
rep('Corollary 153 (b): A_+(1/3; e^{i pi/3}) = 0 and A_- = -w^5 + w^3 - w^2 + 1; Observation M115: for odd m <= 25 the only zeros of A_+- at z^m = -1 are (3, 1, e^{i pi/3}, +) and (3, 2, e^{-i pi/3}, -), never both',
    okb and sorted(zeros) == [(3, 1, 1, '+'), (3, 2, 5, '-')] and not both, 'zeros (m, h, z = e^{i pi k/m}, sign): %s' % zeros)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
