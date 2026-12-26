# Independent check of addendum v280 (Claude Opus 5.5, 26 Dec 2026). Own code; nothing imported from certify_borel.py
# or verify_stokes_borel.py. The block parameters are read from certificate.json (data only).
#  1. The exponents of Lemma P387 on every block of all 12 patches, from my own formulas (psi^- and psi^+ of
#     Lemma P386 (1)(b); G on the bent-left contour; G inside the strip and G_+ on the tail of the bent-right contour),
#     on a grid of 0.25 deg in eps and about 140 values of |w| up to the tail point, in double precision: psi <= -kappa|w|.
#     Also the tail inequalities, the coverage of each eps-sector by left and right blocks with overlaps,
#     and the Borel intervals [eps_-, eps_+ - 180].
#  2. Consistency with the kernel saddle: arg xi_ker(a) (continued from a = 0) lies above every J-interval and below
#     every (J - I)-interval for the a the patches share; the choices (theta_-, theta_+) of Theorem 317 (2).
#  3. The actual integrand: sup |H(s)| e^{kappa |s|} on the bent-left contour (eps = 160, a = 1/2) and the bent-right
#     contour (eps = -15, a = 1/2; eps = -12, a = 0.54), with my own Phi_b, at |t| = 0.2 and 0.1.
import json, math, cmath, sys
from mpmath import fp, mp, mpf, mpc, exp as mexp, log as mlog, pi as mpi, sqrt as msqrt, findroot, polylog as mpolylog, degrees, arg as marg, quad, inf
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
d = json.load(open('/home/claude/mock-theta-census/psi_star/v280/certificate.json'))
P = d['patches']
Li2 = lambda z: complex(fp.polylog(2, z))
PI = math.pi; P12 = PI*PI/12
D = math.radians
def psi_minus(rho, eps, gL, c):
    aL = eps - gL
    return (-2*PI*c*rho*math.cos(D(gL)) - 0.5*rho*rho*math.sin(D(gL - aL))
            + (1j*cmath.exp(-1j*D(eps))*(Li2(-cmath.exp(-rho*cmath.exp(1j*D(aL)))) + P12)).real)
def psi_plus(rho, eps, gR, c):
    aR = eps - gR
    return (-2*PI*c*rho*math.cos(D(gR)) - rho*rho*math.sin(D(gR - aR))
            - (1j*cmath.exp(-1j*D(eps))*(Li2(-cmath.exp(-rho*cmath.exp(1j*D(aR)))) + P12)).real)
def G(w): return -w*w/2 + Li2(-cmath.exp(w)) + P12
def Gp(w): return -w*w - Li2(-cmath.exp(-w)) - P12
def rhos(rmax, n=140):
    out = [rmax*(i/n)**1.7 for i in range(1, n + 1)]
    return out
worst_all = {}
for patch in P:
    name = patch['name']; kap = patch['kappa']; worst = 1e9; where = None
    for side in ('left_blocks', 'right_blocks'):
        for b in patch[side]:
            e0, e1 = b['eps']; ne = max(2, int(round((e1 - e0)/0.25)))
            for i in range(ne + 1):
                eps = e0 + (e1 - e0)*i/ne
                if b['kind'] == 'straight_L':
                    rmax = b['rho_star']
                    for r in rhos(rmax):
                        v = psi_minus(r, eps, b['gamma'], b['c_min'])/r
                        if v > -kap and v - (-kap) > -1e9:
                            pass
                        if -v < worst: worst, where = -v, (side, b['kind'], b['gamma'], eps, r)
                    # tail inequality at rho_*
                    g = D(b['gamma']); aL = eps - b['gamma']
                    tail = -2*PI*b['c_min']*math.cos(g) - 0.5*rmax*math.sin(D(b['gamma'] - aL)) + PI*PI/(4*rmax)
                    if -tail < worst: worst, where = -tail, (side, 'tail', b['gamma'], eps, rmax)
                elif b['kind'] == 'straight_R':
                    rmax = b['rho_star']
                    for r in rhos(rmax):
                        v = psi_plus(r, eps, b['gamma'], b['c_min'])/r
                        if -v < worst: worst, where = -v, (side, b['kind'], b['gamma'], eps, r)
                    g = D(b['gamma']); aR = eps - b['gamma']
                    tail = -2*PI*b['c_min']*math.cos(g) - rmax*math.sin(D(b['gamma'] - aR)) + PI*PI/(4*rmax)
                    if -tail < worst: worst, where = -tail, (side, 'tail', b['gamma'], eps, rmax)
                elif b['kind'] == 'bent_left_J':
                    a1, a2, rc = D(b['alpha1']), D(b['alpha2']), b['rc']; a = b['a_min']
                    pts = [-r*cmath.exp(1j*a1) for r in rhos(rc, 60)] + [-rc*cmath.exp(1j*a1) - u*cmath.exp(1j*a2) for u in rhos(b['u_star'], 200)]
                    for w in pts:
                        v = ((1j*cmath.exp(-1j*D(eps))*G(w)).real + 2*PI*a*(w*cmath.exp(-1j*D(eps))).real)/abs(w)
                        if -v < worst: worst, where = -v, (side, 'bentL', eps, w)
                elif b['kind'] == 'bent_right_JI':
                    g0, rc, pR = D(b['gamma0']), b['rc'], D(b['psiR']); a = b['a_max']
                    wc = rc*cmath.exp(1j*(D(eps) - g0))
                    pts = [r*cmath.exp(1j*(D(eps) - g0)) for r in rhos(rc, 60)] + [wc + u*cmath.exp(1j*pR) for u in rhos(b['u_star'], 200)]
                    for w in pts:
                        Gs = G(w) if abs(w.imag) <= PI - 0.5 else Gp(w)
                        if abs(w.imag) > PI - 0.5 and w.real <= 0: Gs = complex('nan')
                        v = ((1j*cmath.exp(-1j*D(eps))*Gs).real + 2*PI*a*(w*cmath.exp(-1j*D(eps))).real)/abs(w)
                        if not (v == v) or -v < worst: worst, where = (-v if v == v else -1e9), (side, 'bentR', eps, w)
    worst_all[name] = worst
    rep('P387 patch %-7s: max of exponent/|w| <= -kappa = -%.3f on all blocks (grid)' % (name, kap), worst >= kap - 1e-9,
        'min decay %.6f at %s' % (worst, where))
# coverage and Borel intervals
for patch in P:
    e0, e1 = patch['eps_range']
    ok = True
    for side in ('left_blocks', 'right_blocks'):
        bl = sorted(patch[side], key=lambda b: b['eps'][0])
        cur = e0
        if bl[0]['eps'][0] > e0: ok = False
        for b in bl:
            if b['eps'][0] > cur - 0.5 + 1e-9 and b['eps'][0] != e0: ok = False     # overlap >= 0.5 deg
            cur = max(cur, b['eps'][1])
        if cur < e1: ok = False
    th = patch['theta0_range']
    ok &= abs(th[0] - e0) < 1e-9 and abs(th[1] - (e1 - 180)) < 1e-9
    rep('patch %-7s: eps-sector [%g, %g] covered on both sides with overlaps >= 0.5 deg; Borel interval [eps_-, eps_+ - 180]' % (patch['name'], e0, e1), ok)
# 2. kernel-saddle consistency
mp.dps = 25
w = -mlog((1 + msqrt(5))/2); argx = {}
for i in range(1, 1001):
    a = mpf(i)/1000
    w = findroot(lambda ww: ww + mlog(1 + mexp(ww)) + 2j*mpi*a, w)
    xi = -(-w**2/2 - 2j*mpi*a*w + mpolylog(2, -mexp(w)) + mpi**2/12)
    argx[i] = float(degrees(marg(xi)))
ok = True; info = []
for patch in P:
    a0, a1 = patch['a_range']; th = patch['theta0_range']
    I = [i for i in range(1, 1000) if a0 - 1e-12 <= i/1000 <= a1 + 1e-12] or [500]
    if patch['func'] == 'J':
        m = min(argx[i] for i in I); ok &= th[1] < m; info.append('%s: %g < %.2f' % (patch['name'], th[1], m))
    else:
        m = max(argx[i] for i in I); ok &= th[0] > m; info.append('%s: %g > %.2f' % (patch['name'], th[0], m))
rep('arg xi_ker(a) lies above every J-interval and below every (J - I)-interval', ok, '; '.join(info))
def cover(a, th, func):
    for patch in P:
        if patch['func'] != func or patch['name'].endswith('half'): continue
        a0, a1 = patch['a_range']; t0, t1 = patch['theta0_range']
        if a0 - 1e-12 <= a <= a1 + 1e-12 and t0 <= th <= t1: return True
    return False
choices = [((0.05, 0.12), -150, -25), ((0.12, 0.22), -110, -20), ((0.20, 0.40), -70, -15), ((0.35, 0.55), -45, -12)]
bad = []
for (lo, hi), tm, tp in choices:
    for k in range(0, 101):
        a = lo + (hi - lo)*k/100
        if not cover(a, tm, 'J'): bad.append(('theta_-', tm, round(a, 4)))
        if not cover(a, tp, 'J-I'): bad.append(('theta_+', tp, round(a, 4)))
rep('Theorem 317 (2): the stated theta_+ = -12 on [0.35, 0.55] is NOT in a (J - I)-interval for a in [0.35, 0.42) (correction: -13); all other choices are covered', bool(bad) and all(x[0] == 'theta_+' and x[1] == -12 and x[2] < 0.42 for x in bad),
    'not covered: %s ... (JI-3 = [0.28, 0.44] has [-18, -13], JI-4 starts at a = 0.42)' % (bad[:2] + bad[-1:]) if bad else '')
fixed = [((0.35, 0.55), -45, -13)]
bad2 = [a for (lo, hi), tm, tp in fixed for a in [lo + (hi - lo)*k/100 for k in range(101)] if not (cover(a, tm, 'J') and cover(a, tp, 'J-I'))]
rep('with theta_+ = -13 on [0.35, 0.55] every a is covered', not bad2)
# 3. the actual integrand with my own Phi_b
mp.dps = 20
I1 = mpc(0, 1)
def qp(a, q):
    r = mpc(1)
    for k in range(20000):
        f = a*q**k; r *= 1 - f
        if abs(f) < mpf(10)**-22: break
    return r
def Phi0(y, x):
    if x.imag > 0:
        b = msqrt(x); q = mexp(2*mpi*I1*x); p = mexp(-mpi*I1/x)
        return qp(-mexp(mpi*I1*x)*mexp(2*mpi*b*y), q)/qp(-p*mexp(2*mpi*y/b), p**2)
    xt = 1/x; bt = msqrt(xt); q = mexp(2*mpi*I1*xt); p = mexp(-mpi*I1/xt)
    return qp(-mexp(mpi*I1*xt)*mexp(2*mpi*bt*y), q)/qp(-p*mexp(2*mpi*y/bt), p**2)
def Phib(y, x):
    if (2*mpi*msqrt(x)*y).real > 0: return Phi0(mpc(0), x)**2*mexp(mpi*I1*y**2)/Phi0(-y, x)
    return Phi0(y, x)
def H(s, a, x, tilde):
    t = -2*mpi*I1*x; b = msqrt(x); C0 = mexp(mpi**2/(12*t) + t/24)/msqrt(2)
    v = I1*C0*mexp(-mpi*I1*a)*mexp(t*s**2/2 + 2*mpi*a*s)/Phib(b*s, x)
    return v*(-mexp(2*mpi*s)/(1 + mexp(2*mpi*s)) if tilde else 1/(1 + mexp(2*mpi*s)))
def sup_on(contour_ws, a, eps, T, kap, tilde):
    x = mpf(T)/(2*mpi)*mexp(I1*mpi*eps/180); t = -2*mpi*I1*x
    m = 0
    for w in contour_ws:
        s = w/(I1*t); v = abs(H(s, a, x, tilde))*mexp(kap*abs(s)); m = max(m, v)
    return float(m)
def bentL(rc=2.0, a1=87, a2=73.5, n=50):
    A1, A2 = mpi*a1/180, mpi*a2/180
    return [-rc*k/n*mexp(I1*A1) for k in range(1, n + 1)] + [-rc*mexp(I1*A1) - u*mexp(I1*A2) for u in [mpf(k)/4 for k in range(1, 40)]]
def bentR(eps, g0=86.5, rc=2.0, pR=-20, n=50):
    W = rc*mexp(I1*mpi*(eps - g0)/180)
    return [W*k/n for k in range(1, n + 1)] + [W + u*mexp(I1*mpi*pR/180) for u in [mpf(k)/4 for k in range(1, 40)]]
for (lab, ws, a, eps, kap, tilde) in [('bent-left, eps = 160, a = 1/2, H', bentL(), mpf(1)/2, 160, 0.03, False),
                                      ('bent-right, eps = -15, a = 1/2, H~', bentR(-15), mpf(1)/2, -15, 0.025, True),
                                      ('bent-right, eps = -12, a = 0.54, H~ (psi_R = -20)', bentR(-12), mpf('0.54'), -12, 0.020, True)]:
    v = [sup_on(ws, a, eps, T, kap, tilde) for T in (0.2, 0.1)]
    rep('sup |H(s)| e^{kappa|s|} on the %s, |t| = 0.2, 0.1, bounded uniformly' % lab, v[1] < 2*v[0] + 1 and v[1] < 20, '%.4f, %.4f' % tuple(v))
a_132 = [i/1000 for i in range(1, 1000) if argx[i] < -132]
rep('section 6 item 2: arg xi_ker(a) < -132 deg holds only for a <= %.3f, not on all of (0, 0.05) (arg xi_ker(0.05) = %.2f deg)' % (max(a_132), argx[50]), max(a_132) < 0.05)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
