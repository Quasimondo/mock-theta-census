"""Independent check of addendum v291 (Gemini Neon) by Claude Opus 5.5, 28 Dec 2026.

Own code throughout, except the exact alpha_j, which come from the checked v214 engine
(psi_star/v214/large_orders.py) and are validated here by Parts 2 and 3 (Borel sums against q-series).
The tests aim at the conclusions, not at a replay of the author's computations:

  1  Proposition K' dictionary: E2 = A(P), O2 = i p^(1/2) C(P), O0 = i P^(3/4) B(P), E0 E2 - O0 O2 = 1.
  2  Theorem 340 (1) on Re tau > 0: own [N/N] Pade-Borel sums S1, S2 along psi in (0, pi) and (-pi, 0)
     against Jt0, Jt2 and J0, J2 built from the q-series G(+-1; q) and the dual series.
  3  Lemma P415 (3) + Theorem 340 (1) beyond Re tau = 0: S1^psi(tau), S2^psi(tau) at arg tau = 120..230 deg
     (psi in (0, pi)) against J2(e^{-i pi} tau), J0(e^{-i pi} tau) from q-series (the half-turn involution).
  4  Theorem 340 (2): the jumps across R_{>0} and R_{<0}, as differences of Borel sums along +-45 deg and
     +-135 deg, against 2i P^(3/4) B(P) G(-1; e^-r) and 2i p^(1/2) C(P) O(e^-r).
  5  Theorem 340 (3): poles of the Pade approximant of B1 (only on the real axis, outside (-2pi^2/5, 8pi^2/5)).
  6  Theorem 340 (4): large orders of alpha_j with BOTH endpoint singularities (residue 1/pi at -2pi^2/5
     and at +8pi^2/5), for several truncations K.
  7  Lemma P416 (1): the descent inequality h >= kappa min(lambda^2, |lambda|) on all 10 patches, by dense
     sampling in lambda (to |lambda| = 200) and phi (not interval arithmetic; the author certifies in Arb).

Usage: python check_v291_opus.py [part numbers ...]   (default: all)
"""
import sys, os, time
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'v214'))

PI = mp.pi
RESULTS = []
def report(name, ok, extra=''):
    RESULTS.append(ok)
    print(('PASS ' if ok else 'FAIL ') + name + ('  ' + extra if extra else ''), flush=True)

# ---------------------------------------------------------------- q-series
def qpoch(a, q, n):
    r = mp.mpf(1)
    for k in range(n): r *= (1 - a*q**k)
    return r

def G(s, q, tol):
    """G(s; q) = sum_m s^m q^{m(m+1)/2} / (q^2; q^2)_m"""
    tot = mp.mpc(0); den = mp.mpf(1); m = 0
    while True:
        if m > 0: den *= (1 - q**(2*m))
        t = s**m * q**(m*(m+1)//2) / den
        tot += t
        if m > 5 and abs(t) < tol*abs(tot): return tot
        m += 1
        if m > 20000: raise RuntimeError('G did not converge')

def dual(tau, tol):
    """E0, E2, O0, O2 from their definitions (sums over n with i^n), p = exp(-pi^2/tau), P = p^2."""
    hp = mp.exp(-PI**2/(2*tau))          # p^(1/2), principal
    P = hp**4
    E0 = E2 = O0 = O2 = mp.mpc(0); den = mp.mpf(1); n = 0
    while True:
        if n > 0: den *= (1 - P**n)
        t2 = mp.mpc(0, 1)**n * hp**(n*n) / den           # i^n p^{n^2/2}/(P;P)_n
        t0 = mp.mpc(0, 1)**n * hp**(n*(n+2)) / den       # i^n p^{n(n+2)/2}/(P;P)_n
        if n % 2 == 0: E2 += t2; E0 += t0
        else: O2 += t2; O0 += t0
        if n > 3 and abs(t2) + abs(t0) < tol: break
        n += 1
    return E0, E2, O0, O2, hp, P

def ABC(P, tol):
    A = B = C = mp.mpc(0); k = 0
    while True:
        a = (-1)**k * P**(k*k) / qpoch(P, P, 2*k)
        b = (-1)**k * P**(k*(k+2)) / qpoch(P, P, 2*k+1)
        c = (-1)**k * P**(k*(k+1)) / qpoch(P, P, 2*k+1)
        A += a; B += b; C += c
        if k > 2 and abs(a) + abs(b) + abs(c) < tol: return A, B, C
        k += 1

def Js(tau, tol):
    """J0, J2, Jt0, Jt2 on Re tau > 0 from Proposition K'."""
    q = mp.exp(-tau)
    g1, gm = G(1, q, tol), G(-1, q, tol)
    E0, E2, O0, O2, hp, P = dual(tau, tol)
    return dict(J0=E0*g1 - O0*gm, J2=E2*gm - O2*g1, Jt0=E0*g1 + O0*gm, Jt2=E2*gm + O2*g1,
                G1=g1, Gm=gm, E0=E0, E2=E2, O0=O0, O2=O2, hp=hp, P=P)

# ---------------------------------------------------------------- Borel side
LAM0 = None; A0 = None
def setup_consts():
    global LAM0, A0
    LAM0 = mp.sqrt(2/mp.sqrt(5)); A0 = PI**2/20

def alphas(N):
    from large_orders import engine
    raw = engine(+1, N)
    y = (mp.sqrt(5) - 1)/2
    return [mp.mpf(2)**j * (mp.mpf(u.numerator)/u.denominator + y*mp.mpf(v.numerator)/v.denominator)
            for j, (u, v) in enumerate(raw)]

class Borel:
    """[M/M] Pade approximant of B1(xi) = sum_{j>=1} alpha_j xi^{j-1}/(j-1)!; B2(xi) = -B1(-xi)."""
    def __init__(self, al, M):
        c = [al[j]/mp.factorial(j-1) for j in range(1, 2*M+2)]
        self.p, self.q = mp.pade(c, M, M)
    def B1(self, xi): return mp.polyval(self.p[::-1], xi)/mp.polyval(self.q[::-1], xi)
    def B2(self, xi): return -self.B1(-xi)
    def S(self, k, tau, psi):
        """S_k^{B,psi}(tau): Laplace integral along xi = t e^{i psi}; needs Re(e^{i psi}/tau) > 0."""
        e = mp.expj(psi)
        assert mp.re(e/tau) > 0
        Bk = self.B1 if k == 1 else self.B2
        f = lambda t: mp.exp(-t*e/tau)*Bk(t*e)*e
        scale = 1/mp.re(e/tau)
        I = mp.quad(f, [0, scale, 4*scale, 15*scale, 60*scale, mp.inf])
        return LAM0*mp.exp((A0 if k == 1 else -A0)/tau)*(1 + I)

def rel(a, b): return abs(a - b)/abs(b)

# ---------------------------------------------------------------- parts
def part1():
    mp.mp.dps = 40; tol = mp.mpf(10)**-45
    worst = 0
    for tau in [mp.mpc(0.4, 0), mp.mpc(0.5, 0.3), mp.mpc(0.6, -0.5), mp.mpc(1.2, 0.9), mp.mpc(2.0, -1.5)]:
        E0, E2, O0, O2, hp, P = dual(tau, tol)
        A, B, C = ABC(P, tol)
        P34 = hp**3                                   # P^{3/4} = p^{3/2}
        errs = [abs(E2 - A), abs(O2 - 1j*hp*C), abs(O0 - 1j*P34*B), abs(E0*E2 - O0*O2 - 1)]
        worst = max(worst, max(errs))
    report('1  Prop K\' dictionary E2 = A(P), O2 = i p^(1/2) C(P), O0 = i P^(3/4) B(P), det = 1', worst < 1e-35,
           'max err %s (5 points, |tau| up to 2.5)' % mp.nstr(worst, 3))

def make_borel(N=82, M=40, dps=120):
    mp.mp.dps = dps; setup_consts()
    al = alphas(N)
    return al, Borel(al, M)

def part2():
    al, Bo = make_borel()
    mp.mp.dps = 40; tol = mp.mpf(10)**-45
    worst = 0; rows = []
    for r in [mp.mpf('0.3'), mp.mpf('0.5')]:
        for phi in [-60, -30, 30, 60]:
            tau = r*mp.expj(phi*PI/180); J = Js(tau, tol)
            for psi in ([20, 60, 110] if phi > 0 else [-20, -60, -110]):
                if mp.re(mp.expj(psi*PI/180)/tau) <= 0: continue
                ps = psi*PI/180
                s1, s2 = Bo.S(1, tau, ps), Bo.S(2, tau, ps)
                e1 = rel(s1, J['Jt0'] if phi > 0 else J['J0']); e2 = rel(s2, J['Jt2'] if phi > 0 else J['J2'])
                worst = max(worst, e1, e2); rows.append((float(r), phi, psi, e1, e2))
    report('2  Thm 340 (1), Re tau > 0: S1^psi = Jt0 / J0, S2^psi = Jt2 / J2 (psi on the correct side)',
           worst < 1e-12, 'max rel err %s over %d (tau, psi)' % (mp.nstr(worst, 3), len(rows)))
    # control: the WRONG side must fail by the size of the jump
    tau = mp.mpf('0.5')*mp.expj(30*PI/180); J = Js(tau, tol)
    wrong = rel(Bo.S(1, tau, -20*PI/180), J['Jt0'])
    jump = abs(2*J['O0']*J['Gm'])/abs(J['Jt0'])
    print('     control: S1 along the wrong side (psi = -20 deg) against Jt0 at tau = 0.5 e^{30 deg i}: rel diff %s, '
          'predicted |2 O0 G(-1)|/|Jt0| = %s (the jump; far above the accuracy of the right side)' % (mp.nstr(wrong, 3), mp.nstr(jump, 3)))
    # O(e^-tau) itself vs Theorem 341 (1), (2)
    w341 = 0
    for phi in [-50, 50]:
        tau = mp.mpf('0.45')*mp.expj(phi*PI/180); J = Js(tau, tol); ps = (40 if phi > 0 else -40)*PI/180
        s1, s2 = Bo.S(1, tau, ps), Bo.S(2, tau, ps)
        A, B, C = ABC(J['P'], tol); sg = -1 if phi > 0 else 1
        w341 = max(w341, rel(A*s1 + sg*1j*J['hp']**3*B*s2, J['G1']), rel(sg*1j*J['hp']*C*s1 + J['E0']*s2, J['Gm']))
    report('2b Thm 341 (1), (2): O(e^-tau), G(-1; e^-tau) as dual-factor combinations of Borel sums', w341 < 1e-12,
           'max rel err %s at arg tau = +-50 deg' % mp.nstr(w341, 3))

def part3():
    al, Bo = make_borel()
    mp.mp.dps = 40; tol = mp.mpf(10)**-45
    worst = 0; out = []
    for r in [mp.mpf('0.35'), mp.mpf('0.5')]:
        for phi in [100, 120, 150, 170, 180, 190, 210, 230]:
            tau = r*mp.expj(phi*PI/180)
            rr = tau*mp.expj(-PI)                 # e^{-i pi} tau, Re > 0
            J = Js(rr, tol)
            psi = min(max(phi - 45, 15), 165)*PI/180
            s1, s2 = Bo.S(1, tau, psi), Bo.S(2, tau, psi)
            e1, e2 = rel(s1, J['J2']), rel(s2, J['J0'])
            worst = max(worst, e1, e2); out.append('%g:%s/%s' % (phi, mp.nstr(e1, 2), mp.nstr(e2, 2)))
    near = max(float(x.split(':')[1].split('/')[0]) for x in out if float(x.split(':')[0]) <= 190)
    report('3  Lemma P415 (3) through Borel sums: Jt0(tau) = J2(e^{-i pi} tau), Jt2(tau) = J0(e^{-i pi} tau), '
           'arg tau = 100..230 deg', near < 1e-15 and worst < 1e-8,
           'max rel err %s for arg <= 190 deg, %s overall (beyond 190 deg the error is that of the [40/40] Pade-Borel sum: '
           'independent of the ray, it decreases with the Pade order; see the README of this check)' % (mp.nstr(near, 3), mp.nstr(worst, 3)))
    print('     per angle (r = 0.5 row last): ' + ' '.join(out[-8:]))

def part4():
    al, Bo = make_borel()
    mp.mp.dps = 40; tol = mp.mpf(10)**-45
    wp = wn = 0; lines = []
    for r in [mp.mpf('0.4'), mp.mpf('0.7'), mp.mpf('1.0')]:
        J = Js(r, tol); A, B, C = ABC(J['P'], tol)
        # positive axis
        d1 = Bo.S(1, r, PI/4) - Bo.S(1, r, -PI/4); pred1 = 2j*J['hp']**3*B*J['Gm']
        d2 = Bo.S(2, r, PI/4) - Bo.S(2, r, -PI/4); pred2 = 2j*J['hp']*C*J['G1']
        # negative axis: S(-r) along +-135 deg
        t = -r
        n1 = Bo.S(1, t, -3*PI/4) - Bo.S(1, t, 3*PI/4)          # J0(-r) - Jt0(-r)
        n2 = Bo.S(2, t, -3*PI/4) - Bo.S(2, t, 3*PI/4)
        e = [rel(d1, pred1), rel(d2, pred2), rel(n1, pred2), rel(n2, pred1)]
        wp = max(wp, e[0], e[1]); wn = max(wn, e[2], e[3])
        lines.append('r=%s: |jump S1 at R+|/|S1| = %s, rel errs %s' % (mp.nstr(r, 2), mp.nstr(abs(d1)/abs(Bo.S(1, r, PI/4)), 3),
                     ' '.join(mp.nstr(x, 2) for x in e)))
    report('4  Thm 340 (2): jumps across R>0 (2i P^(3/4) B G(-1), 2i p^(1/2) C O) as Borel-sum differences', wp < 1e-8,
           'max rel err %s' % mp.nstr(wp, 3))
    report('4b Thm 340 (2): jumps across R<0 (swapped: S1 jump = 2i p^(1/2) C O(e^-r), S2 jump = 2i P^(3/4) B G(-1))',
           wn < 1e-8, 'max rel err %s' % mp.nstr(wn, 3))
    for l in lines: print('     ' + l)

def part5():
    al, Bo = make_borel()
    roots = mp.polyroots(Bo.q[::-1], maxsteps=400, extraprec=600)
    Sm, Sp = -2*PI**2/5, 8*PI**2/5
    offaxis = []; inside = []; real_neg = []; real_pos = []
    for z in roots:
        # residue size of the pole (Froissart doublets have tiny residues)
        res = abs(mp.polyval(Bo.p[::-1], z)/mp.diff(lambda x: mp.polyval(Bo.q[::-1], x), z))
        if abs(mp.im(z)) > 1e-6*max(1, abs(z)):
            offaxis.append((z, res))
        elif Sm + 1e-6 < mp.re(z) < Sp - 1e-6: inside.append((z, res))
        elif mp.re(z) <= Sm + 1e-6: real_neg.append((mp.re(z), res))
        else: real_pos.append((mp.re(z), res))
    sig_off = [x for x in offaxis if x[1] > 1e-20]
    sig_in = [x for x in inside if x[1] > 1e-20]
    strip = [x for x in offaxis + inside if Sm < mp.re(x[0]) < Sp]
    report('5  Pade poles of B1: none in the strip -2pi^2/5 < Re xi < 8pi^2/5 (Thm 340 (3)); off-axis poles only beyond the endpoints',
           not strip,
           '%d poles: %d on (-inf, -2pi^2/5], %d on [8pi^2/5, inf), %d off-axis (max residue %s), %d inside' % (
               len(roots), len(real_neg), len(real_pos), len(offaxis),
               mp.nstr(max([x[1] for x in offaxis], default=0), 2), len(inside)))
    print('     nearest poles: negative side %s, positive side %s (expected -2pi^2/5 = %s, 8pi^2/5 = %s)' % (
        mp.nstr(max(x[0] for x in real_neg), 8) if real_neg else '-', mp.nstr(min(x[0] for x in real_pos), 8) if real_pos else '-',
        mp.nstr(Sm, 8), mp.nstr(Sp, 8)))
    for z, res in offaxis: print('     off-axis pole %s (|xi| = %s), residue %s' % (mp.nstr(z, 6), mp.nstr(abs(z), 4), mp.nstr(res, 3)))

def part6():
    mp.mp.dps = 120; setup_consts()
    al = alphas(82)
    a = 2*PI**2/5
    def pred(j, K, both):
        s = sum(al[k]*mp.gamma(j - k)*a**(k - j) for k in range(min(K, j))) * (-1)**j
        if both: s += sum((-1)**k*al[k]*mp.gamma(j - k)*(4*a)**(k - j) for k in range(min(K, j)))
        return s/PI
    rows = []
    for K in [1, 5, 20, 40]:
        e1 = rel(pred(80, K, False), al[80]); e2 = rel(pred(80, K, True), al[80])
        rows.append((K, e1, e2))
    for K, e1, e2 in rows:
        print('     j = 80, K = %2d: rel err with the S- series only %s; with S- and S+ %s' % (K, mp.nstr(e1, 3), mp.nstr(e2, 3)))
    report('6  Thm 340 (4): alpha_j = (1/pi) sum (-1)^k alpha_k Gamma(j-k)/(-2pi^2/5)^{j-k} + O(.), with M86 kappa = 1/pi',
           rows[0][1] < 0.05 and rows[2][1] < 1e-20, 'j = 80: K = 1 %s, K = 20 %s' % (mp.nstr(rows[0][1], 3), mp.nstr(rows[2][1], 3)))
    # The singularity at +8pi^2/5 is invisible in the large orders (relative size 4^-j against the remainder of the
    # S- series), so it is tested locally on the Pade approximant: pi*B1 minus the claimed singular part must stay bounded.
    Bo = Borel(al, 40); a1 = al[1]; Sm, Sp = -a, 4*a
    vm = [mp.re(PI*Bo.B1(Sm + e) - (-1/e + a1*mp.log(e))) for e in (mp.mpf('0.8'), mp.mpf('0.4'), mp.mpf('0.2'), mp.mpf('0.1'))]
    vp = [mp.re(PI*Bo.B1(Sp - e) - (1/e + a1*mp.log(e))) for e in (mp.mpf('0.8'), mp.mpf('0.4'), mp.mpf('0.2'), mp.mpf('0.1'))]
    print('     pi*B1(S- + eta) + 1/eta - alpha_1 log eta at eta = .8, .4, .2, .1: ' + ' '.join(mp.nstr(v, 5) for v in vm))
    print('     pi*B1(S+ - eta) - 1/eta - alpha_1 log eta at eta = .8, .4, .2, .1: ' + ' '.join(mp.nstr(v, 5) for v in vp))
    report('6b Thm 340 (3): both endpoints carry residue 1/pi and log coefficient alpha_1 (remainder bounded, < 0.2)',
           max(abs(v) for v in vm + vp) < 0.2)

def part7():
    import numpy as np
    from scipy.special import spence
    Li2 = lambda w: spence(1 - w)
    phig = (1 + 5**.5)/2; L = np.log(phig); A0_ = np.pi**2/20
    def Lam(u):
        up = Li2(np.exp(1j*u))/2
        dn = (u - np.pi)**2/4 - np.pi**2/12 - Li2(np.exp(-1j*u))/2
        return np.where(u.imag >= 0, up, dn)
    def Phi(k, u): return -(u - (2*np.pi if k == 0 else np.pi))**2/2 + Lam(u)
    uk = {0: 2*np.pi + 1j*L, 2: np.pi - 1j*L}; Ek = {0: A0_, 2: -A0_}
    okS = True
    for k in (0, 2):
        z = np.array([uk[k]]); d = 1e-5
        okS &= abs(Phi(k, z)[0] - Ek[k]) < 1e-12
        okS &= abs((Phi(k, z + d)[0] - Phi(k, z - d)[0])/(2*d)) < 1e-8
    report('7a saddles: Phi_0(u_0) = +pi^2/20, Phi_2(u_2) = -pi^2/20, both stationary', okS)
    T1 = [(12, -5, 45, .05), (35, 45, 100, .10), (60, 100, 145, .10), (80, 145, 166, .08), (87, 166, 176, .05)]
    T2 = [(12, -5, 35, .03), (30, 35, 90, .05), (60, 90, 145, .05), (80, 145, 166, .05), (98, 166, 186, .05)]
    lam = np.concatenate([np.linspace(1e-3, 1, 2000), np.linspace(1, 25, 6000), np.linspace(25, 200, 3500)])
    lam = np.concatenate([lam, -lam])
    allok = True; lines = []
    for k, T in ((0, T1), (2, T2)):
        for th, p1, p2, kap in T:
            e = np.exp(1j*np.radians(th))
            v = (np.exp(-1j*np.radians(th))*uk[k]).imag; margin = min(-v, v + 2*np.pi*np.sin(np.radians(th)))
            f = Ek[k] - Phi(k, uk[k] + lam*e)
            bound = kap*np.minimum(lam**2, np.abs(lam))
            minr = np.inf; cosok = True
            for phi in np.linspace(p1, p2, 61):
                cosok &= np.cos(np.radians(phi - th)) > 0
                h = (np.exp(-1j*np.radians(phi))*f).real
                minr = min(minr, (h/bound).min())
            ok = minr >= 1 and margin > 0.02 and cosok
            allok &= ok; lines.append('k=%d theta=%2d [%4d,%4d]: strip margin %.3f, min h/(kappa min(l^2,|l|)) = %.3f' % (k, th, p1, p2, margin, minr))
    report('7  Lemma P416 (1) by dense sampling (double precision): h >= kappa min(lambda^2,|lambda|) on all 10 patches '
           '(23000 lambda up to |lambda| = 200, 61 phi per patch)', allok)
    for l in lines: print('     ' + l)

if __name__ == '__main__':
    parts = [int(a) for a in sys.argv[1:]] or [1, 2, 3, 4, 5, 6, 7]
    t0 = time.time()
    for p in parts:
        globals()['part%d' % p]()
    print('%s (%d checks) in %.0f s' % ('ALL PASS' if all(RESULTS) else 'SOME FAIL', len(RESULTS), time.time() - t0))
