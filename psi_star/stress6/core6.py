"""Round 6 core: the theta pairs of v38/v51/v52 typed in from v38 §2 (characters), their series with the S-law used
near the cusp, the period integrals by quadrature with the path and root chosen explicitly, and access to my own kernel
integrals of round 4 (psi_star/stress4/core4.py). Nothing from psi_star/v38, v51-v56."""
import os
import sys
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress4"))
import core4 as c4          # noqa: E402  (round-4 kernel and state integrals, own code)
import t28                  # noqa: E402  (round-4 N from the series, from kernel integrals, from Mordell integrals)

I = mp.mpc(0, 1)
PI = mp.pi


# ------------------------------------------------------------------ characters (v38 §2)
def chiA(n):
    m = n % 60
    return 1 if m in (1, 11, 19, 29) else -1 if m in (31, 41, 49, 59) else 0


def chiB(n):
    m = n % 60
    return 1 if m in (7, 13, 17, 23) else -1 if m in (37, 43, 47, 53) else 0


def _odd120(plus, minus):
    def ch(n):
        m = n % 120
        if m in plus:
            return 1
        if m in minus:
            return -1
        if (120 - m) in plus:
            return -1
        if (120 - m) in minus:
            return 1
        return 0
    return ch


chi1 = _odd120({1, 59}, {11, 19, 29, 31, 41, 49})
chi7 = _odd120({7, 17, 23, 37, 43, 53}, {13, 47})


def Smat():
    s1, s2 = mp.sin(PI / 5), mp.sin(2 * PI / 5)
    return (2 / mp.sqrt(5)) * mp.matrix([[s2, s1], [s1, -s2]])


J0 = mp.matrix([[0, -1], [1, 0]])


def kappa():
    return mp.exp(-PI * I / 4) / (2 * mp.sqrt(120))


def ctau(tau):
    return mp.exp(PI * I / 4) * mp.power(tau, -mp.mpf(1) / 2)


def c0x(x):
    return mp.exp(PI * I / 4) / mp.sqrt(2 * x)


# ------------------------------------------------------------------ theta series
_TAB = {}


def _table(kind):
    if kind not in _TAB:
        if kind == "hat":
            _TAB[kind] = [(n, chi1(n), -chi7(n)) for n in range(1, 200000) if chi1(n) or chi7(n)]
        else:
            _TAB[kind] = [(n, chiA(n), -chiB(n)) for n in range(1, 200000) if chiA(n) or chiB(n)]
    return _TAB[kind]


def _wsum(kind, z, weight, sign):
    """sum n^weight chi(n) e^{sign pi i n^2 z/120}, as a 2-vector, until the terms are 10^-(dps+10) of the largest"""
    s0 = s1 = mp.mpc(0)
    mx = mp.mpf(0)
    tol = mp.mpf(10) ** (-(mp.mp.dps + 10))
    for n, a, b in _table(kind):
        ex = mp.exp(sign * PI * I * n * n * z / 120)
        f = ex * (n if weight else 1)
        s0 += a * f
        s1 += b * f
        af = abs(f)
        mx = max(mx, af)
        if n > 60 and af < tol * mx:
            return mp.matrix([s0, s1])
    raise RuntimeError("theta series did not converge (Im z too small)")


def ghat_series(z):
    return _wsum("hat", z, 1, 1)


def ghat(z):
    """g-hat(z) = sum n chi-hat(n) e^{pi i n^2 z/120}, Im z > 0; for |z| < 1 through Lemma P1 (ii) (checked separately):
    g(z) = -(i/z)^{3/2} S g(-1/z)"""
    z = mp.mpc(z)
    if abs(z) >= 1:
        return ghat_series(z)
    return -mp.power(I / z, mp.mpf(3) / 2) * Smat() * ghat_series(-1 / z)


def gAB_series(z):
    return _wsum("AB", z, 1, 1)


def gAB(z):
    """g^{AB}; for |z| < 2 through Lemma P4 (checked separately): g(z) = (-iz/2)^{-3/2} S J0 g(-4/z)"""
    z = mp.mpc(z)
    if abs(z) >= 2:
        return gAB_series(z)
    return mp.power(-I * z / 2, -mp.mpf(3) / 2) * Smat() * J0 * gAB_series(-4 / z)


def Thetahat(tau):
    """(Theta_1, -Theta_7)(tau), Im tau < 0"""
    return _wsum("hat", tau, 0, -1)


def ThetaAB(tau):
    """(Theta_A, -Theta_B)(tau), Im tau < 0"""
    return _wsum("AB", tau, 0, -1)


# ------------------------------------------------------------------ period integrals
def P_up(tau):
    """P(tau) = kappa int_0^{i inf} g-hat(z) (z + tau)^{-1/2} dz along the imaginary axis (valid for Im tau >= 0 and, by the
    principal root on the path, for tau not on (-inf, 0] when -tau is not on the positive imaginary axis... used for Im tau > 0)"""
    f = lambda y: ghat(I * y) * mp.power(I * y + tau, -mp.mpf(1) / 2) * I
    v0 = mp.quad(lambda y: f(y)[0], [0, 0.25, 1, 4, 16, mp.inf])
    v1 = mp.quad(lambda y: f(y)[1], [0, 0.25, 1, 4, 16, mp.inf])
    return kappa() * mp.matrix([v0, v1])


def P_ray(tau, theta):
    """the same along the ray e^{i theta}[0, inf) (must pass to the right of -tau: theta < arg(-tau) when Im tau < 0)"""
    u = mp.exp(I * theta)
    f = lambda s: ghat(s * u) * mp.power(s * u + tau, -mp.mpf(1) / 2) * u
    pts = [0, 0.25, 1, 4, 16, mp.inf]
    return kappa() * mp.matrix([mp.quad(lambda s: f(s)[0], pts), mp.quad(lambda s: f(s)[1], pts)])


def P_below_P3(tau):
    """for Im tau < 0, Lemma P3 (ii): P = 1/2 [Theta-hat(tau) - c(tau) S Theta-hat(-1/tau)]"""
    return (Thetahat(tau) - ctau(tau) * Smat() * Thetahat(-1 / tau)) / 2


def mnorm(v):
    return max(abs(x) for x in v)


def P_left_cut(tau):
    """For Im tau < 0, Re tau < 0: own decomposition of the right-passing path into the imaginary axis (root continued
    from the principal root of tau at z = 0; it changes sign where tau + iy crosses the negative real axis, y = -Im tau)
    plus the two banks of the vertical cut from -tau, C = int_{-tau}^{-tau+i inf} g(z) (z+tau)^{-1/2} dz with
    (z+tau)^{1/2} = e^{i pi/4} sqrt(t). Returns (A, C) with A the axis integral; P = kappa (A + s C), s fixed numerically."""
    y0 = -mp.im(tau)

    def fa(y):
        r = mp.power(I * y + tau, -mp.mpf(1) / 2)
        if y > y0:
            r = -r
        return ghat(I * y) * r * I
    pts = sorted(set([mp.mpf(0), y0, mp.mpf(0.25), mp.mpf(1), mp.mpf(4), mp.mpf(16)])) + [mp.inf]
    A = mp.matrix([mp.quad(lambda y: fa(y)[0], pts), mp.quad(lambda y: fa(y)[1], pts)])
    w = -tau

    def fc(t):
        return ghat(w + I * t) * (mp.exp(-PI * I / 4) / mp.sqrt(t)) * I
    cp = [0, 0.05, 0.25, 1, 4, 16, mp.inf]
    C = mp.matrix([mp.quad(lambda t: fc(t)[0], cp), mp.quad(lambda t: fc(t)[1], cp)])
    return A, C


def Phit(tau):
    return t28.Phit(tau)


def R_shadow(tau):
    """R(tau) = kappa int_{-conj tau}^{i inf} g(z)(z+tau)^{-1/2} dz, z = -conj(tau) + it, z + tau = i(2 Im tau + t)"""
    w = -mp.conj(tau)
    h = 2 * mp.im(tau)
    f = lambda t: ghat(w + I * t) * mp.power(I * (h + t), -mp.mpf(1) / 2) * I
    pts = [0, 0.25, 1, 4, 16, mp.inf]
    return kappa() * mp.matrix([mp.quad(lambda t: f(t)[0], pts), mp.quad(lambda t: f(t)[1], pts)])


def Hhat(tau):
    return Phit(tau) - R_shadow(tau)


def Y_seg(tp):
    """Y(tau') = int_0^{-tau'} g^{AB}(z)(z+tau')^{-1/2} dz on the straight segment, z = -lambda tau', principal root"""
    f = lambda lam: gAB(-lam * tp) * mp.power((1 - lam) * tp, -mp.mpf(1) / 2) * (-tp)
    pts = [0, 0.1, 0.5, 0.9, 1]
    return mp.matrix([mp.quad(lambda l: f(l)[0], pts), mp.quad(lambda l: f(l)[1], pts)])


def E_vert(tp):
    w = -tp
    f = lambda s: gAB(w + I * s) * (mp.exp(-PI * I / 4) / mp.sqrt(s)) * I
    pts = [0, 0.05, 0.25, 1, 4, 16, mp.inf]
    return mp.matrix([mp.quad(lambda s: f(s)[0], pts), mp.quad(lambda s: f(s)[1], pts)])


def Pi_rho(tp):
    """int_0^{i inf} g^{AB}(z) rho(z + tau') dz, rho = branch with 0 < arg < 2pi (Re tau' < 0)"""
    def rho(w):
        r = mp.power(w, -mp.mpf(1) / 2)
        return r if mp.im(w) >= 0 else -r
    f = lambda y: gAB(I * y) * rho(I * y + tp) * I
    pts = sorted(set([mp.mpf(0), max(mp.mpf(0), -mp.im(tp)), mp.mpf(0.25), mp.mpf(1), mp.mpf(4), mp.mpf(16)])) + [mp.inf]
    return mp.matrix([mp.quad(lambda y: f(y)[0], pts), mp.quad(lambda y: f(y)[1], pts)])


def Pi_up(tp):
    f = lambda y: gAB(I * y) * mp.power(I * y + tp, -mp.mpf(1) / 2) * I
    pts = [0, 0.25, 1, 4, 16, mp.inf]
    return mp.matrix([mp.quad(lambda y: f(y)[0], pts), mp.quad(lambda y: f(y)[1], pts)])


def axis_flip(gfun, tp):
    """int_0^{i inf} g(iy) r(y) i dy with r the root continued from the principal root of tp at y = 0
    (for Im tp < 0, Re tp < 0 it changes sign at y = -Im tp)"""
    y0 = -mp.im(tp)
    flip = mp.im(tp) < 0 and mp.re(tp) < 0

    def f(y):
        r = mp.power(I * y + tp, -mp.mpf(1) / 2)
        if flip and y > y0:
            r = -r
        return gfun(I * y) * r * I
    pts = [mp.mpf(0), mp.mpf(0.25), mp.mpf(1), mp.mpf(4), mp.mpf(16)]
    if y0 > 0:
        pts = sorted(set(pts + [y0, y0 * 0.5, y0 * 2]))
    pts = pts + [mp.inf]
    return mp.matrix([mp.quad(lambda y: f(y)[0], pts), mp.quad(lambda y: f(y)[1], pts)])


def cut_termwise(thetafun, tp):
    """int_{-tp}^{-tp+i inf} g(z)(z+tp)^{-1/2} dz termwise = e^{i pi/4} sqrt(120) Theta(tp) (Gamma(1/2) integral)"""
    return mp.exp(PI * I / 4) * mp.sqrt(120) * thetafun(tp)


def Pi_any(which, tp):
    """the period integral int_0^{i inf} g(z)(z+tp)^{-1/2}dz along a path passing to the right of -tp, principal root on the path,
    tp anywhere off (-inf, 0]. which = 'hat' (g-hat) or 'AB' (g^{AB}). Own decomposition: axis (root continued) + 2 x cut."""
    gfun, thf = (ghat, Thetahat) if which == "hat" else (gAB, ThetaAB)
    A = axis_flip(gfun, tp)
    if mp.im(tp) < 0 and mp.re(tp) < 0:
        return A + 2 * cut_termwise(thf, tp)
    return A


def Y_seg_n(tp, nsub):
    """Y on the straight segment, split into nsub equal pieces (to resolve the oscillation of g^{AB} near the real axis)"""
    f = lambda lam: gAB(-lam * tp) * mp.power((1 - lam) * tp, -mp.mpf(1) / 2) * (-tp)
    pts = [mp.mpf(k) / nsub for k in range(nsub + 1)]
    return mp.matrix([mp.quad(lambda l: f(l)[0], pts), mp.quad(lambda l: f(l)[1], pts)])
