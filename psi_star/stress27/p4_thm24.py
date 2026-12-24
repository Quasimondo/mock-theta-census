# 27, Priority 4: the paper's Theorem 2.4 (thm:even) near a = 0, own code (numpy double for the bulk, mpmath for the left side and the
# closed-form tails). Faddeev's function at real b = X^{-1/2} through Lambda(w) = log Phi_b(w/(2 pi b)) (eq. (Lambda) of the paper):
#   |Re w| <= RS, |Im w| <= pi/2: the integral (Lambda) on the line Im sigma = 1/2 (no pole crossed: poles at sigma = 0, i n, i n X),
#                                  trapezoid rule (the integrand is analytic in |Im sigma - 1/2| < 1/2 and decays exponentially);
#   other Im w (|Re w| <= RS):   the functional equations of Lemma 5.1 (ii): Phi(w + 2 pi i) = Phi(w)/(1 + e^{Xw}) (p^{-1} = 1 for even X)
#                                  and Phi(w + 2 pi i x) = Phi(w)/(1 + e^{w + pi i x});
#   Re w < -RS:                  the residue series Lambda = -(i/2) sum_{n>=1, X not | n} (-1)^n e^{nw} / (n sin(pi n/X)) (closing the
#                                  contour upwards; the double poles at n = mX give O(e^{X Re w}), below 1e-60 here);
#   Re w > RS:                   the inversion relation (inv): Lambda(w) = -t/24 + pi^2/(6t) + w^2/(2t) - Lambda(-w).
# Integrals: I((a-1)/b) over the paper's contour C = C1..C5 (Section 8.1); I(a/b) over the line Im w = eta_1 through w_1 (Section 7);
# J(a/b) over the real line (Proposition 7.1 / sec:J). The half-infinite ends (|Re w| > WL), where 1/Phi = 1 resp. the inversion
# relation with Lambda(-w) = 0 holds to 1e-19, are Gaussian integrals in closed form (erfc).
import sys, time, math
import numpy as np
import mpmath as mp

RS = 4.0; WL = 46.0
GLX, GLW = np.polynomial.legendre.leggauss(20)

class Fad:
    def __init__(s, X):
        s.X = X; s.x = 1.0 / X; s.b = math.sqrt(s.x); s.t = -2j * math.pi * s.x
        h = 0.05; S = 40.0
        sg = np.arange(-S, S + h / 2, h) + 0.5j
        s.sg = sg; s.wq = h / (4 * sg * np.sinh(np.pi * sg) * np.sinh(np.pi * s.x * sg))
        n = np.arange(1, 12); n = n[n % X != 0]
        s.n = n; s.cn = -0.5j * (-1.0) ** n / (n * np.sin(np.pi * n / X))
    def lam_direct(s, w):
        out = np.empty(w.shape, complex)
        for i in range(0, len(w), 1500):
            ww = w[i:i + 1500]
            out[i:i + 1500] = np.exp(-1j * np.outer(ww, s.sg)) @ s.wq
        return out
    def lam_series(s, w):              # Re w < -RS
        return np.exp(np.outer(w, s.n)) @ s.cn
    def mlam(s, w):                    # -Lambda(w) = log(1/Phi(w)), any w
        w = np.asarray(w, complex); out = np.zeros(w.shape, complex)
        L = w.real < -RS; R = w.real > RS; M = ~(L | R)
        if L.any(): out[L] = -s.lam_series(w[L])
        if R.any():
            wr = w[R]; t = s.t
            out[R] = -(-t / 24 + np.pi ** 2 / (6 * t) + wr ** 2 / (2 * t) - s.lam_series(-wr))
        if M.any():
            wm = w[M].copy(); acc = np.zeros(wm.shape, complex)
            up = wm.imag > 1.5 * np.pi
            while up.any():                      # -Lambda(w) = log(1 + e^{Xw}) - Lambda(w - 2 pi i)
                acc[up] += np.log(1 + np.exp(s.X * wm[up])); wm[up] -= 2j * np.pi; up = wm.imag > 1.5 * np.pi
            dn = wm.imag < -1.5 * np.pi
            while dn.any():                      # -Lambda(w) = -log(1 + e^{Xw}) - Lambda(w + 2 pi i)
                acc[dn] -= np.log(1 + np.exp(s.X * wm[dn])); wm[dn] += 2j * np.pi; dn = wm.imag < -1.5 * np.pi
            hi = wm.imag > np.pi / 2
            if hi.any():
                k = np.ceil((wm[hi].imag - np.pi / 2) / (2 * np.pi * s.x)).astype(int); km = k.max()
                j = np.arange(1, km + 1)
                F = np.log(1 + np.exp(wm[hi][:, None] - (2 * j[None, :] - 1) * 1j * np.pi * s.x))
                F[j[None, :] > k[:, None]] = 0
                acc[hi] += F.sum(axis=1); wm[hi] -= 2j * np.pi * s.x * k
            lo = wm.imag < -np.pi / 2
            if lo.any():
                k = np.ceil((-np.pi / 2 - wm[lo].imag) / (2 * np.pi * s.x)).astype(int); km = k.max()
                j = np.arange(1, km + 1)
                F = np.log(1 + np.exp(wm[lo][:, None] + (2 * j[None, :] - 1) * 1j * np.pi * s.x))
                F[j[None, :] > k[:, None]] = 0
                acc[lo] -= F.sum(axis=1); wm[lo] += 2j * np.pi * s.x * k
            out[M] = acc - s.lam_direct(wm)
        return out

def nodes(wfun, dwfun, s0, s1, X):
    """Gauss-Legendre panels along w(s), s from s0 to s1, at most ~2.5 rad of phase (X |w| / 2 pi + X) per panel."""
    pts = [s0]; s = s0; sgn = 1 if s1 > s0 else -1
    while sgn * (s1 - s) > 0:
        w = wfun(s); fr = (X * (abs(w) + 2 * np.pi) / (2 * np.pi) + 2) * abs(dwfun(s))
        h = min(0.25, 2.5 / fr); s = s + sgn * h
        if sgn * (s - s1) > 0: s = s1
        pts.append(s)
    pts = np.array(pts); a = pts[:-1]; b = pts[1:]
    S = (a[:, None] + b[:, None]) / 2 + (b - a)[:, None] / 2 * GLX[None, :]
    Wt = (b - a)[:, None] / 2 * GLW[None, :]
    return S.ravel(), Wt.ravel()

def tail(alpha, beta, gamma, L, side):
    """closed form of int exp(-alpha r^2 + beta r + gamma) dr over (-inf, L] (side -1) or [L, inf) (side +1); mpmath."""
    mp.mp.dps = 30
    al = mp.mpc(alpha); be = mp.mpc(beta); ga = mp.mpc(gamma)
    sa = mp.sqrt(al); c = mp.sqrt(mp.pi) / (2 * sa) * mp.exp(be ** 2 / (4 * al) + ga)
    if side < 0: return complex(c * mp.erfc(sa * (be / (2 * al) - L)))
    return complex(c * mp.erfc(sa * (L - be / (2 * al))))

def integral_path(F, ap, wfun, dwfun, s0, s1, Jkernel=False):
    X = F.X; S, Wt = nodes(wfun, dwfun, s0, s1, X)
    w = np.array([wfun(s) for s in S]) if not hasattr(wfun, "vec") else wfun.vec(S)
    dw = np.array([dwfun(s) for s in S]) if not hasattr(dwfun, "vec") else dwfun.vec(S)
    Q = -w ** 2 / 2 - 2j * np.pi * ap * w
    ex = Q / F.t + F.mlam(w)
    if Jkernel: ex = ex - np.logaddexp(0, X * w) if False else ex - np.log1p(np.exp(np.minimum(X * w.real, 700) + 1j * X * w.imag))
    return np.sum(np.exp(ex) * dw * Wt) / (2 * np.pi * F.b), len(S)

class lin:
    def __init__(s, c, d): s.c = c; s.d = d
    def __call__(s, u): return s.c + s.d * u
    def vec(s, u): return s.c + s.d * u
class const:
    def __init__(s, d): s.d = d
    def __call__(s, u): return s.d
    def vec(s, u): return np.full(u.shape, s.d, complex)

def rhs(a, X, verbose=False):
    F = Fad(X); t = F.t; x = F.x
    # W, w0, w1
    z = complex(mp.expjpi(2 * mp.mpf(a)))
    W = (-1 + np.sqrt(1 + 4 / z)) / 2
    if W.imag < 0: W = -1 - W
    W1 = -1 - W; w0 = np.log(W); w1 = np.log(W1); r0 = w0.real; eta1 = w1.imag
    al = 1j * X / (4 * np.pi)            # Q/t = -(iX/4pi) w^2 + ...
    # ---- J(a/b) on the real line ----
    ap = a
    Jb, n1 = integral_path(F, ap, lin(0, 1), const(1), -WL, 1.5, Jkernel=True)
    # left tail: integrand exp(Q/t), Q/t = -al r^2 + a X r
    Jt = tail(al, a * X, 0, -WL, -1) / (2 * np.pi * F.b)
    J = Jb + Jt
    # ---- I((a-1)/b) on C ----
    ap = a - 1; I0 = 0; nn = 0
    # C1: w = r + 2 pi i, r from -WL to 0 (and the tail r < -WL with 1/Phi = 1 + O(X e^{-WL}))
    v, k = integral_path(F, ap, lin(2j * np.pi, 1), const(1), -WL, 0.0); I0 += v; nn += k
    # Q(r + 2 pi i)/t = -al r^2 + beta r + gamma
    c2 = 2j * np.pi
    beta = (-2 * c2 / 2 - 2j * np.pi * ap) / t; gamma = (-(c2 ** 2) / 2 - 2j * np.pi * ap * c2) / t
    I0 += tail(al, beta, gamma, -WL, -1) / (2 * np.pi * F.b)
    # C2: w = i eta, eta from 2 pi to pi
    v, k = integral_path(F, ap, lin(0, 1j), const(1j), 2 * np.pi, np.pi); I0 += v; nn += k
    # C3: w = r + i pi, r from 0 to r0
    v, k = integral_path(F, ap, lin(1j * np.pi, 1), const(1), 0.0, r0); I0 += v; nn += k
    # C4: w = r0 + i eta, eta from pi to 0
    v, k = integral_path(F, ap, lin(r0, 1j), const(1j), np.pi, 0.0); I0 += v; nn += k
    # C5: w = r, r from r0 to infinity (decay e^{-eta* r X/2pi}, eta* = 2 pi (1-a))
    Rend = r0 + 60.0 / ((1 - a) * X) + 1.0
    v, k = integral_path(F, ap, lin(0, 1), const(1), r0, max(Rend, RS + 1)); I0 += v; nn += k
    Igrow = I0
    # ---- I(a/b) on the line Im w = eta1 ----
    ap = a; c1 = 1j * eta1
    v, k = integral_path(F, ap, lin(c1, 1), const(1), -WL, WL); Id = v; nn += k
    beta = (-c1 - 2j * np.pi * ap) / t; gamma = (-(c1 ** 2) / 2 - 2j * np.pi * ap * c1) / t
    Id += tail(al, beta, gamma, -WL, -1) / (2 * np.pi * F.b)
    # right: exp(Q/t + t/24 - pi^2/(6t) - w^2/(2t)) = exp((-w^2 - 2 pi i a w)/t + t/24 - pi^2/(6t))
    al2 = 1j * X / (2 * np.pi)
    beta2 = (-2 * c1 - 2j * np.pi * ap) / t; gamma2 = (-(c1 ** 2) - 2j * np.pi * ap * c1) / t + t / 24 - np.pi ** 2 / (6 * t)
    Id += tail(al2, beta2, gamma2, WL, +1) / (2 * np.pi * F.b)
    P = np.exp(np.pi ** 2 / (12 * t) + t / 6) / (np.sqrt(2) * F.b)
    zX = np.exp(2j * np.pi * a * X)
    R = 1j * P * np.exp(-1j * np.pi * a) * (J - Igrow + zX * Id)
    parts = dict(PJ=1j * P * np.exp(-1j * np.pi * a) * J, PIg=-1j * P * np.exp(-1j * np.pi * a) * Igrow,
                 PId=1j * P * np.exp(-1j * np.pi * a) * zX * Id, nodes=nn + n1)
    return R, parts

def lhs(a, X):
    with mp.workdps(int(X * 1.0149 / (2 * math.pi) / 2.3) + 40):
        z = mp.expjpi(2 * mp.mpf(a)); q = mp.expjpi(mp.mpf(2) / X); s = 0; po = mp.mpf(1)
        for n in range(X // 2):
            s += z ** n * q ** (n * (n + 1) // 2) * po; po *= (1 + q ** (n + 1))
        return complex(s)

if __name__ == "__main__":
    cases = [(0.3, 20), (0.3, 50), (0.1, 100)] if "validate" in sys.argv else \
            [(a, X) for a in (0.002, 0.005, 0.01) for X in (50, 100, 200, 400, 800, 1600)]
    for (a, X) in cases:
        t0 = time.time()
        L = lhs(a, X); R, parts = rhs(a, X)
        print("a = %.3f  X = %4d: LHS = %s  RHS = %s  |LHS - RHS|/|LHS| = %.2e;  |P J| = %.3g, |P I((a-1)/b)| = %.3g, |P z^X I(a/b)| = %.3g; %d nodes, %.0f s" % (
            a, X, "%.10g%+.10gi" % (L.real, L.imag), "%.10g%+.10gi" % (R.real, R.imag), abs(L - R) / abs(L), abs(parts["PJ"]), abs(parts["PIg"]), abs(parts["PId"]),
            parts["nodes"], time.time() - t0), flush=True)
