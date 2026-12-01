"""Round 8 core: the law at the cusp 1 (v72, v73), typed in from the text, own code. Below the axis: Im x < 0,
Q = e^{-2 pi i x}, P = e^{pi i/x}, Q^a = e^{-2 pi i a x}, P^a = e^{pi i a/x}, b = sqrt(x) principal, (ix)^{-1/2} principal.
J, I from my Theorem 37 (stress6b/thm3738.py, tested against quadrature in round 6b) or by direct quadrature along b L*
(quad_line, same file). G, V+-, t, s0, W from stress6b/core.py; N, M of the pair from round 4 (h_block)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
import thm3738 as T     # noqa: E402  (imports stress6b/core.py as core)
from core import *      # noqa: F401,F403,E402

Qp, Pp = T.Qp, T.Pp


def qp(a, q, n=None):
    return poch(a, q, n)


# ---------------------------------------------------------------- Q-side (integer powers of Q only)
def frame(Q):
    """U+ = (h_e, -Q^{3/4} h'_o), U- = (Q^{1/4} h_o, Q h'_e), with all exponents integral:
    h_e = sum_{m even} (-1)^{m/2} Q^{m(m+2)/4}/(Q;Q)_m, Q^{1/4} h_o = sum_{m odd} (-1)^{(m-1)/2} Q^{(m+1)^2/4}/(Q;Q)_m,
    h'_e = sum_{m even} (-1)^{m/2} Q^{m^2/4}/(Q;Q)_m, Q^{3/4} h'_o = sum_{m odd} (-1)^{(m-1)/2} Q^{(m^2+3)/4}/(Q;Q)_m"""
    he = Qho = hpe = Q34hpo = mp.mpc(0)
    den, m = mp.mpc(1), 0
    while True:
        if m % 2 == 0:
            s = (-1) ** (m // 2)
            t1, t2 = s * Q ** (m * (m + 2) // 4) / den, s * Q ** (m * m // 4) / den
            he += t1
            hpe += t2
        else:
            s = (-1) ** ((m - 1) // 2)
            t1, t2 = s * Q ** ((m + 1) ** 2 // 4) / den, s * Q ** ((m * m + 3) // 4) / den
            Qho += t1
            Q34hpo += t2
        if m > 6 and abs(t1) + abs(t2) < tol():
            break
        m += 1
        den *= 1 - Q ** m
    return mp.matrix([he, -Q34hpo]), mp.matrix([Qho, Q * hpe])


def resolve(v, Up, Um):
    """coefficients (v+, v-) of v in the frame (det [U+, U-] = Q, but computed numerically)"""
    d = Up[0] * Um[1] - Up[1] * Um[0]
    return (v[0] * Um[1] - v[1] * Um[0]) / d, (Up[0] * v[1] - Up[1] * v[0]) / d


def taus(Q, nmax):
    """tau_n = sum_{m>n} Q^{m(m+1)/2}/(Q;Q)_m for n = 0..nmax (from the top)"""
    terms, den, m = [], mp.mpc(1), 0
    while True:
        terms.append(Q ** (m * (m + 1) // 2) / den)
        if m > nmax + 5 and abs(terms[-1]) < tol() * 1e-30:
            break
        m += 1
        den *= 1 - Q ** m
    tail = [mp.mpc(0)] * (len(terms) + 1)
    for k in range(len(terms) - 1, -1, -1):
        tail[k] = tail[k + 1] + terms[k]
    return [tail[n + 1] for n in range(nmax + 1)]


def theta4(Q):
    return mp.jtheta(4, 0, Q)


def frakM(Q):
    s, n = mp.mpc(0), 0
    while True:
        t = (-1) ** n * Q ** ((n + 1) ** 2) / (1 - Q ** (2 * n + 1))
        s += t
        if n > 4 and abs(t) < tol():
            break
        n += 1
    return -2 * s / theta4(Q)


def XY(Q):
    """X = s + (-Q;Q) M, Y = -k + (-Q;Q)/2 with the sums of tails of v72 (negative shifts; tau computed directly)"""
    K = 1
    while abs(Q) ** ((K + 1) ** 2) > tol() * 1e-10:
        K += 1
    tt = taus(Q, 2 * K + 3)
    s = -sum((-1) ** k * Q ** (-k * (k + 1)) * tt[2 * k] for k in range(K + 1))
    kk = sum((-1) ** k * Q ** (-(k + 1) ** 2) * tt[2 * k + 1] for k in range(K + 1))
    e = qp(-Q, Q)
    return s + e * frakM(Q), -kk + e / 2


def XY2(Q):
    """the second forms (v73): Y = (-Q;Q)(1/2 + Lambda), X = Sigma/(Q^2;Q^2) + (Q;Q^2)^2 [m(Q) - phi_ev/(4 (Q;Q)^3)]/2"""
    Lam = Sig = mp.mpc(0)
    j, den, beta = 1, 1 - Q, mp.mpc(1)          # beta_{j-1}, beta_0 = 1
    while True:
        w = (-1) ** j * Q ** (j * j + j) / (den * (1 + Q ** j))
        Lam += w
        Sig += w * beta
        if j > 4 and abs(w * beta) + abs(w) < tol():
            break
        beta += Q ** (-(j * (j + 1) // 2))
        j += 1
        den *= 1 - Q ** j
    Y = qp(-Q, Q) * (mp.mpf(1) / 2 + Lam)
    ph = lambda u: mp.jtheta(3, 0, u)
    sq = mp.sqrt(Q)                       # phi_ev is even in Q^{1/2}: the branch does not matter
    phev = (ph(sq) ** 4 + ph(-sq) ** 4) / 2
    X = Sig / qp(Q * Q, Q * Q) + qp(Q, Q * Q) ** 2 * (frakm(Q) - phev / (4 * qp(Q, Q) ** 3)) / 2
    return X, Y


# ---------------------------------------------------------------- the law
def kappas(x):
    kp = -mp.power(I * x, -mp.mpf(1) / 2) * Qp(x, mp.mpf(5) / 24) * Pp(x, -mp.mpf(1) / 6)
    return kp, I * Qp(x, -mp.mpf(1) / 4) * kp


def P0(x):
    b = mp.sqrt(x)
    return mp.power(2, -mp.mpf(1) / 2) / b * Qp(x, mp.mpf(1) / 6) * Pp(x, mp.mpf(1) / 24)


def ca(x, a):
    return I * P0(x) * mp.exp(-PI * I * a)


_cache = {}


def JI(x, a, method="thm37"):
    key = (method, mp.nstr(x, 25), mp.nstr(a, 25), mp.mp.dps)
    if key not in _cache:
        if method == "thm37":
            _cache[key] = T.thm37(x, a)
        else:
            b = mp.sqrt(x)
            _cache[key] = (T.quad_line(a / b, x, wt=mp.mpf(1)), T.quad_line(a / b, x))
    return _cache[key]


def NcalM(x, method="thm37"):
    h = mp.mpf(1) / 2
    rows_N, rows_M = [], []
    for a in (h, h + x):
        c = ca(x, a)
        J, Ia = JI(x, a, method)
        _, Iam1 = JI(x, a - 1, method)
        rows_N.append(c * J)
        rows_M.append([-c * Iam1, c * Pp(x, -1) * Ia])
    return mp.matrix(rows_N), mp.matrix(rows_M)


def Gvec(R, Wextra=0):
    return tR(R) * Vm(R) / 2 + (Wfun(R) + Wextra) * Vp(R) / 2


def Wfun(R):
    return s0R(R) + poch(-R, R * R) * frakm(-R)


def Psi(x, method="thm37"):
    N, M = NcalM(x, method)
    R = -Pp(x, 1)
    return N + M * Gvec(R), N, M
