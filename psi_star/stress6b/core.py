"""Round 6b core: the sign-twist objects of v39/v57-v66 typed in from the text, own code. N, M of the law come from my
round-4 kernel and state integrals (psi_star/stress4/h_block.NM: quadrature, not Theorems 37, 38)."""
import os
import sys
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress4"))
import core4 as c4          # noqa: E402
import h_block              # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi
EPS = [1, 1, -1, -1]        # epsilon, period 4
EPSP = [1, -1, -1, 1]       # epsilon'


def tol():
    return mp.mpf(10) ** (-mp.mp.dps - 6)


def NM(tau):
    return h_block.NM(tau)


def nahm(t, sig, e_of_m):
    s, den, m = mp.mpc(0), mp.mpc(1), 0
    while True:
        term = sig[m % 4] * t ** e_of_m(m) / den
        s += term
        if m > 6 and abs(term) < tol():
            return s
        m += 1
        den *= 1 - t ** (2 * m)
        if m > 50000:
            raise RuntimeError("nahm")


def A1(t): return nahm(t, EPS, lambda m: m * (m + 1) // 2)
def B1(t): return nahm(t, EPSP, lambda m: m * (m + 1) // 2)
def A0(t): return nahm(t, EPSP, lambda m: m * (m - 1) // 2)
def B0(t): return nahm(t, EPS, lambda m: m * (m - 1) // 2)


def Vp(t): return mp.matrix([A1(t), t * A0(t)])
def Vm(t): return mp.matrix([B1(t), -t * B0(t)])


def tails(R, sig):
    """T_s(R) = -sum_n s_n R^{-n(n+1)/2} sum_{m>n} R^{m^2}/(R^2;R^2)_m  (t = T_{eps'}, s0 = T_eps)"""
    # e_m = R^{m^2}/(R^2;R^2)_m, inner tail sums from the top
    es, den, m = [], mp.mpc(1), 0
    while True:
        e = R ** (m * m) / den
        es.append(e)
        if m > 6 and abs(e) < tol() * 1e-6:
            break
        m += 1
        den *= 1 - R ** (2 * m)
    tail = [mp.mpc(0)] * (len(es) + 1)
    for k in range(len(es) - 1, -1, -1):
        tail[k] = tail[k + 1] + es[k]
    s = mp.mpc(0)
    for n in range(len(es) - 1):
        s += sig[n % 4] * R ** (-(n * (n + 1) // 2)) * tail[n + 1]
    return -s


def tR(R): return tails(R, EPSP)
def s0R(R): return tails(R, EPS)


def poch(a, q, n=None):
    return c4.qpoch(a, q, n)


def frakm(q):
    """m(1, q, -1) by the Lambert series of v58/v64: [1 + 4 sum q^{n(n+1)/2}/(1 + q^n)] / (4 (-q;q)^2 (q;q))"""
    s, n = mp.mpc(1), 1
    while True:
        term = 4 * q ** (n * (n + 1) // 2) / (1 + q ** n)
        s += term
        if n > 6 and abs(term) < tol():
            break
        n += 1
    return s / (4 * poch(-q, q) ** 2 * poch(q, q))


def jfun(z, q):
    return poch(z, q) * poch(q / z, q) * poch(q, q)


def m_appell(x, q, z):
    """Hickerson-Mortenson m(x, q, z) = j(z;q)^{-1} sum_r (-1)^r q^{r(r-1)/2} z^r / (1 - q^{r-1} x z), bilateral"""
    s = mp.mpc(0)
    r = 0
    while True:
        tot = mp.mpc(0)
        for rr in ((r,) if r == 0 else (r, -r)):
            tot += (-1) ** (rr % 2) * q ** (rr * (rr - 1) // 2) * z ** rr / (1 - q ** (rr - 1) * x * z)
        s += tot
        if r > 6 and abs(tot) < tol():
            break
        r += 1
    return s / jfun(z, q)


def mu2(q):
    """McIntosh mu(q) = sum (-1)^n q^{n^2} (q;q^2)_n / (-q^2;q^2)_n^2"""
    s, n = mp.mpc(0), 0
    while True:
        term = (-1) ** n * q ** (n * n) * poch(q, q * q, n) / poch(-q * q, q * q, n) ** 2
        s += term
        if n > 6 and abs(term) < tol():
            return s
        n += 1


def A2(q):
    """McIntosh A(q) = sum q^{(n+1)^2} (-q;q^2)_n / (q;q^2)_{n+1}^2"""
    s, n = mp.mpc(0), 0
    while True:
        term = q ** ((n + 1) ** 2) * poch(-q, q * q, n) / poch(q, q * q, n + 1) ** 2
        s += term
        if n > 6 and abs(term) < tol():
            return s
        n += 1


def ctau(t):
    return mp.exp(PI * I / 4) * mp.power(t, -mp.mpf(1) / 2)


def k2():
    return mp.exp(-PI * I / 4) / (2 * mp.sqrt(2))


def chi8(m):
    return {1: 1, 3: 1, 5: -1, 7: -1}.get(m % 8, 0)


def g2_series(w):
    s, m = mp.mpc(0), 1
    while True:
        term = m * chi8(m) * mp.exp(PI * I * m * m * w / 8)
        s += term
        if m > 9 and abs(term) < tol():
            return s
        m += 2


def g2(w):
    """g2(w) = sum_{m odd>0} m (-2/m) e^{pi i m^2 w/8}; near 0 by g2(w) = (i/w)^{3/2} g2(-1/w) (checked in sign.py)"""
    w = mp.mpc(w)
    if abs(w) >= 1:
        return g2_series(w)
    return mp.power(I / w, mp.mpf(3) / 2) * g2_series(-1 / w)


def Pi2(tau):
    """int_0^{i inf} g2(w)(w - tau)^{-1/2} dw, Im tau < 0, along the imaginary axis (w - tau in the upper half: principal)"""
    f = lambda y: g2(I * y) * mp.power(I * y - tau, -mp.mpf(1) / 2) * I
    return mp.quad(f, [0, 0.25, 1, 4, 16, mp.inf])


def mnorm(v):
    return max(abs(x) for x in v)
