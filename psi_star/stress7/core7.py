"""Round 7 core: Weber's functions with the branch convention of v68 (f^a = R^{-a/24} (-R;R^2)^a, the power of the product
taken through the sum of principal logarithms of its factors, which is 1 at R = 0; R^a = e^{pi i a u}), theta3, chi0, Z,
s^h, the generators of v69, and the known solutions W, m(-R), omega(-R), phi0, phi1. Own code; reuses stress6b/core.py
(tails, m(1,q,-1), V+-) and, through it, the round-4 N, M."""
import os
import sys
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
from core import *          # noqa: F401,F403,E402  (stress6b core: I, PI, poch, s0R, tR, frakm, Vp, Vm, NM, ...)

# NB: in this round u (Im u > 0) is the variable, R = e^{pi i u}; the sign-twist law of round 6b used tau = -u.


def Rpow(u, a):
    return mp.exp(PI * I * a * u)


def logprod(base, step, R, start):
    """sum_n Log(1 + base * R^{start + step n}) (principal logs; every factor has positive real part in the disc)"""
    s, n = mp.mpc(0), 0
    while True:
        t = base * R ** (start + step * n)
        s += mp.log(1 + t)
        if abs(t) < tol() and n > 3:
            return s
        n += 1


def weber(u, a=1):
    """(f^a, f1^a, f2^a) with the convention of v68"""
    R = mp.exp(PI * I * u)
    L, L1, L2 = logprod(1, 2, R, 1), logprod(-1, 2, R, 1), logprod(1, 2, R, 2)
    f = Rpow(u, -mp.mpf(a) / 24) * mp.exp(a * L)
    f1 = Rpow(u, -mp.mpf(a) / 24) * mp.exp(a * L1)
    f2 = mp.power(2, mp.mpf(a) / 2) * Rpow(u, mp.mpf(a) / 12) * mp.exp(a * L2)
    return f, f1, f2


def theta3(u):
    return mp.jtheta(3, 0, mp.exp(PI * I * u))


def chi0(u):
    f, f1, f2 = weber(u, 8)
    return (f1 - f2) / f


def Zf(u):
    R = mp.exp(PI * I * u)
    return R / poch(-R, R * R) ** 24


def sh(u):
    R = mp.exp(PI * I * u)
    return theta3(u) * (poch(R, R * R) ** 8 - 16 * R * poch(-R * R, R * R) ** 8) / poch(-R, R * R) ** 4


def ylam(u, lam, sig):
    """y_{lambda,sigma} = theta3 chi0^delta f^{-24 lambda} (v68 Theorem 55)"""
    d = 0 if sig == 1 else 1
    f = weber(u, -24 * mp.mpf(lam))[0]
    return theta3(u) * (chi0(u) if d else 1) * f


def Wfun(R):
    return s0R(R) + poch(-R, R * R) * frakm(-R)


def omega3(q):
    s, n = mp.mpc(0), 0
    while True:
        t = q ** (2 * n * (n + 1)) / poch(q, q * q, n + 1) ** 2
        s += t
        if n > 4 and abs(t) < tol():
            return s
        n += 1


def phi01(r):
    """phi0 = sum r^{n^2}(-r;r^2)_n, phi1 = sum r^{(n+1)^2}(-r;r^2)_n"""
    s0 = s1 = mp.mpc(0)
    n, pp = 0, mp.mpc(1)
    while True:
        t0, t1 = r ** (n * n) * pp, r ** ((n + 1) ** 2) * pp
        s0 += t0
        s1 += t1
        if n > 4 and abs(t0) + abs(t1) < tol():
            return s0, s1
        pp *= 1 + r ** (2 * n + 1)
        n += 1


def rhoplus(u):
    """rho+ of v67 in the variable u: -(-iu)^{-1/2} (R/P)^{1/6}, R^{1/6} = e^{pi i u/6}, P^{1/6} = e^{-pi i/(6u)}"""
    return -mp.power(-I * u, -mp.mpf(1) / 2) * Rpow(u, mp.mpf(1) / 6) / mp.exp(-PI * I / (6 * u))


# --- v69 generators
def GH(q):
    """Rogers-Ramanujan G, H by their sums"""
    g = h = mp.mpc(0)
    n, den = 0, mp.mpc(1)
    while True:
        tg, th = q ** (n * n) / den, q ** (n * n + n) / den
        g += tg
        h += th
        if n > 3 and abs(tg) + abs(th) < tol():
            return g, h
        n += 1
        den *= 1 - q ** n


def gtilde(u):
    q = mp.exp(2 * PI * I * u)
    g, h = GH(q)
    return mp.matrix([mp.exp(2 * PI * I * u * mp.mpf(11) / 60) * h, -mp.exp(-2 * PI * I * u / 60) * g])


def Dgtilde(u):
    """D = (1/(2 pi i)) d/du, by mpmath's numerical differentiation of the q-series in u"""
    d0 = mp.diff(lambda t: gtilde(t)[0], u) / (2 * PI * I)
    d1 = mp.diff(lambda t: gtilde(t)[1], u) / (2 * PI * I)
    return mp.matrix([d0, d1])


def gens(u):
    """v0, v1, u_gen, utilde of v69"""
    f9 = weber(u, 9)[0]
    th = theta3(u)
    v0 = th * chi0(u) * f9 * gtilde(u)
    v1 = th ** -3 * f9 * Dgtilde(u)
    return v0, v1, v0 + 60 * v1, -v0 / 2 + 60 * v1


def Smat5():
    s1, s2 = mp.sin(PI / 5), mp.sin(2 * PI / 5)
    return (2 / mp.sqrt(5)) * mp.matrix([[s2, s1], [s1, -s2]])
