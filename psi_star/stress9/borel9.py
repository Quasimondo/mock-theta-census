"""Round 9 core: q-Borel sums of (E_{B,s}) F(z) = 1 + (z/B) F(z/B) + s (z/B^2) F(z/B^2), typed in from v79 §1 and v81
Theorem 78 (own code), the flat solutions n_Q, n_P of v83, S_B of v84, and Phi[g](a) of v83 with my own J, I below the
axis (round 6b's Theorem 37 through round 8's core8, or direct quadrature)."""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress8"))
from core8 import *      # noqa: F401,F403,E402  (mp, I, PI, poch, Qp, Pp, ca, JI, P0, frame, resolve, kappas, Vp, Vm, Gvec, Wfun, tR, ...)


def jf(z, q):
    """j(z; q) = (z;q)(q/z;q)(q;q)"""
    return poch(z, q) * poch(q / z, q) * poch(q, q)


def theta1(y, B):
    return jf(-y, B)


def phi_borel(xi, B, s):
    """phi(xi) = -(1/(-s;B)) sum_j B^{j(j+1)/2} s^j /((B;B)_j (1 - xi B^{j-1}))"""
    tot, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = B ** (j * (j + 1) // 2) * s ** j / (den * (1 - xi * B ** (j - 1)))
        tot += t
        if j > 4 and abs(t) < tol() * max(1, abs(tot)):
            break
        j += 1
        den *= 1 - B ** j
    return -tot / poch(-s, B)


def gsum(z, B, s, nu):
    """g_nu(z) = z^{-1} sum_n phi(nu B^{-n})/theta1(nu B^{-n} z), with theta1(B^{-n} y) = B^{-n(n+1)/2} y^n theta1(y)"""
    y = nu * z
    th = theta1(y, B)
    tot = mp.mpc(0)
    n = 0
    small = 0
    while True:
        part = mp.mpc(0)
        for m in ((0,) if n == 0 else (n, -n)):
            part += phi_borel(nu * B ** (-m), B, s) * B ** (m * (m + 1) // 2) * y ** (-m)
        tot += part
        if n > 3 and abs(part) < tol() * max(1, abs(tot)):
            small += 1
            if small > 2:
                break
        else:
            small = 0
        n += 1
        if n > 4000:
            raise RuntimeError("gsum")
    return tot / (th * z)


def fF(z, x, mu):
    """f_mu for F: (B, s) = (Q, 1)"""
    return gsum(z, Qp(x, 1), mp.mpf(1), mu)


def gP(w, x, nu):
    """g_nu for the pair at the nome R = -P: (B, s) = (R^2, R)"""
    R = -Pp(x, 1)
    return gsum(w, R * R, R, nu)


def Tval(x, a):
    return Pp(x, -1) * mp.exp(2 * PI * I * a / x)


def Phi(x, a, g, method="thm37"):
    """Phi[g](a) = c_a [J(a/b) - I((a-1)/b) g(-T) + P^{-1} T I(a/b) g(-T/P^2)]"""
    c = ca(x, a)
    J, Ia = JI(x, a, method)
    _, Iam1 = JI(x, a - 1, method)
    T = Tval(x, a)
    return c * (J - Iam1 * g(-T) + Pp(x, -1) * T * Ia * g(-T * Pp(x, -2)))


def rows(x, a, method="thm37"):
    """(j0, i0, i1)(a) of v83"""
    c = ca(x, a)
    J, Ia = JI(x, a, method)
    _, Iam1 = JI(x, a - 1, method)
    T = Tval(x, a)
    return c * J, -c * Iam1, c * Pp(x, -1) * T * Ia


def rho_q(y, Q):
    s, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = Q ** (j * j) * y ** j / den
        s += t
        if j > 4 and abs(t) < tol() * max(1, abs(s)):
            return s
        j += 1
        den *= 1 - Q ** j


def rho_R(y, R):
    B = R * R
    s, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        t = R ** j * B ** (j * j) * y ** j / den
        s += t
        if j > 4 and abs(t) < tol() * max(1, abs(s)):
            return s
        j += 1
        den *= 1 - B ** j


def nQ(z, x):
    Q = Qp(x, 1)
    return rho_q(1 / z, Q) / jf(-z, Q)


def nP(w, x):
    R = -Pp(x, 1)
    return rho_R(1 / w, R) / jf(-w, R * R)


def SB(nu, B):
    s, n = mp.mpc(0), 0
    while True:
        tot = mp.mpc(0)
        for m in ((0,) if n == 0 else (n, -n)):
            y = nu * B ** m
            tot += y / (1 - y) ** 2
        s += tot
        if n > 3 and abs(tot) < tol() * max(1, abs(s)):
            return s
        n += 1
