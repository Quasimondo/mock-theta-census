"""Priority 1, v64: Step A of Theorem 47 for general z (also z near p^Z), Step B, Lemma P19 (a(zeta) = C + P/(Pi (Q;Q)^3)
+ beta l(zeta)) at points near the poles of a, the value a(-1/p) - a(-1), and Theorem 47 numerically. Base p = -t,
Q = p^2, Pi = (p;Q)_inf. Own code typed in from v64 §0-§4."""
import sys
from core import *


def jq(z, q): return poch(z, q) * poch(q / z, q) * poch(q, q)


def m_hm(x, q, z):
    """v64's m(x, q, z) = -z j(z;q)^{-1} sum_r (-1)^r q^{r(r+1)/2} z^r/(1 - x z q^r)"""
    s, r = mp.mpc(0), 0
    while True:
        tot = mp.mpc(0)
        for rr in ((0,) if r == 0 else (r, -r)):
            tot += (-1) ** (rr % 2) * q ** (rr * (rr + 1) // 2) * z ** rr / (1 - x * z * q ** rr)
        s += tot
        if r > 8 and abs(tot) < tol():
            break
        r += 1
    return -z * s / jq(z, q)


def calA(zeta, p):
    Q = p * p
    s, r = mp.mpc(0), 0
    while True:
        tot = mp.mpc(0)
        for rr in ((0,) if r == 0 else (r, -r)):
            tot += (-1) ** (rr % 2) * Q ** (rr * (rr + 1) // 2) * zeta ** rr / ((1 - zeta * Q ** rr) * poch(zeta * p * Q ** rr, Q))
        s += tot
        if r > 8 and abs(tot) < tol():
            return s
        r += 1


def afun(zeta, p):
    return -zeta * calA(zeta, p) / jq(zeta, p * p)


def Lfun(zeta, Q):
    s, k = mp.mpc(0), 0
    while True:
        t1 = -zeta * Q ** k / (1 - zeta * Q ** k)
        t2 = (Q ** k / zeta) / (1 - Q ** k / zeta) if k >= 1 else 0
        s += t1 + t2
        if k > 6 and abs(t1) + abs(t2) < tol():
            return s
        k += 1


def Pfun(zeta, Q):
    s, k = mp.mpc(0), 0
    while True:
        t1 = -zeta * Q ** k / (1 - zeta * Q ** k) ** 2
        t2 = -(Q ** k / zeta) / (1 - Q ** k / zeta) ** 2 if k >= 1 else 0
        s += t1 + t2
        if k > 6 and abs(t1) + abs(t2) < tol():
            return s
        k += 1


def s0_base_p(p):
    return s0R(-p)


def Delta(p):
    Q = p * p
    S, j = mp.mpc(0), 0
    while True:
        th = sum((-1) ** (n % 2) * p ** (-n * n) for n in range(-j, j + 1))
        t = -p ** (2 * j * j + 3 * j + 1) * th / (poch(Q, Q, j) * (1 - p ** (2 * j + 1)))
        S += t
        if j > 6 and abs(t) < tol():
            break
        j += 1
    return S / (poch(p, Q) * poch(Q, Q))


def main():
    mp.mp.dps = 30
    print("v64 Theorem 47 pieces, 30 digits. p = -t; z, zeta as stated.")
    for p in [mp.mpc(-0.4, 0.2), mp.mpc(0.55, -0.3), mp.mpc(-0.8, 0.05), mp.mpc(0.1, 0.85)]:
        Q = p * p
        Pi = poch(p, Q)
        eQ = poch(Q, Q)
        s0 = s0_base_p(p)
        print("  p = %s (|p| = %.3f)" % (mp.nstr(p, 3), float(abs(p))))
        # Step A for several z, including near p^Z
        for z in [mp.mpc(-1), mp.mpc(0.3, 1.1), p ** 2 * (1 + mp.mpf(10) ** -6), 1 / p * (1 - mp.mpf(10) ** -5), mp.mpc(2.5, -0.7)]:
            rhs = -Pi * m_hm(1, p, z) + (afun(z, p) + afun(z / p, p)) / Pi
            print("    Step A  z = %-28s %s" % (mp.nstr(z, 8), mp.nstr(abs(s0 - rhs) / abs(s0), 3)))
        D = Delta(p)
        rhsB = -2 * m_hm(1, Q, -1) / Pi ** 2 + 2 * afun(mp.mpf(-1), p) / Pi
        print("    Step B  %s" % mp.nstr(abs(D - rhsB) / abs(D), 3))
        # Lemma P19: F = a - P/(Pi (Q;Q)^3) - beta l constant, beta = -t/(Pi^3 (Q;Q)^2) with t = the tail series at t = -p
        beta = -tR(-p) / (Pi ** 3 * eQ ** 2)
        ell = lambda zz: Lfun(zz, Q) - Lfun(p * zz, Q)
        F = lambda zz: afun(zz, p) - Pfun(zz, Q) / (Pi * eQ ** 3) - beta * ell(zz)
        vals = []
        for zz in [mp.mpc(0.7, 0.4), 1 + mp.mpf(10) ** -7, 1 / p + mp.mpf(10) ** -7, Q * (1 + mp.mpf(10) ** -6), mp.mpc(-1),
                   -1 / p, mp.mpc(3, -2)]:
            vals.append((zz, F(zz)))
        c0 = vals[0][1]
        print("    Lemma P19: C = %s; max |F(zeta) - C|/|C| over zeta near 1, 1/p, Q, at -1, -1/p, 3 - 2i: %s" %
              (mp.nstr(c0, 6), mp.nstr(max(abs(v - c0) for _, v in vals) / abs(c0), 3)))
        e1, e2 = poch(p, p), poch(Q, Q)
        val = afun(-1 / p, p) - afun(mp.mpf(-1), p)
        print("    a(-1/p) - a(-1) + e1^7/(4 e2^6): %s" % mp.nstr(abs(val + e1 ** 7 / (4 * e2 ** 6)) / abs(val), 3))
        th47 = -Pi * frakm(p) + 2 * frakm(Q) / Pi ** 2 - e1 ** 6 / (4 * e2 ** 5)
        print("    Theorem 47: %s" % mp.nstr(abs(s0 - D - th47) / abs(s0 - D), 3))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
