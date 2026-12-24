# 25d, Priority 1: Theorems 2.1, 2.2 and 2.6 of the paper recomputed at three new complex points, with the
# state and kernel integrals computed directly (Faddeev's integral of zlib25, line L in the w-variable),
# independently of the series forms.
import math, cmath, time
import numpy as np, mpmath as mp
from zlib25 import Faddeev, integrate

PTS = [0.15 + 0.10j, 0.08 + 0.10j, 0.30 + 0.25j]

def setup(x):
    x = complex(x); b = cmath.sqrt(x)
    assert 0 <= cmath.phase(x) <= math.pi / 3 + 1e-12 and (1 / x).real >= 1.5
    return x, b

def line_int(F, x, u, kernel=False, R=1.5):
    """I(u) or J(u) on L: y in e^{-i delta} R, delta = (pi/2 - arg b)/2; written in w = 2 pi b y with a' = u b"""
    b = cmath.sqrt(x); delta = (math.pi / 2 - cmath.phase(b)) / 2
    e = cmath.exp(1j * (cmath.phase(b) - delta))
    ap = u * b
    def ker(w):
        v = w / x
        return np.where(v.real > 0, np.exp(-v) / (1 + np.exp(-v)), 1 / (1 + np.exp(v)))
    while True:
        val, g = integrate(F, ap, x, [(-R * e, R * e)], extra=(ker if kernel else None), panel=abs(x) / 3)
        if max(g[0], g[-1]) / g.max() < 1e-16: return val
        R *= 1.4

def poch(a, q, n=None):
    r = mp.mpc(1); i = 0
    while True:
        if n is not None and i >= n: return r
        term = a * q**i
        if n is None and abs(term) < mp.mpf(10)**-30: return r
        r *= (1 - term); i += 1

def qpow(x, al): return mp.exp(2j * mp.pi * x * al)          # q^alpha
def ppow(x, al): return mp.exp(-1j * mp.pi * al / x)           # p^alpha

def P_of(x):
    q = qpow(x, 1); p = ppow(x, 1); b = mp.sqrt(x)
    return poch(-q, q) / (b * qpow(x, mp.mpf(1) / 8) * poch(p, p * p))

def series_F(z, q, N=400):
    s = mp.mpc(0); pc = mp.mpc(1)
    for n in range(N):
        s += z**n * q**(n * (n + 1) // 2) * pc; pc *= (1 + q**(n + 1))
    return s

def series_Fcheck(v, q, N=400):
    s = mp.mpc(0); pc = mp.mpc(1)
    for n in range(N):
        s += v**n * q**(n * n + n) / pc; pc *= (1 + q**(n + 1))
    return s

def W_ser(T, p, N=60):
    return mp.fsum((-T)**k * p**(k * k + k) * poch(p, p * p, k) for k in range(N))
def G0_ser(T, p, N=60):
    return mp.fsum(T**(-k) * p**(2 * k * k + k) / poch(p, p * p, k) for k in range(N))
def G1_ser(T, p, N=60):
    return mp.fsum(T**(-k) * p**(2 * k * k + 3 * k) / poch(p, p * p, k + 1) for k in range(N))

def D_H(u, x):
    """c e^{-pi i u^2/2} D(u) by the H form of Theorem 2.2 (u = a/b)"""
    b = mp.sqrt(x); a = u * b
    q = qpow(x, 1); p = ppow(x, 1)
    def H(y, Q, logQ):
        # Q^{m^2/4} = exp(logQ m^2/4) with logQ = 2 pi i x (Q = q) or -2 pi i/x (Q = p^2): the fourth root defined
        # through x, not the principal branch
        He = Ho = mp.mpc(0); pc = mp.mpc(1); m = 0
        while True:
            term = y**m * mp.exp(logQ * m * m / 4) / pc
            if m % 2: Ho += term
            else: He += term
            m += 1; pc *= (1 - Q**m)
            if abs(term) < mp.mpf(10)**-28 and m > 10: return He + Ho, He, Ho
    zeta = mp.exp(1j * mp.pi * a); zt = mp.exp(1j * mp.pi * a / x)
    lq = 2j * mp.pi * x; lp2 = -2j * mp.pi / x
    _, He, Ho = H(zeta, q, lq); Hm, _, _ = H(-zt * p, p * p, lp2); Hp, _, _ = H(zt * p, p * p, lp2)
    c = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * qpow(x, -mp.mpf(1) / 24) * ppow(x, mp.mpf(1) / 12)
    return c * mp.exp(-1j * mp.pi * a * a / (2 * x)) * (He * Hm + Ho * Hp)

if __name__ == "__main__":
    t0 = time.time()
    mp.mp.dps = 30
    A = [0.3, 0.85, 0.4 + 0.2j]
    for x0, a in zip(PTS, A):
        x, b = setup(x0); F = Faddeev(x)
        xm = mp.mpc(x); bm = mp.sqrt(xm)
        q = qpow(xm, 1); p = ppow(xm, 1); P = P_of(xm)
        am = mp.mpc(a); z = mp.exp(2j * mp.pi * am); zt = mp.exp(1j * mp.pi * am / xm); T = p * zt**2
        J = line_int(F, x, a / b, kernel=True); I0 = line_int(F, x, (a - 1) / b); I1 = line_int(F, x, a / b); I2 = line_int(F, x, (a + 1) / b)
        rhs = 1j * P * mp.exp(-1j * mp.pi * am) * (J - I0 * W_ser(T, p) + p * T * I1 * W_ser(p * p * T, p))
        lhs = series_F(z, q)
        rhs2 = -2j * P * mp.exp(1j * mp.pi * am) * (J - I1 * G0_ser(T, p) + I2 * G1_ser(T, p))
        lhs2 = series_Fcheck(1 / z, q)
        print("x = %s, a = %s:" % (x0, a))
        print("  Theorem 2.1 (2.6): |rhs/lhs - 1| = %s;  (2.7): %s" % (mp.nstr(abs(rhs / lhs - 1), 3), mp.nstr(abs(rhs2 / lhs2 - 1), 3)))
        out = []
        for uu in ((a - 1) / b, a / b, (a + 1) / b):
            Iv = line_int(F, x, uu); Dv = complex(D_H(uu, xm))
            out.append("|I| = %.2e, abs %.1e, rel %.1e" % (abs(Iv), abs(Dv - Iv), abs(Dv / Iv - 1)))
        print("  Theorem 2.2: integral against the bilinear form, u = (a-1)/b, a/b, (a+1)/b:\n    " + "\n    ".join(out))
        # Theorem 2.6
        s1, s2 = mp.sin(mp.pi / 5), mp.sin(2 * mp.pi / 5)
        k = mp.exp(-1j * mp.pi / 4) * 2 / mp.sqrt(5)
        closed = {0: k * s2 * qpow(xm, -mp.mpf(1) / 60) * ppow(xm, mp.mpf(1) / 30), 1 / b: k * s1 * qpow(xm, -mp.mpf(1) / 60) * ppow(xm, mp.mpf(19) / 30),
                  b: k * s1 * qpow(xm, -mp.mpf(19) / 60) * ppow(xm, mp.mpf(1) / 30), b + 1 / b: -k * s2 * qpow(xm, -mp.mpf(19) / 60) * ppow(xm, mp.mpf(19) / 30)}
        out = []
        for u in closed:
            Iv = line_int(F, x, u); cv = complex(closed[u])
            out.append("|I| = %.2e, abs %.1e, rel %.1e" % (abs(Iv), abs(cv - Iv), abs(cv / Iv - 1)))
        print("  Theorem 2.6 (i): integral against the closed forms at u = 0, 1/b, b, b+1/b:\n    " + "\n    ".join(out))
        t = -2j * mp.pi * xm
        cp = mp.sqrt(mp.pi * (5 + mp.sqrt(5)) / (10 * t)); cm = mp.sqrt(mp.pi * (5 - mp.sqrt(5)) / (10 * t))
        M1 = 2j * qpow(xm, mp.mpf(11) / 60) * P * line_int(F, x, 1 / b, kernel=True)
        M0 = 2j * qpow(xm, mp.mpf(29) / 60) * P * line_int(F, x, b + 1 / b, kernel=True)
        f1 = series_Fcheck(1, q); f0 = series_Fcheck(1 / q, q); psi1 = series_F(1, q); psi0 = q * series_F(q, q)
        F0 = mp.fsum(p**(2 * n * n) / poch(p, p * p, n) for n in range(40)); F1 = mp.fsum(p**(2 * n * n + 2 * n) / poch(p, p * p, n + 1) for n in range(40))
        ph0 = mp.fsum((-p)**(n * n) * poch(p, p * p, n) for n in range(40)); ph1 = mp.fsum((-p)**((n + 1)**2) * poch(p, p * p, n) for n in range(40))
        P_ = lambda al: ppow(xm, al)
        rows = [(qpow(xm, mp.mpf(11) / 60) * f1, M1 + 2 * cp * P_(-mp.mpf(1) / 120) * (F0 - 1) - 2 * cm * P_(mp.mpf(71) / 120) * F1),
                (2 * qpow(xm, mp.mpf(11) / 60) * psi1, -M1 + 2 * cp * P_(-mp.mpf(1) / 120) * ph0 + 2 * cm * P_(-mp.mpf(49) / 120) * ph1),
                (qpow(xm, -mp.mpf(1) / 60) * f0, M0 + 2 * cm * P_(-mp.mpf(1) / 120) * (F0 - 1) + 2 * cp * P_(mp.mpf(71) / 120) * F1),
                (2 * qpow(xm, -mp.mpf(1) / 60) * psi0, -M0 + 2 * cm * P_(-mp.mpf(1) / 120) * ph0 - 2 * cp * P_(mp.mpf(71) / 120) * F1 * 0 - 2 * cp * P_(-mp.mpf(49) / 120) * ph1)]
        print("  Theorem 2.6 (ii): the four laws, |lhs/rhs - 1| = %s" % ", ".join(mp.nstr(abs(l / r - 1), 3) for l, r in rows))
        def Lmord(rr, al):
            f = lambda v: mp.exp(-3 * al * v * v / 2) * (mp.cosh((3 * rr - 2) * al * v) + mp.cosh((3 * rr - 1) * al * v)) / mp.cosh(3 * al * v / 2)
            return mp.quad(f, [0, 1, 3, 8, mp.inf])
        m1 = mp.sqrt(60 * t / mp.pi) * Lmord(mp.mpf(2) / 5, 10 * t); m0 = mp.sqrt(60 * t / mp.pi) * Lmord(mp.mpf(1) / 5, 10 * t)
        print("  Theorem 2.6 (iii): M1, M0 (kernel integrals) against the Mordell integrals: %s, %s [%.0f s]" % (mp.nstr(abs(M1 / m1 - 1), 3), mp.nstr(abs(M0 / m0 - 1), 3), time.time() - t0), flush=True)
