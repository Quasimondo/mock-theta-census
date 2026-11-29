"""Block 28: v36 Theorem 28, the law of phi0, phi1 into itself.

 N(tau) three ways: from the series (N = Phi~(tau) - (-i tau)^{-1/2} S Phi~(-1/tau)), (i) from the two kernel
 integrals J(1/b; -1), J(b + 1/b; -1) on a line between -i b and 0, (ii) from four Mordell integrals.
 At generic tau, near the real axis (Im tau down to 0.03, where N is large), |tau| small and large.
 The period relation N(tau) = -(-i tau)^{-1/2} S N(-1/tau). The matrix identity D1 S D S D1 = e^{-pi i/4} S exactly
 in Q(zeta_240), and S^2 = 1.
"""
import time
import sympy as sp
import mpmath as mp
import core4 as c

T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi


def phi01(r):
    s0 = s1 = mp.mpf(0)
    n = 0
    poch = mp.mpf(1)
    mx = mp.mpf(0)
    while True:
        t0 = r ** (n * n) * poch
        t1 = r ** ((n + 1) ** 2) * poch
        s0 += t0
        s1 += t1
        mx = max(mx, abs(t0))
        if n > 5 and abs(t0) < mx * mp.mpf(10) ** (-mp.mp.dps - 5):
            return s0, s1
        poch *= 1 + r ** (2 * n + 1)
        n += 1


def Smat():
    s1, s2 = mp.sin(PI / 5), mp.sin(2 * PI / 5)
    return (2 / mp.sqrt(5)) * mp.matrix([[s2, s1], [s1, -s2]])


def Phit(tau):
    r = mp.exp(PI * I * tau)
    f0, f1 = phi01(r)
    return mp.matrix([mp.exp(-PI * I * tau / 120) * f0, mp.exp(-49 * PI * I * tau / 120) * f1])


def N_series(tau):
    return Phit(tau) - mp.power(-I * tau, -mp.mpf(1) / 2) * Smat() * Phit(-1 / tau)


def N_kernel(tau):
    b = c.sqrtp(tau)
    J0 = c.kernel_integral(1 / b, mp.mpf(-1), mp.mpf(0), tau, 0)
    J1 = c.kernel_integral(b + 1 / b, mp.mpf(-1), mp.mpf(0), tau, 0)
    pre = (I / b) * c.ppow(tau, -mp.mpf(1) / 24)
    return mp.matrix([pre * c.qpow(tau, mp.mpf(1) / 60) * J0, pre * c.qpow(tau, mp.mpf(19) / 60) * J1])


def Lmord(rr, al):
    f = lambda x: mp.exp(-3 * al * x * x / 2) * (mp.cosh((3 * rr - 2) * al * x) + mp.cosh((3 * rr - 1) * al * x)) / mp.cosh(3 * al * x / 2)
    # integrate along the ray where al*x^2 is real positive (the integrand is entire near the real axis there)
    ph = mp.exp(-I * mp.arg(al) / 2)
    return ph * mp.quad(lambda s: f(ph * s), [0, 1, 3, 8, mp.inf])


def N_mordell(tau):
    t = 2 * PI * I / (tau - 1)
    z = mp.exp(2 * PI * I / 60)
    D = mp.diag([z ** -11, z])
    D1 = mp.diag([mp.exp(PI * I / 120), mp.exp(49 * PI * I / 120)])
    S = Smat()
    L1 = mp.matrix([Lmord(mp.mpf(2) / 5, 10 * t), Lmord(mp.mpf(1) / 5, 10 * t)])
    L2 = mp.matrix([Lmord(mp.mpf(2) / 5, 10 * tau * t), Lmord(mp.mpf(1) / 5, 10 * tau * t)])
    return (mp.sqrt(15) * t / PI) * S * D1 * S * (mp.exp(PI * I / 4) * D * L1 - I * mp.power(-I * tau, mp.mpf(1) / 2) * L2)


def part_a():
    print("(a) N three ways (20 digits); relative differences")
    mp.mp.dps = 20
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 1j, 0.9 + 0.5j, 0.2 + 0.35j, 0.3 + 0.1j, -0.6 + 0.05j, 0.5 + 0.03j,
                3 + 4j, 0.05 + 0.1j, -2.5 + 0.4j]:
        tau = mp.mpc(tau)
        t = time.time()
        Ns = c3_auto(N_series, tau)
        try:
            Nk = N_kernel(tau)
            ek = c.mnorm(Nk - Ns) / c.mnorm(Ns)
        except Exception as ex:
            ek = None
        Nm = N_mordell(tau)
        em = c.mnorm(Nm - Ns) / c.mnorm(Ns)
        print("   tau = %-14s |N| = %.2e: kernel %s, Mordell %.1e  [%.0f s]" %
              (mp.nstr(tau, 3), float(c.mnorm(Ns)), ("%.1e" % float(ek)) if ek is not None else "-", float(em), time.time() - t))


def c3_auto(f, *a):
    return c.c3.auto_prec(lambda: f(*a), target=mp.mp.dps)


def part_b():
    print("\n(b) the period relation N(tau) + (-i tau)^{-1/2} S N(-1/tau) = 0, from the kernel integrals")
    mp.mp.dps = 20
    w = 0
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 0.7 + 0.2j, -1.5 + 0.5j]:
        tau = mp.mpc(tau)
        e = c.mnorm(N_kernel(tau) + mp.power(-I * tau, -mp.mpf(1) / 2) * Smat() * N_kernel(-1 / tau)) / c.mnorm(N_kernel(tau))
        w = max(w, e)
    print("   four tau: %.1e" % float(w))


def part_c():
    print("\n(c) the matrix identity exactly in Q(zeta_240)")
    w = sp.Symbol('w')
    Phi = sp.Poly(sp.cyclotomic_poly(240, w), w)
    red = lambda e: sp.Poly(sp.expand(e), w).rem(Phi).as_expr()
    W = lambda k: w ** (k % 240)
    iu = W(60)
    z10, z5 = W(24), W(48)
    s1 = (z10 - W(-24)) / (2 * iu)                      # sin(pi/5)
    s2 = (W(48) - W(-48)) / (2 * iu)                    # sin(2 pi/5)
    sq5 = z5 - z5 ** 2 - z5 ** 3 + z5 ** 4               # Gauss sum = sqrt 5
    # 1/(2i) = -i/2, so s1 = -(i/2)(z10 - z10^{-1}); make everything polynomial
    s1 = -iu * (z10 - W(-24)) / 2
    s2 = -iu * (W(48) - W(-48)) / 2
    f = 2 * sq5 / 5
    S = sp.Matrix([[f * s2, f * s1], [f * s1, -f * s2]])
    D = sp.diag(W(-44), W(4))
    D1 = sp.diag(W(1), W(49))
    lhs = (D1 * S * D * S * D1).applyfunc(red)
    rhs = (W(-30) * S).applyfunc(red)
    S2 = (S * S).applyfunc(red)
    print("   check sqrt5^2 = 5:", red(sq5 ** 2) == 5, "; S^2 = 1:", S2 == sp.eye(2), "; D1 S D S D1 = e^{-pi i/4} S:", (lhs - rhs).applyfunc(red) == sp.zeros(2, 2))
    # numerical value of the Gauss sum (sign)
    print("   numerically sqrt5 from the Gauss sum:", complex(sq5.subs(w, sp.exp(2 * sp.pi * sp.I / 240)).evalf()))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    print("\nrun time %.0f s" % (time.time() - T0))
