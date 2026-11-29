"""Block X: v38 Proposition X, the false theta pair below the axis (F1), psi0/psi1 (F2), the level-60 S-matrix (W).

N below the axis is my own continuation: the kernel integrals on lines between -i b and 0 with Phi_b = Phi_{1/b}
(product formula at 1/x), not the unitarity route of v38.
 (a) c(tau) c(-1/tau) = +1 above, -1 below (dense); a homogeneous candidate D = v + c S v' satisfies D = c S D' above and
     fails below by exactly 2 (c S v' ...); the forced vanishing D = -D;
 (b) G = (N + c S N(-1/tau))/2 against (1/2) R^{1/120} A(-R), -(1/2) R^{49/120} B(-R) with my own A, B, at tau near the
     axis, near 0, |tau| large; and against the characters Theta_1, Theta_7;
 (c) psi1, psi0 from the formula of Theorem Z at z = 1, z = q: above the axis against the series, below with the other
     sides of phi0, phi1, against -(1/2) A(Q^2), -(1/2) Q B(Q^2);
 (d) the level-60 sine matrix on span(u1, u7), and the 128 sign patterns.
"""
import time
import itertools
import mpmath as mp
import core4 as c
import t28

T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi

chiA = {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}
chiB = {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}


def Aser(q, chi, shift):
    """sum_{n>0} chi(n mod 60) q^{(n^2 - shift)/120}."""
    s = mp.mpf(0)
    n = 1
    mx = mp.mpf(0)
    while True:
        cl = chi.get(n % 60, 0)
        if cl:
            e = (n * n - shift) // 120
            t = cl * q ** e
            s += t
            mx = max(mx, abs(t))
            if abs(t) < mx * mp.mpf(10) ** (-mp.mp.dps - 5) and n > 60:
                return s
        n += 1
        if n > 200000:
            raise RuntimeError


def ctau(tau):
    return mp.exp(PI * I / 4) * mp.power(tau, -mp.mpf(1) / 2)


def part_a():
    print("(a) Proposition X: c(tau) c(-1/tau)")
    mp.mp.dps = 30
    up = lo = 0
    for k in range(4000):
        th = mp.pi * (k + 0.5) / 4000
        for r in (1e-6, 0.3, 1, 7, 1e5):
            tau = r * mp.exp(I * th)
            up = max(up, abs(ctau(tau) * ctau(-1 / tau) - 1))
            tau = r * mp.exp(-I * th)
            lo = max(lo, abs(ctau(tau) * ctau(-1 / tau) + 1))
    print("   40000 points per half-plane, |tau| from 1e-6 to 1e5: |c c' - 1| above %.1e, |c c' + 1| below %.1e" % (float(up), float(lo)))
    S = t28.Smat()
    v = lambda tau: mp.matrix([mp.exp(I * tau) + tau ** 2, mp.sin(tau) / (1 + tau)])
    for tag, tau in (("above", mp.mpc(0.3, 0.7)), ("below", mp.mpc(0.3, -0.7))):
        D = lambda t: v(t) + ctau(t) * S * v(-1 / t)
        res = c.mnorm(D(tau) - ctau(tau) * S * D(-1 / tau))
        print("   %s: candidate D = v + c S v(-1/tau): |D - c S D(-1/tau)| = %.1e  (|2 v| = %.2f)" % (tag, float(res), float(2 * c.mnorm(v(tau)))))
    print("   below the axis D = c S D' gives D = c c' S^2 D = -D, so D = 0: the law has no homogeneous solution")


def Gfalse(tau):
    R = mp.exp(-PI * I * tau)
    A = Aser(-R, chiA, 1)
    B = Aser(-R, chiB, 49)
    return mp.matrix([R ** (mp.mpf(1) / 120) * A / 2 if False else mp.exp(-PI * I * tau / 120) * A / 2,
                      -mp.exp(-49 * PI * I * tau / 120) * B / 2])


def Theta(tau, ch, plus, minus):
    R = mp.exp(-PI * I * tau)
    s = mp.mpf(0)
    for n in range(1, 4000):
        m = n % 120
        v = 1 if m in plus else (-1 if m in minus else (-1 if (120 - m) in plus else (1 if (120 - m) in minus else 0)))
        if v:
            s += v * mp.exp(-PI * I * tau * n * n / 120)
    return s


def part_b():
    print("\n(b) the false theta pair below the axis (20 digits)")
    mp.mp.dps = 20
    S = t28.Smat()
    for tau in [0.6 - 0.7j, -0.3 - 0.9j, 1.1 - 0.5j, 0.2 - 0.4j, 2.3 - 0.8j, 0.5 - 0.1j, -0.7 - 0.12j, 1.4 - 0.08j,
                0.08 - 0.06j, -0.05 - 0.1j, 3 - 4j, -6 - 2j]:
        tau = mp.mpc(tau)
        t = time.time()
        try:
            N = t28.N_kernel(tau)
            Np = t28.N_kernel(-1 / tau)
            G = (N + ctau(tau) * S * Np) / 2
            F = Gfalse(tau)
            e = c.mnorm(G - F) / c.mnorm(F)
            T1 = Theta(tau, 1, {1, 59}, {11, 19, 29, 31, 41, 49})
            T7 = Theta(tau, 7, {7, 17, 23, 37, 43, 53}, {13, 47})
            e2 = max(abs(F[0] - T1 / 2), abs(F[1] + T7 / 2))
            print("   tau = %-14s |G| = %.2e: |G - false pair| / |G| = %.1e;  A, B against Theta_1, Theta_7: %.0e  [%.0f s]" %
                  (mp.nstr(tau, 3), float(c.mnorm(F)), float(e), float(e2), time.time() - t))
        except Exception as ex:
            print("   tau = %s: %s" % (mp.nstr(tau, 3), ex))


def psi_formula(x, other_side):
    x = mp.mpc(x)
    b = c.sqrtp(x)
    p = c.ppow(x, 1)
    P = c.c3.Pfac(x)
    J = lambda v: c.kernel_integral(v, mp.mpf(1), x / 2, x, 0)
    Iv = lambda v: c.kfree_integral(v, x)
    if other_side:
        f0 = Aser(1 / p, chiA, 1) / 2
        f1 = -Aser(1 / p, chiB, 49) / 2
    else:
        f0, f1 = t28.phi01(-p)
    ps1 = -I * P * (J(1 / b) - Iv(0) * f0 - Iv(1 / b) * f1 / p)
    ps0 = -I * P * c.qpow(x, -mp.mpf(1) / 2) * (J(b + 1 / b) - Iv(b) * f0 - Iv(b + 1 / b) * f1 / p) * c.qpow(x, 1)
    return ps0, ps1


def psi_series(q):
    s0 = s1 = mp.mpf(0)
    poch = mp.mpf(1)
    n = 0
    while True:
        t1 = q ** (n * (n + 1) // 2) * poch
        t0 = q ** ((n + 1) * (n + 2) // 2) * poch
        s1 += t1
        s0 += t0
        if abs(t1) < mp.mpf(10) ** (-mp.mp.dps - 5) and n > 5:
            return s0, s1
        n += 1
        poch *= 1 + q ** n


def part_c():
    print("\n(c) psi0, psi1 from the formula at z = 1, z = q (20 digits)")
    mp.mp.dps = 20
    for x in [0.3 + 0.4j, -0.4 + 0.5j]:
        ps0, ps1 = psi_formula(x, False)
        s0, s1 = psi_series(c.qpow(mp.mpc(x), 1))
        print("   above, x = %-12s: |formula - series| = %.1e, %.1e" % (mp.nstr(mp.mpc(x), 3), float(abs(ps0 - s0)), float(abs(ps1 - s1))))
    for x in [0.3 - 0.5j, -0.4 - 0.35j, 1.2 - 0.6j, 0.7 - 0.25j, 0.2 - 0.1j, -1.1 - 0.15j, 2.5 - 2j]:
        t = time.time()
        x = mp.mpc(x)
        try:
            ps0, ps1 = psi_formula(x, True)
            Q = mp.exp(-2 * PI * I * x)
            a0 = -Aser(Q ** 2, chiA, 1) / 2
            a1 = -Q * Aser(Q ** 2, chiB, 49) / 2
            print("   below, x = %-12s: |psi0 - (-A(Q^2)/2)| = %.1e, |psi1 - (-Q B(Q^2)/2)| = %.1e  [%.0f s]" %
                  (mp.nstr(x, 3), float(abs(ps0 - a0)), float(abs(ps1 - a1)), time.time() - t))
        except Exception as ex:
            print("   below, x = %s: %s" % (mp.nstr(x, 3), ex))


def part_d():
    print("\n(d) the level-60 sine matrix (40 digits)")
    mp.mp.dps = 40
    M = mp.matrix(59, 59)
    for a in range(1, 60):
        for b in range(1, 60):
            M[a - 1, b - 1] = mp.sqrt(mp.mpf(2) / 60) * mp.sin(PI * a * b / 60)
    def vec(d):
        v = mp.matrix(59, 1)
        for k, s in d.items():
            v[k - 1] = s
        return v
    u1 = vec({1: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1, 59: 1})
    u7 = vec({7: 1, 13: -1, 17: 1, 23: 1, 37: 1, 43: 1, 47: -1, 53: 1})
    B = mp.matrix(59, 2)
    for i in range(59):
        B[i, 0], B[i, 1] = u1[i], -u7[i]
    # coefficients of M B in the basis B (least squares) and the residual
    G = B.T * B
    Cf = mp.inverse(G) * (B.T * (M * B))
    res = c.mnorm(M * B - B * Cf)
    S = t28.Smat()
    print("   residual of the invariant subspace %.1e; |coefficients + S| = %.1e" % (float(res), float(c.mnorm(Cf + S))))
    cls = [1, 11, 19, 29, 31, 41, 49, 59]
    cls7 = [7, 13, 17, 23, 37, 43, 47, 53]
    good = []
    for signs in itertools.product((1, -1), repeat=8):
        if signs[0] != 1:
            continue
        u = vec(dict(zip(cls, signs)))
        Mu = M * u
        off = max(abs(Mu[k - 1]) for k in range(1, 60) if k not in cls and k not in cls7)
        ratios = [Mu[k - 1] / u[k - 1] for k in cls]
        on1 = max(abs(r - ratios[0]) for r in ratios)
        m7 = [abs(Mu[k - 1]) for k in cls7]
        if off < 1e-30 and on1 < 1e-30 and max(m7) - min(m7) < 1e-30:
            good.append(signs)
    print("   sign patterns u on {1, 11, 19, 29, 31, 41, 49, 59} (128 up to sign) with M u in span(u, a sign pattern on the"
          " classes of 49): %d: %s" % (len(good), good))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("\nrun time %.0f s" % (time.time() - T0))
