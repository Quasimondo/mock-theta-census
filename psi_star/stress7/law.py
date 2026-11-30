"""Priority 1, the freedom: every member of the families of Theorems 53, 55 (Corollaries I, J) and 57 must satisfy the
homogeneous law, and known solution + member must satisfy the full law with my own inhomogeneous terms:
 (a) E(Z) s^h(R) = rho+ E(Z) s^h(P) and y_{lam,sig} laws, at u with |Re u| up to 7 and Im u down to 0.03; control:
     principal powers of f instead of the convention of v68;
 (b) the sign-twist law N = G1(R) - M G1(P), G1 = t V-/2 + (W + E(Z) s^h) V+/2, with N, M from my round-4 quadratures;
 (c) Theorem 51's law for Y + E(Z) f^3 theta3 chi0 with N2 by my own period integral;
 (d) (W3), third line, for F33 + E(Z) theta3 chi0 f^{-16}, with my round-6 N3 (period integral of h3);
 (e) v69: (H) for E1(Z) u + E2(Z) Z ut, and Theorem 28 (i) for Phi~ + that, with N = my round-6 period integral P(tau).
Variables: u (Im u > 0), R = e^{pi i u}, P = e^{-pi i/u}; the sign-twist law in tau = -u as in round 6b."""
import sys
import time
from core7 import *

sys.path.insert(0, os.path.join(HERE, "..", "stress6"))
import p6_order3 as o3      # noqa: E402  round 6, own
import core6 as c6          # noqa: E402  round 6, own

EFUN = {"Z^7": lambda Z: Z ** 7, "e^{3Z}": lambda Z: mp.exp(3 * Z), "cos(5Z)": lambda Z: mp.cos(5 * Z),
        "Z^12-7Z^3+1": lambda Z: Z ** 12 - 7 * Z ** 3 + 1}
UPTS = [0.3 + 0.8j, -1.4 + 0.6j, -3.3 + 0.7j, 5.2 + 0.4j, 0.9 + 0.05j, -0.5 + 0.04j, 0.02 + 0.03j, 7 + 9j, 1 + 0.6j]


def rel(a, b):
    if hasattr(a, "rows"):
        return mp.nstr(mnorm(a - b) / max(mnorm(b), mnorm(a)), 3)
    return mp.nstr(abs(a - b) / max(abs(b), abs(a)), 3)


def part_a():
    mp.mp.dps = 30
    print("(a) homogeneous laws, 30 digits. Columns: Z(R) - Z(P); for each E: |E s^h(R) - rho+ E s^h(P)| relative;")
    print("    y_{lam,sig}(u) - sig (-iu)^{-1/2} y(-1/u) for (lam, sig) = (-1/6,-), (-1/8,-), (2/3,-), (0.3,+); principal-power control")
    for u in UPTS:
        u = mp.mpc(u)
        t0 = time.time()
        Zr, Zp = Zf(u), Zf(-1 / u)
        out = ["Z %s" % rel(Zr, Zp)]
        shr, shp, rp = sh(u), sh(-1 / u), rhoplus(u)
        for name, E in EFUN.items():
            out.append("%s %s" % (name, rel(E(Zr) * shr, rp * E(Zp) * shp)))
        ys = []
        for lam, sg in ((-mp.mpf(1) / 6, -1), (-mp.mpf(1) / 8, -1), (mp.mpf(2) / 3, -1), (mp.mpf(3) / 10, 1)):
            ys.append(rel(ylam(u, lam, sg), sg * mp.power(-I * u, -mp.mpf(1) / 2) * ylam(-1 / u, lam, sg)))
        out.append("y: " + ", ".join(ys))
        # control: principal power of f itself for lam = -1/8
        fpr = lambda uu: mp.power(weber(uu, 1)[0], 3)
        ctl = theta3(u) * chi0(u) * fpr(u) + mp.power(-I * u, -mp.mpf(1) / 2) * theta3(-1 / u) * chi0(-1 / u) * fpr(-1 / u)
        out.append("ctrl f^3 by powering f: %s" % mp.nstr(abs(ctl) / abs(theta3(u) * chi0(u) * fpr(u)), 2))
        fprin = lambda uu, a: mp.power(mp.exp(-PI * I * uu / 24) * poch(-mp.exp(PI * I * uu), mp.exp(2 * PI * I * uu)), a)
        ctl2 = theta3(u) * chi0(u) * mp.power(fprin(u, 1) ** 24, -mp.mpf(2) / 3)
        ctl2b = theta3(-1 / u) * chi0(-1 / u) * mp.power(fprin(-1 / u, 1) ** 24, -mp.mpf(2) / 3)
        out.append("ctrl (f^24)^{-2/3} principal, lam=2/3: %s" % mp.nstr(abs(ctl2 + mp.power(-I * u, -0.5) * ctl2b) / abs(ctl2), 2))
        print("   u = %-14s %s  [%.0f s]" % (mp.nstr(u, 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


def part_b():
    mp.mp.dps = 20
    print("\n(b) the full sign-twist law with W1 = W + E(Z) s^h, N, M from my round-4 quadratures (20 digits)")
    for tau in [0.3 - 0.6j, -1.6 - 0.5j, 1.7 - 0.4j, 3 - 4j, -0.5 - 0.1j, -0.9 - 1.4j]:
        tau = mp.mpc(tau)
        t0 = time.time()
        N, M = NM(tau)
        u = -tau
        R, P = mp.exp(PI * I * u), mp.exp(-PI * I / u)

        def G1(Rv, uu, E):
            return tR(Rv) * Vm(Rv) / 2 + (Wfun(Rv) + E(Zf(uu)) * sh(uu)) * Vp(Rv) / 2
        out = []
        for name, E in [("0", lambda Z: 0), ("Z^5", lambda Z: Z ** 5), ("e^{2Z}", lambda Z: mp.exp(2 * Z)), ("7", lambda Z: 7)]:
            out.append("E=%s %s" % (name, mp.nstr(mnorm(G1(R, u, E) - M * G1(P, -1 / u, E) - N) / mnorm(N), 3)))
        print("   tau = %-14s %s  [%.0f s]" % (mp.nstr(tau, 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


def N2_period(u):
    f = lambda y: g2(I * y) * mp.power(I * y + u, -mp.mpf(1) / 2) * I
    return k2() * mp.quad(f, [0, 0.25, 1, 4, 16, mp.inf])


def part_c():
    mp.mp.dps = 25
    print("\n(c) Theorem 51 / Corollary I: Y1 = R^{-1/8} m(-R) + E(Z) f^3 theta3 chi0; Y1(u) + c(u) Y1(-1/u) = N2(u) (25 digits)")
    for u in [0.3 + 0.8j, -1.4 + 0.6j, 2.6 + 0.5j, 0.5 + 0.07j, -6 + 2j]:
        u = mp.mpc(u)
        n2 = N2_period(u)
        c = mp.power(-I * u, -mp.mpf(1) / 2)
        Y = lambda uu: Rpow(uu, -mp.mpf(1) / 8) * frakm(-mp.exp(PI * I * uu))
        hom = lambda uu: weber(uu, 3)[0] * theta3(uu) * chi0(uu)
        out = []
        for name, E in [("0", lambda Z: 0), ("Z^3", lambda Z: Z ** 3), ("e^Z", mp.exp), ("Z^9", lambda Z: Z ** 9)]:
            Y1 = lambda uu: Y(uu) + E(Zf(uu)) * hom(uu)
            out.append("E=%s %s" % (name, rel(Y1(u) + c * Y1(-1 / u), n2)))
        print("   u = %-14s %s" % (mp.nstr(u, 3), "  ".join(out)))
        sys.stdout.flush()


def part_d():
    mp.mp.dps = 20
    print("\n(d) Corollary J: F33 + E(Z) theta3 chi0 f^{-16} in F33(u) + (-iu)^{-1/2} F33(-1/u) = N33(u), N33 my round-6 N3 (20 digits)")
    for u in [0.3 + 0.9j, -0.4 + 0.6j, 1.7 + 0.5j, -2.5 + 0.8j]:
        u = mp.mpc(u)
        n33 = o3.N3(u)[2]
        hom = lambda uu: theta3(uu) * chi0(uu) * weber(uu, -16)[0]
        out = []
        for name, E in [("0", lambda Z: 0), ("Z^2", lambda Z: Z ** 2), ("e^{-Z}", lambda Z: mp.exp(-Z))]:
            F = lambda uu: o3.F3(uu)[2] + E(Zf(uu)) * hom(uu)
            out.append("E=%s %s" % (name, rel(F(u) + mp.power(-I * u, -mp.mpf(1) / 2) * F(-1 / u), n33)))
        print("   u = %-14s %s" % (mp.nstr(u, 3), "  ".join(out)))
        sys.stdout.flush()


def part_e():
    mp.mp.dps = 25
    print("\n(e) v69: (H) v(u) = (-iu)^{-1/2} S v(-1/u) for E1(Z) u + E2(Z) Z ut; Theorem 28 (i) for Phi~ + v with")
    print("    N = my round-6 period integral (core6.P_up); 25 digits")
    S = Smat5()
    for u in [0.3 + 0.8j, -1.4 + 0.6j, 2.2 + 0.5j, 0.6 + 0.15j]:
        u = mp.mpc(u)
        t0 = time.time()
        gu, gm = gens(u), gens(-1 / u)
        Zu, Zm = Zf(u), Zf(-1 / u)
        c = mp.power(-I * u, -mp.mpf(1) / 2)
        Nv = c6.P_up(u)
        out = []
        for name, E1, E2 in [("(1,0)", 1, 0), ("(0,1)", 0, 1), ("(Z^3, e^Z)", lambda Z: Z ** 3, mp.exp)]:
            ev = lambda E, Z: E(Z) if callable(E) else E
            v = ev(E1, Zu) * gu[2] + ev(E2, Zu) * Zu * gu[3]
            vm = ev(E1, Zm) * gm[2] + ev(E2, Zm) * Zm * gm[3]
            hom = rel(v, c * S * vm)
            full = rel(t28.Phit(u) + v - c * S * (t28.Phit(-1 / u) + vm), Nv)
            out.append("%s: H %s, Thm 28 %s" % (name, hom, full))
        print("   u = %-14s %s  [%.0f s]" % (mp.nstr(u, 3), "  ".join(out), time.time() - t0))
        sys.stdout.flush()


import t28   # noqa: E402  round 4 (Phit)

if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e}[sys.argv[1]]()
