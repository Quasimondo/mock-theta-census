"""Priority 5 (v51, v52): Theorem 33, Lemma P3, Corollary B, Lemma P5, Theorem 34 at the edges, own code only.
Methods: K = round-4 kernel integrals (stress4/t28.N_kernel, own Euler-Maclaurin/quadrature of the kernel), Q = own quadrature
of the period integral with the root continued by hand (core6.P_up, P_left_cut), L = Lemma P3 (ii) by theta series,
S = q-series (above the axis only)."""
import signal
import sys
import time
from core6 import *


class TO(Exception):
    pass


def _alarm(*a):
    raise TO()


signal.signal(signal.SIGALRM, _alarm)


def timed(f, *a, lim=900):
    signal.alarm(lim)
    t = time.time()
    try:
        v = f(*a)
        return v, time.time() - t
    except TO:
        return None, lim
    except Exception as ex:   # noqa: BLE001
        return ("ERR " + str(ex)[:60]), time.time() - t
    finally:
        signal.alarm(0)


def rel(a, b):
    if isinstance(a, tuple):
        return a[0] + ":" + rel(a[1], b)
    if a is None or b is None or isinstance(a, str) or isinstance(b, str):
        return "n/a"
    return mp.nstr(mnorm(a - b) / mnorm(b), 3)


def P_quad(tau):
    """own: imaginary axis with the root continued by hand, plus twice the cut integral (termwise) when Re, Im tau < 0;
    the sign of the cut term was fixed at tau = -1 - i against a ray path (6e-14 vs 2.0 for the other sign), and the cut
    integral by quadrature agrees with its termwise value there to 7e-13 (quadrature-limited)"""
    return kappa() * Pi_any("hat", tau)


def part_a():
    print("(a) Theorem 33, N = P; and Lemma P3 (ii) below the axis.  dps = %d" % mp.mp.dps)
    print("    sign of the cut term in P_left_cut fixed at tau = -1 - i against a ray path (diff 6e-14, other sign 2.0)")
    pts = [(-2, 0.02), (-2, -0.02), (-0.5, 0.01), (-0.5, -0.01), (-8, 0.1), (-8, -0.1), (0.5, -0.01), (3, -0.05),
           (0.01, 0.01), (0.01, -0.01), (30, 40), (-30, 40), (30, -40), (-30, -40), (-1, -1e-3), (-1, 1e-3),
           (-2, -0.3), (-2, -0.6), (-0.5, -0.1), (-0.5, -0.25), (-8, -1), (-8, -3)]
    for re_, im_ in pts:
        tau = mp.mpc(re_, im_)
        k, tk = timed(t28.N_kernel, tau)
        if (k is None or isinstance(k, str)) and im_ > 0:
            k, tk = timed(t28.N_series, tau)
            k = ("S", k)
        q, tq = timed(P_quad, tau)
        line = "   tau = %-14s |P| = %-9s  K vs Q: %-9s" % (mp.nstr(tau, 4), mp.nstr(mnorm(q), 4) if not (q is None or isinstance(q, str)) else str(q)[:20], rel(k, q))
        if im_ < 0:
            l, tl = timed(P_below_P3, tau)
            line += "  L vs Q: %-9s L vs K: %-9s" % (rel(l, q), rel(l, k))
        line += "  [%.0f s, %.0f s]" % (tk, tq)
        print(line)
        sys.stdout.flush()


def part_c():
    print("\n(c) Corollary B: H = Phi~ - R; S-law, T-law, d/d(tau-bar) by central differences (h = 1e-6).  dps = %d" % mp.mp.dps)
    T = mp.diag([mp.exp(-PI * I / 60), mp.exp(-49 * PI * I / 60)])
    for tau in [mp.mpc(0, 1), mp.mpc(0.3, 0.9), mp.mpc(-0.45, 0.95), mp.mpc(0.2, 0.25), mp.mpc(-0.9, 0.3), mp.mpc(0.1, 3)]:
        H = Hhat(tau)
        Hs = Hhat(-1 / tau)
        sl = rel(mp.power(-I * tau, -mp.mpf(1) / 2) * Smat() * Hs, H)
        tl = rel(Hhat(tau + 2), T * H)
        h = mp.mpf(10) ** -6
        dx = (Hhat(tau + h) - Hhat(tau - h)) / (2 * h)
        dy = (Hhat(tau + I * h) - Hhat(tau - I * h)) / (2 * h)
        dbar = (dx + I * dy) / 2
        g = ghat(tau)
        claim = -kappa() * mp.power(2 * I * mp.im(tau), -mp.mpf(1) / 2) * mp.matrix([mp.conj(g[0]), mp.conj(g[1])])
        print("   tau = %-12s S-law %-9s T-law %-9s dbar %-9s (|dbar| = %s; the holomorphic Phi~ alone: S-law %s)" %
              (mp.nstr(tau, 3), sl, tl, rel(dbar, claim), mp.nstr(mnorm(claim), 3),
               rel(mp.power(-I * tau, -mp.mpf(1) / 2) * Smat() * Phit(-1 / tau), Phit(tau))))
        sys.stdout.flush()


def part_d():
    print("\n(d) Theorem 34 below the axis.  dps = %d" % mp.mp.dps)
    print("    T34-2: second equality, 2 kappa c0 S Y(-1/x) = -(Theta_B, Theta_A)(4x), with Y = E - Pi^rho (Re x > 0; E termwise,")
    print("           Pi^rho by quadrature on the imaginary axis with the branch 0 < arg < 2 pi);")
    print("    psi:   psi° from the round-4 kernel/state formula with the other side (A, B)/2 of phi, vs -A(Q^2)/2, -Q B(Q^2)/2")
    print("           (independent of Y, E, Pi; relative errors of psi0, psi1)")
    for x in [mp.mpc(0.5, -0.05), mp.mpc(2, -0.1), mp.mpc(-0.5, -0.05), mp.mpc(-2, -0.1), mp.mpc(0.02, -0.02),
              mp.mpc(-0.02, -0.02), mp.mpc(3, -4), mp.mpc(-3, -4), mp.mpc(0.6, -0.5), mp.mpc(0.5, -0.01), mp.mpc(-0.5, -0.01)]:
        tp = -1 / x
        th = ThetaAB(4 * x)
        claim = mp.matrix([th[1], -th[0]])     # Theta^AB = (Theta_A, -Theta_B)  ->  -(Theta_B, Theta_A)
        out = "   x = %-12s" % mp.nstr(x, 3)
        if mp.re(x) > 0:
            pr, _ = timed(Pi_rho, tp)
            if pr is not None and not isinstance(pr, str):
                Y = cut_termwise(ThetaAB, tp) - pr
                out += " T34-2 %-9s" % rel(2 * kappa() * c0x(x) * Smat() * Y, claim)
        else:
            out += " T34-2 %-9s" % "(Re x<0)"
        ps, tps = timed(lambda: x_block.psi_formula(x, True), lim=1500)
        if ps is None or isinstance(ps, str):
            out += " psi %s" % str(ps)[:30]
        else:
            Q = mp.exp(-2 * PI * I * x)
            a0 = -x_block.Aser(Q ** 2, x_block.chiA, 1) / 2
            a1 = -Q * x_block.Aser(Q ** 2, x_block.chiB, 49) / 2
            out += " psi %-9s %-9s" % (mp.nstr(abs(ps[0] - a0) / abs(a0), 3), mp.nstr(abs(ps[1] - a1) / abs(a1), 3))
        out += " [%.0f s]" % tps
        print(out)
        sys.stdout.flush()


def part_d2():
    print("\n(d2) Lemma P5 (i) above the axis and continuity across the positive real axis: M from kernel integrals (K) vs")
    print("     2 kappa c0 S Pi(-1/x) (above) and 2 kappa c0 S [E - Y](-1/x) (below), at x = a +- i eps.  dps = %d" % mp.mp.dps)
    for a, eps in [(0.5, 0.05), (2, 0.1), (0.05, 0.02), (-0.5, 0.05), (-2, 0.1), (0.5, 0.01), (-0.5, 0.01), (0.6, 0.5), (-3, 4)]:
        for sg in (1, -1):
            x = mp.mpc(a, sg * eps)
            Mk, tk = timed(M_kernel, x)
            if (Mk is None or isinstance(Mk, str)) and sg > 0:
                Mk, tk = timed(M_series, x)
                print("   (kernel integral failed at %s: M from the q-series by Theorem 16 instead)" % mp.nstr(x, 3))
            tp = -1 / x
            v, tv = timed(Pi_any, "AB", tp)       # first sheet at -1/x (P5 (i) above; below this is NOT M: other sheet)
            w, tw = timed(Pi_any, "AB", 4 * x)    # Lemma P6 (ii)
            out = "   x = %-14s |M| = %-9s" % (mp.nstr(x, 3), mp.nstr(mnorm(Mk), 4) if Mk is not None and not isinstance(Mk, str) else str(Mk)[:20])
            out += " P6: %-9s" % rel(Mk, 2 * kappa() * J0 * w)
            if sg > 0:
                out += " P5(i): %-9s" % rel(Mk, 2 * kappa() * c0x(x) * Smat() * v)
            else:
                out += " first sheet at -1/x (should differ): %-9s" % rel(Mk, 2 * kappa() * c0x(x) * Smat() * v)
                if mp.re(x) > 0:
                    pr, _ = timed(Pi_rho, tp)
                    out += " P5 via Pi^rho: %-9s" % rel(Mk, 2 * kappa() * c0x(x) * Smat() * pr)
                E = cut_termwise(ThetaAB, tp)
                for nsub in (4, 64):
                    Y, _ = timed(Y_seg_n, tp, nsub)
                    out += " P5(ii) Y[%d]: %-9s" % (nsub, rel(Mk, 2 * kappa() * c0x(x) * Smat() * (E - Y)) if Y is not None and not isinstance(Y, str) else str(Y)[:9])
            print(out)
            sys.stdout.flush()


import x_block       # noqa: E402  (round-4, own)
c4b = x_block.c


def M_series(x):
    """above the axis only: M = 2 c0 S Phi-hat - Psi-hat (Theorem 16 of v24, tested in round 4), from the q-series"""
    x = mp.mpc(x)
    qa = lambda a: mp.exp(2 * PI * I * x * a)
    pa = lambda a: mp.exp(-PI * I * a / x)
    s0, s1 = x_block.psi_series(qa(1))
    f0, f1 = t28.phi01(-pa(1))
    Psi = mp.matrix([2 * qa(mp.mpf(11) / 60) * s1, 2 * qa(-mp.mpf(1) / 60) * s0])
    Phi = mp.matrix([pa(-mp.mpf(1) / 120) * f0, pa(-mp.mpf(49) / 120) * f1])
    return 2 * c0x(x) * Smat() * Phi - Psi


def M_kernel(x):
    """M = (2i q^{11/60} P J(1/b), 2i q^{29/60} P J(b + 1/b)), kernel integrals of type y = -q (round-4 kernel_integral)"""
    x = mp.mpc(x)
    b = c4b.sqrtp(x)
    P = c4b.c3.Pfac(x)
    J = lambda v: c4b.kernel_integral(v, mp.mpf(1), x / 2, x, 0)
    return mp.matrix([2 * I * c4b.qpow(x, mp.mpf(11) / 60) * P * J(1 / b), 2 * I * c4b.qpow(x, mp.mpf(29) / 60) * P * J(b + 1 / b)])


if __name__ == "__main__":
    mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    {"a": part_a, "c": part_c, "d": part_d, "d2": part_d2}[sys.argv[1]]()
