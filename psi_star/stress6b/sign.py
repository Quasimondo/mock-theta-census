"""Priority 1: the sign twist below the axis with my own N, M (round-4 quadratures of the kernel and state integrals,
independent of Theorems 20, 37, 38). At each tau (Im tau < 0), R = e^{-pi i tau}, P = R~ = e^{pi i/tau}, powers
R^a = e^{-pi i a tau}, P^a = e^{pi i a/tau}; c(tau) = e^{pi i/4} tau^{-1/2} principal (the branch v57 uses):
 eig+/-  : |M V+-(P) - rho+- V+-(R)| / |rho V(R)|, rho+ = i c (R/P)^{1/6}, rho- = c (R/P)^{1/6}
 S1      : |N + M N' - t(R) V-(R)| / |N + M N'|           (Theorem 45)
 n-      : |n- - (t(R) - rho- t(P))/2| / |n-|             (Theorem 41/45, N = n+ V+ + n- V-)
 T       : |n+ + rho+ n+'| / |n+|                          (Observation T of v39)
 S2      : n+ against s0(R)/2 - rho+ s0(P)/2 + R^{1/8}(-R;R^2) k2 Pi2(tau)/2, Pi2 by own quadrature   (v57 S2 / Thm 52)
 T50     : |N - G(R) + M G(P)| / |N|, G = t V-/2 + [s0 + (-R;R^2) m(1,-R,-1)] V+/2           (Theorem 50)
 T39     : the same with y = mu(-R)/4 - A(R) (Theorem 39's Y; equal to m(1,-R,-1) by Andrews' relation + (AL))
 princ   : T50 with principal powers R^{1/6}, P^{1/6} (only where it differs: the branch pitfall)
"""
import sys
import time
from core import *


def rel(a, b):
    return mp.nstr(mnorm(a - b) / mnorm(b), 3) if hasattr(a, "rows") else mp.nstr(abs(a - b) / abs(b), 3)


def run(points, dps=20, nm=None):
    nm = nm or NM
    mp.mp.dps = dps
    print(__doc__)
    print("dps = %d" % dps)
    for tau in points:
        tau = mp.mpc(tau)
        t0 = time.time()
        try:
            N, M = nm(tau)
            Np, Mp = nm(-1 / tau)
        except Exception as ex:   # noqa: BLE001
            print("   tau = %-14s N, M: %s" % (mp.nstr(tau, 4), str(ex)[:60]))
            sys.stdout.flush()
            continue
        R, P = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
        Rp = lambda a: mp.exp(-PI * I * a * tau)
        Pp = lambda a: mp.exp(PI * I * a / tau)
        c, cp = ctau(tau), ctau(-1 / tau)
        rp, rm = I * c * Rp(mp.mpf(1) / 6) / Pp(mp.mpf(1) / 6), c * Rp(mp.mpf(1) / 6) / Pp(mp.mpf(1) / 6)
        # at -1/tau the roles of R and P exchange
        rpp, rmp = I * cp * Pp(mp.mpf(1) / 6) / Rp(mp.mpf(1) / 6), cp * Pp(mp.mpf(1) / 6) / Rp(mp.mpf(1) / 6)
        VpR, VmR, VpP, VmP = Vp(R), Vm(R), Vp(P), Vm(P)
        out = []
        out.append("eig+ %s" % rel(M * VpP, rp * VpR))
        out.append("eig- %s" % rel(M * VmP, rm * VmR))
        out.append("rho-rho-'+1 %s" % mp.nstr(abs(rm * rmp + 1), 2))
        X = N + M * Np
        tr, tp = tR(R), tR(P)
        out.append("S1 %s" % rel(X, tr * VmR))
        B = mp.matrix([[VpR[0], VmR[0]], [VpR[1], VmR[1]]])
        npl, nmi = mp.lu_solve(B, N)
        Bp = mp.matrix([[VpP[0], VmP[0]], [VpP[1], VmP[1]]])
        nplp, nmip = mp.lu_solve(Bp, Np)
        out.append("n- %s" % rel(nmi, (tr - rm * tp) / 2))
        out.append("T %s" % mp.nstr(abs(npl + rp * nplp) / abs(npl), 3))
        s0r, s0p = s0R(R), s0R(P)
        eR = poch(-R, R * R)
        s2 = s0r / 2 - rp * s0p / 2 + Rp(mp.mpf(1) / 8) * eR * k2() * Pi2(tau) / 2
        out.append("S2 %s" % rel(npl, s2))
        eP = poch(-P, P * P)
        GR = tr * VmR / 2 + (s0r + eR * frakm(-R)) * VpR / 2
        GP = tp * VmP / 2 + (s0p + eP * frakm(-P)) * VpP / 2
        out.append("T50 %s" % rel(GR - M * GP, N))
        yR = mu2(-R) / 4 - A2(R)
        yP = mu2(-P) / 4 - A2(P)
        GR2 = tr * VmR / 2 + (s0r + eR * yR) * VpR / 2
        GP2 = tp * VmP / 2 + (s0p + eP * yP) * VpP / 2
        out.append("T39 %s" % rel(GR2 - M * GP2, N))
        # principal powers in rho (only the factor (R/P)^{1/6} matters in M V(P) = rho V(R))
        rmpr = c * mp.power(R, mp.mpf(1) / 6) / mp.power(P, mp.mpf(1) / 6)
        if abs(rmpr - rm) > 1e-10 * abs(rm):
            out.append("princ: eig- %s" % rel(M * VmP, rmpr * VmR))
        print("   tau = %-16s |R| = %.3f |P| = %.3f  %s  [%.0f s]" % (mp.nstr(tau, 4), float(abs(R)), float(abs(P)),
              "  ".join(out), time.time() - t0))
        sys.stdout.flush()


PTS = {
    "a": [0.3 - 0.6j, -0.2 - 0.5j, 0.7 - 0.9j, 0.5 - 0.05j, 1.5 - 0.06j, 2 - 0.1j, -0.5 - 0.1j, -2 - 0.15j, -1 - 0.08j],
    "b": [0.05 - 0.05j, -0.04 - 0.06j, 0.02 - 0.1j, 3 - 4j, -5 - 2j, 8 - 1j, -8 - 1.5j, 12 - 0.5j],
    "c": [1.7 - 0.4j, -1.6 - 0.5j, -3.2 - 0.8j, 2.5 - 0.3j, -1.2 - 0.3j, 4.5 - 2j, -0.9 - 1.4j, 0.1 - 3j],
}

def NM37(tau):
    """N, M from my implementation of Theorems 37, 38 (p3.py; each tested against quadrature there), for points where
    the round-4 lines are too long (near the real axis). N = nu (J(a1/b), J((a1+tau)/b)) with the kernel
    1/(1 - e^{2 pi s/b}) (c0 = -tau/2, w~ = -1), M = nu [I((a1-1)/b), -p I(a1/b); I((a1+tau-1)/b), -p I((a1+tau)/b)]."""
    import thm3738 as p3
    tau = mp.mpc(tau)
    b = c4.sqrtp(tau)
    nu = (I / b) * c4.qpow(tau, mp.mpf(1) / 48) * c4.ppow(tau, -mp.mpf(1) / 24)
    a1 = (1 + tau) / 2
    p = c4.ppow(tau, 1)
    c0 = -tau / 2
    J = lambda aa1: p3.thm38(tau, aa1 + c0, c0)
    Iv = lambda aa: p3.thm37(tau, aa)[1]
    N = mp.matrix([nu * J(a1), nu * J(a1 + tau)])
    M = nu * mp.matrix([[Iv(a1 - 1), -p * Iv(a1)], [Iv(a1 + tau - 1), -p * Iv(a1 + tau)]])
    return N, M


PTS["d"] = [1.5 - 0.06j, 2 - 0.1j, 0.5 - 0.02j, -0.5 - 0.03j, -2 - 0.05j, -1 - 0.02j, 0.9 - 0.01j, 8 - 0.3j]

if __name__ == "__main__":
    if sys.argv[1] == "d":
        print("(d) points near the real axis, with N, M from my Theorems 37, 38 (thm3738.py) instead of the round-4 lines")
        run(PTS["d"], int(sys.argv[2]) if len(sys.argv) > 2 else 20, nm=NM37)
    else:
        run(PTS[sys.argv[1]], int(sys.argv[2]) if len(sys.argv) > 2 else 20)

