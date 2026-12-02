"""Priority 1 (f): v51 Theorem 33 (N = P) directly below the negative real axis, |Im tau| < 0.1, where round 6 had no independent N.
N(tau) = (i/b) p^{-1/24} (q^{1/60} J(1/b), q^{19/60} J(b + 1/b)) (round 4's t28.N_kernel), J the kernel integral with the kernel
1/(1 - e^{2 pi s/b}), here by two new routes:
  T: my Theorem 38 (round 6b, thm3738.thm38 with c0 = -tau/2, i.e. weight -1),
  Q: direct quadrature along b(L* - 0.25 i) (round 6b, thm3738.quad_line with wt = -1; the kernel has a pole at 0, on L*;
     the shifted line was chosen at tau = -2 - 0.3i against round 4: 6e-16 there, the line +0.25 i gives 2.3);
P(tau): round 6's period integral (core6.P_quad: imaginary axis + cut, root continued by hand), and Lemma P3 (ii) by theta series.
Validation where round 4's kernel integrals still work (K)."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
sys.path.insert(0, os.path.join(HERE, "..", "stress6"))
import thm3738 as T          # noqa: E402
import core6 as C6           # noqa: E402
import mpmath as mp          # noqa: E402
c4 = C6.c4
t28 = C6.t28
I = mp.mpc(0, 1)
T0 = time.time()
QPTS = []


def N_route(tau, how):
    b = c4.sqrtp(tau)
    pre = (I / b) * c4.ppow(tau, -mp.mpf(1) / 24)
    if how == "T":
        c0 = -tau / 2
        J0 = T.thm38(tau, 1 + c0, c0)
        J1 = T.thm38(tau, tau + 1 + c0, c0)
    else:
        J0 = T.quad_line(1 / b, tau, wt=mp.mpf(-1), eta=-0.25)
        J1 = T.quad_line(b + 1 / b, tau, wt=mp.mpf(-1), eta=-0.25)
    return mp.matrix([pre * c4.qpow(tau, mp.mpf(1) / 60) * J0, pre * c4.qpow(tau, mp.mpf(19) / 60) * J1])


def rel(a, b):
    try:
        return mp.nstr(C6.mnorm(a - b) / C6.mnorm(b), 3)
    except Exception:            # noqa: BLE001
        return "-"


def main():
    mp.mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    print("Theorem 33 below the negative real axis (digits per point: the loss near the axis is cancellation, see the 20-digit run in the report). N by T (Theorem 38) and Q (quadrature along b L*); P by round 6's (the second routes Q and P at the validation point only)")
    print("period integral (P) and by Lemma P3 (L); K = round 4's kernel integrals where they converge (validation rows)")
    global QPTS
    QPTS = [(-2, -0.3)]     # the slow second routes (quadrature, period integral) only here (at -2 - 0.02i the quadrature did not finish in 40 min)
    pts = [(-2, -0.3, 20), (-0.5, -0.1, 20), (-2, -0.05, 30), (-2, -0.02, 35), (-0.5, -0.01, 35), (-8, -0.05, 35), (-0.3, -0.03, 35),
           (-1.5, -0.005, 40), (-4, -0.01, 40), (-20, -0.08, 40), (-0.05, -0.002, 50), (-1, -0.001, 80)]
    for re_, im_, dps in pts:
        mp.mp.dps = dps
        tau = mp.mpc(re_, im_)
        t0 = time.time()
        out = {}
        tm = {}
        for how in (("T", "Q") if (re_, im_) in QPTS else ("T",)):
            t1 = time.time()
            try:
                out[how] = N_route(tau, how)
            except Exception as ex:      # noqa: BLE001
                out[how] = None
                print("      %s failed: %s" % (how, str(ex)[:60]))
            tm[how] = time.time() - t1
        out.setdefault("Q", None)
        Pq = None
        if (re_, im_) in QPTS:
            try:
                Pq = C6.kappa() * C6.Pi_any("hat", tau)
            except Exception:            # noqa: BLE001
                Pq = None
        Pl = C6.P_below_P3(tau)
        K = None
        if im_ <= -0.1:
            try:
                K = t28.N_kernel(tau)
            except Exception:            # noqa: BLE001
                K = None
        cells = ["T vs P3 %s" % rel(out["T"], Pl) if out["T"] is not None else "T -",
                 "Q vs P3 %s" % rel(out["Q"], Pl) if out["Q"] is not None else "Q -",
                 "T vs Q %s" % rel(out["T"], out["Q"]) if out["T"] is not None and out["Q"] is not None else "",
                 "P(period) vs P3 %s" % rel(Pq, Pl) if Pq is not None else "P -"]
        if K is not None:
            cells.append("K vs P3 %s" % rel(K, Pl))
        print("   tau = %-16s (%d digits) |N| %s: %s [T %.0f s, total %.0f s]" % (mp.nstr(tau, 4), dps, mp.nstr(C6.mnorm(Pl), 4), "; ".join(c for c in cells if c),
              tm.get("T", 0), time.time() - t0))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
