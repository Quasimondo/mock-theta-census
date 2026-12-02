"""Round 12a, Priority 2: Theorem 88 of v87 (the pair, c0 = -x/2 of Theorem 89: y = -q^{1/2}, E = Q^{1/2}, wt = -1), direction by
direction off the lattice; the wrong pairing nu -> 1/nu (Theorem 84 as written, beta -> beta/u) as control, with the smallest failure
margin found; and v87's continued relation of the kernel integral (Lemma P56 at c0 = -x/2) at a new x. Own code (t89.py)."""
import sys
import mpmath as mp
from t89 import Pt, el, I, PI


def main():
    mp.mp.dps = 30
    print("(a) Theorem 88: |f_mu - Phi[g_nu]|/|f_mu| and the control with 1/nu, per (z, alpha); 30 digits")
    margins = []
    for x in (mp.mpc(0.3, -0.6), mp.mpc(-1.1, -0.4), mp.mpc(0.9, -1.3)):
        pt = Pt(x, -x / 2)
        for a, lab in ((mp.mpc(0.45, -0.1), "generic"), (mp.mpc(0.21, 0.37), "generic"), (mp.mpc(0.77, 0.2), "generic"),
                       (mp.mpf("0.5") + mp.mpc(0.01, 0.005), "1e-2 from z = -1"), (mp.mpf("0.5") + x + mp.mpc(0.001, 0), "1e-3 from z = -1/Q")):
            z = mp.exp(2 * PI * I * a)
            rows = pt.rows(a)
            out = []
            for alpha in (mp.mpc(0.2, 0.1), mp.mpc(-0.33, 0.27), mp.mpc(0.48, 0.03)):
                mu, nu = mp.exp(2 * PI * I * alpha), mp.exp(2 * PI * I * alpha / x)
                L = pt.f(z, mu)
                good = abs(L - pt.Phi_y(a, lambda w: pt.g(w, nu), rows)) / abs(L)
                bad = abs(L - pt.Phi_y(a, lambda w: pt.g(w, 1 / nu), rows)) / abs(L)
                margins.append((bad, x, a, alpha))
                out.append("alpha = %s: %s / %s" % (mp.nstr(alpha, 3), mp.nstr(good, 3), mp.nstr(bad, 3)))
            print("   x = %-11s a = %-14s (%s): %s %s" % (mp.nstr(x, 3), mp.nstr(a, 4), lab, "; ".join(out), el()))
            sys.stdout.flush()
    margins.sort(key=lambda t: t[0])
    print("   smallest failure margins of the wrong pairing: " + "; ".join("%s at x = %s, a = %s, alpha = %s" % (mp.nstr(m, 3), mp.nstr(xx, 3),
          mp.nstr(aa, 4), mp.nstr(al, 3)) for m, xx, aa, al in margins[:4]))
    print("\n(b) v87's relation of the kernel integral (Lemma P56 at c0 = -x/2): |L_R j0 - 1| at a new x")
    for x in (mp.mpc(1.3, -0.25), mp.mpc(-2.2, -0.9)):
        pt = Pt(x, -x / 2)
        for a in (mp.mpc(0.37, 0.05), mp.mpc(-0.6, 0.3)):
            z = mp.exp(2 * PI * I * a)
            r0, r1, r2 = pt.rows(a), pt.rows(a + x), pt.rows(a + 2 * x)
            Lj = r0[0] - (z / pt.Q) * r1[0] - pt.E * (z / pt.Q ** 2) * r2[0]
            print("   x = %-11s a = %-12s |L j0 - 1| = %s (|j0| = %s) %s" % (mp.nstr(x, 3), mp.nstr(a, 3), mp.nstr(abs(Lj - 1), 3), mp.nstr(abs(r0[0]), 3), el()))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
