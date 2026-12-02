"""Round 11, Priority 1 (Corollary 3 of v95 near the real axis; q-series and cone sums only, no integrals):
Psi_up(x) = G+(x) - x^{-1} N G+(-1/x) above the axis, Psi_dn(x) = -f(x) + x^{-1} N f(-1/x) below (f from the cone sums).
 - continuity across the positive axis: |Psi_up(r + i eps) - Psi_dn(r - i eps)| for eps = 0.2, 0.1, 0.05, 0.025 (should be O(eps));
   and the extrapolation of Psi_up from Im x = eps_k (k = 1..m nodes) to Im x = -eps0, compared with Psi_dn, with a node-halving test
 - the cut (-inf, 0]: the same difference at x = -r +- i eps; a jump that does not go to 0 marks the cut
 - control: Psi_dn with +f"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mpmath as mp          # noqa: E402
import law11 as L            # noqa: E402

PI = mp.pi


def Psi_up(x):
    _, _, N, _ = L.consts()
    return L.Gplus(x) - N * L.Gplus(-1 / x) / x


def Psi_dn(x, sign=-1):
    _, _, N, _ = L.consts()
    return sign * L.fvec(x) + N * L.fvec(-1 / x) / x


def extrap(r, eps0, m, h):
    """Lagrange extrapolation in t = Im x from nodes t_k = eps0 + k h (k = 0..m-1) above the axis to t = -eps0"""
    ts = [eps0 + k * h for k in range(m)]
    vals = [Psi_up(mp.mpc(r, t)) for t in ts]
    t0 = -eps0
    out = mp.matrix(2, 1)
    for i, ti in enumerate(ts):
        w = mp.mpf(1)
        for j, tj in enumerate(ts):
            if j != i:
                w *= (t0 - tj) / (ti - tj)
        out += w * vals[i]
    return out


def main():
    mp.mp.dps = 30
    print("(a) |Psi_up(r + i eps) - Psi_dn(r - i eps)| (max norm); control with +f at eps = 0.05")
    for r in (mp.mpf("0.4"), mp.mpf(1), mp.mpf("2.5"), mp.mpf("-0.7"), mp.mpf(-1), mp.mpf("-2.5")):
        row = []
        for eps in ("0.2", "0.1", "0.05", "0.025"):
            e = mp.mpf(eps)
            try:
                row.append(mp.nstr(mp.mnorm(Psi_up(mp.mpc(r, e)) - Psi_dn(mp.mpc(r, -e)), 1), 3))
            except RuntimeError:
                row.append("n/a (Im(-1/x) too small for the cone sums to Q^900)")
        e = mp.mpf("0.05")
        try:
            Psi_dn(mp.mpc(r, -mp.mpf("0.025")))
        except RuntimeError:
            print("   r = %5s: eps = 0.2, 0.1, 0.05, 0.025: %s" % (mp.nstr(r, 3), ", ".join(row)))
            continue
        ctl = mp.nstr(mp.mnorm(Psi_up(mp.mpc(r, e)) - Psi_dn(mp.mpc(r, -e), +1), 1), 3)
        print("   r = %5s: eps = 0.2, 0.1, 0.05, 0.025: %s; control %s; |Psi_dn(r - 0.025i)| %s" %
              (mp.nstr(r, 3), ", ".join(row), ctl, mp.nstr(mp.mnorm(Psi_dn(mp.mpc(r, -mp.mpf("0.025"))), 1), 3)))
        sys.stdout.flush()
    print("\n(b) extrapolation of Psi_up from m nodes Im x = 0.1 + k h to Im x = -0.1, against Psi_dn(r - 0.1i); node halving (m, h) -> (2m-1, h/2)")
    for r in (mp.mpf("0.7"), mp.mpf(1), mp.mpf("1.6"), mp.mpf("-0.7"), mp.mpf("-1.6")):
        ref = Psi_dn(mp.mpc(r, -mp.mpf("0.1")))
        e1 = extrap(r, mp.mpf("0.1"), 12, mp.mpf("0.04"))
        e2 = extrap(r, mp.mpf("0.1"), 23, mp.mpf("0.02"))
        print("   r = %5s: |extrap - Psi_dn| %s (12 nodes), %s (23 nodes); halving test %s" %
              (mp.nstr(r, 3), mp.nstr(mp.mnorm(e1 - ref, 1), 3), mp.nstr(mp.mnorm(e2 - ref, 1), 3), mp.nstr(mp.mnorm(e1 - e2, 1), 3)))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
