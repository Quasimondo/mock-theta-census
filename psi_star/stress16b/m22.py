"""Round 16b, block 8 (Priority 3): Observation M22 (v115) (i), (iii) at new cusps, as a measurement with a control.
G'(e) (Lemma P95 (iv) form of v114, my flint double sum from ray01.py) at p = e(h/k) e^{-t}, radial, t = 0.04 ... 0.01;
fit log|G'(e)| = (pi^2/6) x/(k^2 t) + b log t + c by least squares in (x, b, c) on five t with k^2 t = 0.08 ... 0.02.
New odd cusps h/k = 2/9, 4/11 (M22 (i): x = 0.300); new even cusps 1/18, 5/12 (M22 (iii), e = -1: x = 1.000).
"""
import sys, time
import mpmath as mp
from flint import acb, arb
from ray01 import Gp_sum, setprec, to_mp

T0 = time.time()


def Gp(p, eps, D):
    setprec(D)
    pa = acb(arb(mp.nstr(p.real, D + 5)), arb(mp.nstr(p.imag, D + 5)))
    v, big = Gp_sum(eps, pa, D)
    return to_mp(v), big


def fit(h, k, eps, ts):
    rows = []
    for t in ts:
        mp.mp.dps = 40
        p = mp.exp(2j * mp.pi * mp.mpf(h) / k) * mp.exp(-t)
        v1, big = Gp(p, eps, 30)
        dig = float(abs(big).mid().log()) / 2.3026
        D = int(30 + max(0, dig))
        v1, _ = Gp(p, eps, D)
        v2, _ = Gp(p, eps, D + 15)
        mp.mp.dps = 40
        rows.append((t, mp.log(abs(v2)), abs(v1 - v2) / abs(v2)))
    A = mp.matrix([[mp.pi ** 2 / 6 / (k * k * t), mp.log(t), 1] for t, _, _ in rows])
    y = mp.matrix([l for _, l, _ in rows])
    sol = mp.lu_solve(A.T * A, A.T * y)
    return sol, max(r[2] for r in rows)


def main():
    print("== 16b.8 Observation M22 (v115) at new cusps (measurement) ==")
    cs = [mp.mpf(s) for s in ("0.08", "0.06", "0.045", "0.03", "0.02")]       # k^2 t
    for h, k, epss, claim in ((2, 9, (1, -1), "x = 0.300"), (4, 11, (1, -1), "x = 0.300"), (1, 18, (-1,), "x = 1.000"), (5, 12, (-1,), "x = 1.000"),
                                   (5, 12, (1,), "x = 0.7143, b = -0.50: the other sign, a control for the even law")):
        for eps in epss:
            tk = [c / k ** 2 for c in cs]              # heights scaled like 1/k^2: k^2 t = 0.08 ... 0.02
            sol, prec = fit(h, k, eps, tk)
            print("  h/k = %d/%d, e = %+d: x = %s, b = %s, c = %s (claim %s); two precisions agree to %.0e   [%.0f s]" % (
                h, k, eps, mp.nstr(sol[0], 5), mp.nstr(sol[1], 3), mp.nstr(sol[2], 3), claim, float(prec), time.time() - T0))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
