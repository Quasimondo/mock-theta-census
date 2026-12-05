"""Round 14a, block 3: Lemma P90 (v110, as corrected in v124).

 a  (i) |(v;q)_inf| >= delta^2 |q|^{1/2} (|q|;|q|)^2 exp((log+|v|)^2/(2 log(1/|q|))) on a grid of
    (q, v), including v next to the zeros q^{-n}; the minimum of LHS/RHS
 b  (ii) the conclusion: h(R) = log|F(y)| + c1 |y|^2 + 2 log rho along rays at angles psi .. pi - psi,
    inside and outside the cone of poles; h must grow at most linearly
 c  in region (b): delta >= c rho, the minimum of delta/rho near the poles
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, I, PI, qpoch_e

mp.mp.dps = 25


def block_a():
    print("== 14a.3a Lemma P90 (i) on a grid ==")
    worst = mpf(10) ** 9
    arg_worst = None
    n = 0
    for aq in (mpf("0.3"), mpf("0.6"), mpf("0.85"), mpf("0.95")):
        for phq in (0, 1.0, 2.5, -2.0):
            q = aq * mp.exp(I * phq)
            Lq = -mp.log(aq)
            absprod = mp.qp(aq, aq)
            for k in range(0, 14):          # |v| = |q|^{-k/2}
                for phv in (0.1, 1.3, 3.0, -2.2):
                    for pert in (0, mpf("1e-3"), mpf("0.3")):
                        v = aq ** (-mpf(k) / 2) * mp.exp(I * phv)
                        if k % 2 == 0 and pert != 0:
                            v = q ** (-(k // 2)) * (1 + pert * mp.exp(I * phv))   # next to a zero
                        lhs = abs(mp.qp(v, q))
                        dl = min(mpf(1), min(abs(1 - v * q ** j) for j in range(0, 400)))
                        lp = max(mp.log(abs(v)), 0)
                        rhs = dl ** 2 * mp.sqrt(aq) * absprod ** 2 * mp.exp(lp ** 2 / (2 * Lq))
                        n += 1
                        r = lhs / rhs
                        if r < worst:
                            worst, arg_worst = r, (aq, phq, k, phv, pert)
    print(f"  {n} cases; min LHS/RHS = {mp.nstr(worst, 5)} at (|q|, arg q, k, arg v, pert) = {arg_worst}")
    return worst >= 1


def rho_of(S, y, poles):
    return min(mpf(1), min(abs(y - p) for (_, _, p) in poles))


def block_b():
    print("== 14a.3b Lemma P90 (ii): h(R) = log|F| + c1 R^2 + 2 log rho along rays ==")
    ok = True
    for x, u in ((mpc("0.3", "0.4"), mpc("0.3", "-0.2")), (0.5 * mp.exp(I * mp.radians(8)), mpc(1, "0.5"))):
        S = Setup(x)
        beta = mp.arg(S.b)
        psi = mpf("0.2")
        c1 = (PI / 2) * min(mp.sin(2 * psi), mp.sin(2 * beta), mp.tan(beta))
        poles = S.poles(60, 60)
        print(f"  x = {mp.nstr(x, 4)}, beta = {mp.nstr(mp.degrees(beta), 3)} deg, c1 = {mp.nstr(c1, 4)}")
        for th in (psi, PI / 4, PI / 2 - beta, PI / 2, PI / 2 + beta, 3 * PI / 4, PI - psi):
            hs = []
            for R in (2, 4, 6, 8, 10, 12):
                y = R * mp.exp(I * th) + mpf("0.013")
                h = mp.log(abs(S.F(y, u))) + c1 * R * R + 2 * mp.log(rho_of(S, y, poles))
                hs.append(h)
            slopes = [(hs[k + 1] - hs[k]) / 2 for k in range(len(hs) - 1)]
            print(f"    theta = {mp.nstr(mp.degrees(th), 4):>6} deg: h(2..12) = " + ", ".join(mp.nstr(h, 4) for h in hs)
                  + f"; increments/2 = " + ", ".join(mp.nstr(s, 3) for s in slopes))
            # at most linear: the increments must not grow (second differences <= small)
            ok &= all(slopes[k + 1] <= slopes[k] + 1 for k in range(len(slopes) - 1))
    return ok


def block_c():
    print("== 14a.3c region (b): delta >= c rho ==")
    ok = True
    for x in (mpc("0.3", "0.4"), 0.5 * mp.exp(I * mp.radians(8)), 0.4 * mp.exp(I * mp.radians(60))):
        S = Setup(x)
        poles = S.poles(30, 30)
        xt = S.xt
        Qt = mp.exp(2 * PI * I * xt)
        worst = mpf(10) ** 9
        for (m, n, p) in poles[:200]:
            for r in (mpf("1e-4"), mpf("1e-2"), mpf("0.2")):
                for ph in (0.3, 2.0, 4.0):
                    y = p + r * mp.exp(I * ph)
                    # only points of region (b): Re(b y) <= 0 and Re(y/b) >= 0
                    if mp.re(S.b * y) > 0 or mp.re(y / S.b) < 0:
                        continue
                    wt = -mp.exp(PI * I * xt) * mp.exp(2 * PI * y / S.b)
                    dl = min(mpf(1), min(abs(1 - wt * Qt ** j) for j in range(0, 200)))
                    rho = rho_of(S, y, poles)
                    worst = min(worst, dl / rho)
        print(f"  x = {mp.nstr(x, 4)}: min delta/rho = {mp.nstr(worst, 4)}")
        ok &= worst > 0.01
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abc"
    r = {}
    t0 = time.time()
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    if "c" in which: r["c"] = block_c()
    print("14a.3 results:", r, f"({time.time() - t0:.0f}s)")
