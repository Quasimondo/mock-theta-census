"""Round 14a, block 2: Theorems 122, 123 (v118, v120), Corollaries 12, 13; Lemma P99 (i).

 a  M_c, N_c against kappa e^{-+ i pi c/3} exp(+- i Cl2/t), c in {-0.2/|t|, -1, 0, 0.7, 2},
    arg x in {0.3, 1, 10, 26.5} deg, |t| in {0.4, 0.2, 0.1, 0.05}; the O(|t|) constant |r|/|t|;
    control: the decaying block A_c alone against the formula (fails below 5.87 deg)
 b  Corollary 13 (i), (ii) and (iii): omega_0(+-p^{n+1}) at p = -e^{-t/2}, n = -1, 0, 3, 10;
    Corollary 12: max(|B_n|, |B_{n+1}|) kappa exp(-Cl2 cos eps/|t|)
 c  Lemma P99 (i) at five complex Y and three p
Precision: dps = 40 + 1.5 * 2 Cl2/(|t| ln 10), so that the cancellation in M_c is covered.
"""
import sys, time
import mpmath as mp
from mpmath import mpf, mpc
from core14a import blocks, KAPPA, CL2, x_from, I, PI, omega

ANGLES = [0.3, 1.0, 10.0, 26.5]
TS = [mpf("0.4"), mpf("0.2"), mpf("0.1"), mpf("0.05")]


def setdps(at):
    mp.mp.dps = int(40 + 1.5 * 2 * float(CL2()) / (float(at) * 2.302585))


def block_a():
    print("== 14a.2a Theorems 122, 123: M_c, N_c; |r| and |r|/|t| ==")
    ok = True
    table = {}
    for ang in ANGLES:
        for at in TS:
            setdps(at)
            x = x_from(at, ang)
            t = -2 * PI * I * x
            cl = CL2()
            row = []
            for cname, c in (("-0.2/|t|", -mpf("0.2") / at), ("-1", mpf(-1)), ("0", mpf(0)), ("0.7", mpf("0.7")), ("2", mpf(2))):
                bl = blocks(x, c)
                fM = KAPPA * mp.exp(-I * PI * c / 3) * mp.exp(I * cl / t)
                fN = KAPPA * mp.exp(I * PI * c / 3) * mp.exp(-I * cl / t)
                rM = abs(bl["M"] / fM - 1)
                rN = abs(bl["N"] / fN - 1)
                rA = abs(bl["A"] / fM - 1)
                table[(ang, float(at), cname)] = (rM, rN, rA)
                row.append(f"{cname}: {mp.nstr(rM / at, 3)}/{mp.nstr(rN / at, 3)}")
            print(f"  eps={ang:5.1f} |t|={mp.nstr(at, 2):4s} |r_M|/|t| / |r_N|/|t| ->  " + "; ".join(row))
    # summary per angle: the O(|t|) constant at the two smallest |t| (fixed c only)
    print("  O(|t|) constant max over fixed c in {-1, 0, 0.7, 2}, at |t| = 0.1 and 0.05:")
    for ang in ANGLES:
        k1 = max(max(table[(ang, 0.1, c)][0], table[(ang, 0.1, c)][1]) for c in ("-1", "0", "0.7", "2")) / mpf("0.1")
        k2 = max(max(table[(ang, 0.05, c)][0], table[(ang, 0.05, c)][1]) for c in ("-1", "0", "0.7", "2")) / mpf("0.05")
        m1 = max(table[(ang, 0.05, "-0.2/|t|")][0], table[(ang, 0.05, "-0.2/|t|")][1])
        rA = table[(ang, 0.05, "0")][2]
        print(f"    eps={ang:5.1f}: {mp.nstr(k1, 4)} -> {mp.nstr(k2, 4)};  c = -0.2/|t| (= -4 at |t| = 0.05): |r| = {mp.nstr(m1, 3)};"
              f"  control A_0 alone: |A/formula - 1| = {mp.nstr(rA, 3)}")
        ok &= k2 < 5
    return ok, table


def omega0(Y, p, tol=None):
    """omega_0(Y) = sum_s p^{s(s+1)/2} Y^s/(p^2;p^2)_s."""
    tol = tol or mpf(10) ** (-mp.mp.dps - 5)
    s = 0; tot = mpc(0); poch = mpc(1); small = 0; big = mpf(0); p2 = p * p
    while True:
        term = p ** (s * (s + 1) // 2) * Y ** s / poch
        tot += term
        a = abs(term); big = max(big, a)
        if a < tol * max(big, 1):
            small += 1
            if small >= 3:
                break
        else:
            small = 0
        s += 1
        poch *= 1 - p2 ** s
    return tot


def block_b():
    print("== 14a.2b Corollaries 12, 13 ==")
    ok = True
    cl = CL2()
    for ang in (1.0, 10.0, 26.5):
        for at in (mpf("0.2"), mpf("0.1"), mpf("0.05")):
            setdps(at)
            x = x_from(at, ang)
            t = -2 * PI * I * x
            eps = mp.radians(ang)
            p = -mp.exp(-t / 2)
            out = []
            for n in (-1, 0, 3, 10):
                s = (-1) ** (n + 1)
                f = KAPPA * mp.exp(I * PI * (n + 1) / 6) * mp.exp(-I * cl / t)
                vp = omega0(p ** (n + 1), p)
                vm = omega0(-p ** (n + 1), p)
                rp = abs(vp / (0.5 * (1 - s * I) * f) - 1)
                rm = abs(vm / (0.5 * (1 + s * I) * f) - 1)
                out.append(f"n={n}: {mp.nstr(rp, 3)}, {mp.nstr(rm, 3)}")
                if at == mpf("0.05") and n in (-1, 0):
                    ok &= rp < 0.02 and rm < 0.02
            # Corollary 13 (i), (ii) at c = 0.5 and Corollary 12 at n = 0
            c = mpf("0.5")
            bl = blocks(x, c)
            fB = KAPPA * mp.exp(I * PI * c / 3) * mp.exp(-I * cl / t)
            fA = KAPPA * mp.exp(-I * PI * c / 3) * mp.exp(I * cl / t) + I * KAPPA * mp.exp(7 * PI * I * c / 3) * mp.exp(-2 * PI * PI / t) * mp.exp(-I * cl / t)
            rB = abs(bl["B"] / fB - 1)
            rA = abs(bl["A"] / fA - 1)
            B0 = blocks(x, mpf("0.5"))["B"]; B1 = blocks(x, mpf(1))["B"]
            c12 = max(abs(B0), abs(B1)) * KAPPA * mp.exp(-cl * mp.cos(eps) / at)
            print(f"  eps={ang:5.1f} |t|={mp.nstr(at, 2)}: Cor13(iii) |ratio-1| (+,-) " + "; ".join(out))
            print(f"      Cor13 (i) {mp.nstr(rB, 3)}, (ii) {mp.nstr(rA, 3)}; Cor12: max(|B0|,|B1|) kappa e^(-Cl2 cos/|t|) = {mp.nstr(c12, 5)} (>= 1 - O(|t|) claimed; kappa^2 = {mp.nstr(KAPPA ** 2, 4)})")
    # n = 3, 10 (c = 2, 5.5): the error is O(|t|) with a constant growing in c; follow it further
    for at in (mpf("0.05"), mpf("0.025"), mpf("0.0125")):
        setdps(at)
        x = x_from(at, 10.0)
        t = -2 * PI * I * x
        p = -mp.exp(-t / 2)
        row = []
        for n in (3, 10):
            s = (-1) ** (n + 1)
            f = KAPPA * mp.exp(I * PI * (n + 1) / 6) * mp.exp(-I * cl / t)
            rp = abs(omega0(p ** (n + 1), p) / (0.5 * (1 - s * I) * f) - 1)
            row.append(f"n={n}: |r| = {mp.nstr(rp, 3)}, |r|/|t| = {mp.nstr(rp / at, 3)}")
        print(f"  eps=10 |t|={mp.nstr(at, 3)}: " + "; ".join(row))
    return ok


def block_c():
    print("== 14a.2c Lemma P99 (i) at five complex Y, three p ==")
    mp.mp.dps = 60
    worst = mpf(0)
    for p in (mpc("0.3", "0.4"), mpc("-0.7", "0.1"), 0.9 * mp.exp(I * 2.5)):
        for Y in (mpc(1, 0), mpc("0.3", "-2.1"), mpc(-5, 3), mpc(0, 17), mpc("1e-3", "0.2")):
            t1 = omega0(Y, p) * omega0(-p * Y, p)
            t2 = omega0(-Y, p) * omega0(p * Y, p)
            worst = max(worst, abs(t1 + t2 - 2) / max(1, abs(t1), abs(t2)))
    print("  max |omega0(Y)omega0(-pY) + omega0(-Y)omega0(pY) - 2| / max(1, |terms|) (60 digits; terms up to 1e32):", mp.nstr(worst, 3))
    ok = worst < mpf(10) ** -50
    # Lemma P99 (iii): m_n B_{n+1} + m_{n+1} B_n = 2 Et(i Qt^{1/4}) at c = (n+1)/2
    mp.mp.dps = 50
    w3 = mpf(0)
    for x in (mpc("0.03", "0.05"), x_from(mpf("0.3"), 2.0), mpc("-0.2", "0.4")):
        for n in (-1, 0, 3):
            b0 = blocks(x, mpf(n + 1) / 2); b1 = blocks(x, mpf(n + 2) / 2)
            xt = -1 / mpc(x)
            from core14a import omega_EO, e
            Et0 = omega_EO(I * e(xt / 4), xt)[0]
            lhs = b0["M"] * b1["B"] + b1["M"] * b0["B"]
            w3 = max(w3, abs(lhs - 2 * Et0) / max(abs(b0["M"] * b1["B"]), 1))
    print("  Lemma P99 (iii) at three x, n = -1, 0, 3: max rel. residual", mp.nstr(w3, 3))
    return ok and w3 < mpf(10) ** -40


def block_d():
    print("== 14a.2d Lemma P102 (ii) (v121): uniform bounds for -0.2/|t| <= c <= 0 ==")
    cl = CL2()
    ok = True
    for ang in ANGLES:
        for at in (mpf("0.1"), mpf("0.05"), mpf("0.025")):
            setdps(at)
            x = x_from(at, ang)
            eps = mp.radians(ang)
            supN = supM = mpf(0)
            K = 12
            for k in range(K + 1):
                c = -mpf("0.2") / at * k / K
                bl = blocks(x, c)
                supN = max(supN, abs(bl["N"]) * mp.exp(-cl * mp.cos(eps) / at))
                supM = max(supM, abs(bl["M"]) * mp.sqrt(at) * mp.exp((cl - mpf("0.0371")) * mp.cos(eps) / at))
            print(f"  eps={ang:5.1f} |t|={mp.nstr(at, 3)}: sup |N_c| e^(-Cl2 cos/|t|) = {mp.nstr(supN, 4)};"
                  f" sup |M_c| |t|^(1/2) e^((Cl2-0.0371) cos/|t|) = {mp.nstr(supM, 4)}  (13 values of c)")
            ok &= supN < 3 and supM < 3
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abcd"
    r = {}
    t0 = time.time()
    if "c" in which: r["c"] = block_c()
    if "a" in which: r["a"] = block_a()[0]
    if "b" in which: r["b"] = block_b()
    if "d" in which: r["d"] = block_d()
    print("14a.2 results:", r, f"({time.time() - t0:.0f}s)")
