"""Round 14a, block 4: the constants of the proofs of Theorems 122, 123 (v118, v120 as corrected in
v123), Lemma P102 (ii) (v121) and Theorem 122 Step 4 (b), in ball arithmetic (python-flint arb).

For each constant: where it is used, the printed value, an enclosure of the true quantity, and
whether the printed value lies on the safe side. Writes constants.md.
"""
import flint
from flint import arb, acb, ctx

ctx.prec = 200

PI = arb.pi()
SQ3 = arb(3).sqrt()
LN2 = arb(2).log()


def Cl2_pi3():
    z = acb(0, PI / 3).exp()
    return z.polylog(2).imag


def li2(x):
    return acb(x).polylog(2).real


CL2 = Cl2_pi3()
g1 = (SQ3 * arb("0.5").tanh()).atan()
tau_max = arb("0.5")
cos_max_angle = 2 / arb(5).sqrt()       # cos(arctan 1/2)
phi = (1 + arb(5).sqrt()) / 2

rows = []


def row(where, printed, true, side, note=""):
    """side: 'lower' if printed must be <= true, 'upper' if printed must be >= true."""
    p = arb(printed)
    if side == "lower":
        ok = (p < true)
    else:
        ok = (p > true)
    rows.append((where, printed, true.str(8, radius=False) if hasattr(true, "str") else str(true), side, bool(ok), note))


# Theorem 122 Step 5 (v118, corrected in v123)
row("Th122 S5: g(1) > 0.6749", "0.6749", g1, "lower")
row("Th122 S5: integral of g >= 0.3374 min(r^2,r) (= g(1)/2)", "0.3374", g1 / 2, "lower")
row("Th122 S5: 0.3375 >= g(1)/2 (upper end of r >= 1 bound)", "0.3375", g1 / 2, "upper")
row("Th122 S5: 0.2124 <= 0.3374 - tau/4 at tau = 1/2", "0.2124", arb("0.3374") - tau_max / 4, "lower", "equal: 0.2124")
row("Th122 S5: 0.0874 <= 0.6749 - 1/4 - 0.3375 (the bound for 1 <= r <= R1, tight at r = 1)", "0.0874", arb("0.6749") - arb("0.25") - arb("0.3375"), "lower", "equal: -0.4249 r + 0.3375 <= -0.0874 r for r >= 1")
row("Th122 S5: Re V' >= 1 + ln(1 - e^-2) > 0.85 on Gamma_v", "0.85", 1 + (1 - arb(-2).exp()).log(), "lower")
row("Th122 S5: Im V' >= pi/3 - arcsin(e^-2) > 0", "0", PI / 3 - arb(-2).exp().asin(), "lower")
# Theorem 122 Step 4 (b)
row("Th122 S4b: cos e (2 - pi tau)/|x| >= 1.5 at tau = 1/2, |x| = 1/4", "1.5", (2 - PI / 2) * cos_max_angle * 4, "lower")
row("Th122 S4b: 1 - e^-1.5 >= 0.77", "0.77", 1 - arb("-1.5").exp(), "lower")
# Theorem 123 Step 5 (v120, corrected in v123)
row("Th123 S5: 3 ln2/(16 pi) >= 0.0413", "0.0413", 3 * LN2 / (16 * PI), "lower")
row("Th123 S5: sqrt3/4 >= 0.0413 (tangent part)", "0.0413", SQ3 / 4, "lower")
row("Th123 S5: f'(pi/3) = sqrt3/2", "0.8660", SQ3 / 2, "lower", "value, not a bound")
# the combination constant 0.04 on L'': need 2 Cl2 - 0.04 * 4pi/3 >= 0 and 0.3374 - 0.04 >= 0 etc.
row("Th123 S5: 0.04 on L'' (needs 2Cl2 >= 0.04*(4pi/3) + 0.04^2/(4*0.3374))", "0", 2 * CL2 - arb("0.04") * 4 * PI / 3 - arb("0.04") ** 2 / (4 * arb("0.3374")), "lower")
# Theorem 123 Step 6
smax = 11 * PI ** 2 / 60   # max of pi^2/4 - s^2/4 - Li2(e^-s), at e^{-s/2} = 1/phi
s0 = 2 * phi.log()
direct = PI ** 2 / 4 - s0 ** 2 / 4 - li2(arb(-1) * s0 * 0 + (-s0).exp())
row("Th123 S6: max_s [pi^2/4 - s^2/4 - Li2(e^-s)] <= 1.81 (= 11 pi^2/60)", "1.81", direct, "upper")
row("Th123 S6: 1.81 tau <= H_tau(v-) - 0.52 at tau = 1/2 (margin)", "0", CL2 + tau_max * PI ** 2 / 12 - arb("0.52") - arb("1.81") * tau_max, "lower")
row("Th123 S6: 0.46 <= 0.52 cos(arctan 1/2)", "0.46", arb("0.52") * cos_max_angle, "lower")
row("Th123 S6: 4.46 <= 2pi - pi/2 - 1/4", "4.46", 2 * PI - PI / 2 - arb("0.25"), "lower")
row("Th123 S6: 1.05 >= 1/(1 - e^-pi)", "1.05", 1 / (1 - (-PI).exp()), "upper")
row("Th123 S6: cot(arctan 1/2) = 2, e^{-(pi/2)cot} <= e^-pi", "2", arb(2), "lower", "equal")
# Lemma P102 (ii) (v121)
row("P102 (ii): 0.2237 >= 0.2/cos(arctan 1/2)", "0.2237", arb("0.2") / cos_max_angle, "upper")
row("P102 (ii): 0.0371 >= 0.2237^2/(4*0.3374)", "0.0371", arb("0.2237") ** 2 / (4 * arb("0.3374")), "upper")
row("P102 (ii): -0.1137 >= 0.2237 - 0.3374", "-0.1137", arb("0.2237") - arb("0.3374"), "upper", "equal")
# Corollary 12 / v118 section 4
row("v118 s4: tan eps = Cl2/pi^2, eps in degrees ~ 5.87", "5.87", (CL2 / PI ** 2).atan() * 180 / PI, "lower", "value")
row("Cl2(pi/3)", "1.01494", CL2, "lower", "value")
row("Cl2 cos(arctan 1/2) (rate on the ray)", "0.9077", CL2 * cos_max_angle, "lower")


def main():
    lines = ["# Constants of round 14a (ball arithmetic, 200 bits)", "",
             "| where | printed | enclosure of the true quantity | printed must be | safe side |", "|---|---|---|---|---|"]
    bad = 0
    for where, printed, true, side, ok, note in rows:
        need = "≤ true (lower bound)" if side == "lower" else "≥ true (upper bound)"
        if not ok and note.startswith("equal"):
            mark = "equal (tight)"
        else:
            mark = "yes" if ok else "**no**"
            if not ok:
                bad += 1
        lines.append(f"| {where} | {printed} | {true} | {need} | {mark}{' — ' + note if note else ''} |")
    txt = "\n".join(lines)
    print(txt)
    open("constants.md", "w").write(txt + "\n")
    print(f"\n14a.4 constants: {len(rows)} rows, {bad} on the wrong side")


if __name__ == "__main__":
    main()
