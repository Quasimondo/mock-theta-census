"""Round 13b, Priority 1: my own certificate of Lemma P103 (v122) and the constants of Theorem 124, Lemma P102, Lemma P101, in ball
arithmetic (python-flint arb/acb, 96 bits). Nothing from the certificate script of v122; definitions from v121 §4, v122 §1.
On the ray tan eps = 1/2: s = sin eps = 5^{-1/2}, z = (1 - 2i)/sqrt5,
  g1(b) = (pi^2/6) s - Re[Li2(e^{-bz})/z],  g2(a) = -(pi^2/12) s - Re[Li2(-e^{-az})/z]   (closed forms, v121 Lemma P102 (i)),
  g1'(b) = -log|1 - e^{-bz}|,  g2'(a) = -log|1 + e^{-az}|,
  Lambda(a, b) = -(s/2)(a^2 - ab + b^2/2) + g2(a) + g1(b),  J1(a) = -(s/2)a^2 - g1(a) + g1(2a),  J2(a) = -(s/2)a^2 - g2(a) + g1(2a).
Method (different from v122's): on a cell the bound is the centred form f(centre) + |grad f(cell)|.(half widths), with the gradient
enclosed by evaluating the derivatives on the cell as balls (not by monotone majorants); adaptive bisection where the bound
exceeds a target; cells touching b = 0 (resp. a = 0 for J) by monotonicity, with the sign of the derivative certified on the cell;
the unbounded parts by the smaller eigenvalue of the quadratic form (I) and by |g_i(a) - g_i(inf)| <= Li2(e^{-sa}) (I').
 a: (I) on [0.4, 12.51] x [0, 12.51] plus the outside; (I') on [0, 6] plus a >= 6; certified maxima and the number of cells
 b: the constants of Theorem 124, Lemma P102 (ii), (iii), Lemma P101 / Corollary 14, Lemma P103 (d), (e), with enclosures"""
import sys
import time
import flint
from flint import arb, acb

flint.ctx.prec = 96
T0 = time.time()
PI = arb.pi()
S = 1 / arb(5).sqrt()
Z = acb(1, -2) * S


def el():
    return "[%d s]" % (time.time() - T0)


def ball(lo, hi):
    """the arb ball [lo, hi] (lo, hi exact binary-rational floats given as strings or numbers)"""
    lo, hi = arb(lo), arb(hi)
    return (lo + hi) / 2 + arb(0, ((hi - lo) / 2).upper())


def g1(b):
    return PI ** 2 / 6 * S - (acb(-b * Z).exp().polylog(2) / Z).real


def g2(a):
    return -PI ** 2 / 12 * S - (-(acb(-a * Z).exp())).polylog(2).__truediv__(Z).real


def d1(b):
    return -(1 - acb(-b * Z).exp()).abs_upper().log() if False else -abs(1 - acb(-b * Z).exp()).log()


def d2(a):
    return -abs(1 + acb(-a * Z).exp()).log()


def up(x):
    return float(x.upper())


def lam_cell(a0, a1, b0, b1):
    """upper bound of Lambda on the cell"""
    A, B = ball(a0, a1), ball(b0, b1)
    ac, bc = (arb(a0) + arb(a1)) / 2, (arb(b0) + arb(b1)) / 2
    ha, hb = (arb(a1) - arb(a0)) / 2, (arb(b1) - arb(b0)) / 2
    quad = lambda a, b: -(S / 2) * (a * a - a * b + b * b / 2)      # noqa: E731
    if b0 == 0:
        # g1 increasing on [0, b1] if |1 - e^{-bz}| <= 1 there; then g1(b) <= g1(b1); the rest by the centred form in a
        if up(abs(1 - acb(-B * Z).exp())) > 1:
            return float("inf")
        grad_a = -(S / 2) * (2 * A - B) + d2(A)
        return up(quad(A, B).upper() + 0 * A) if False else up(arb(quad(A, B).upper()) + g2(ac) + abs(d2(A)).upper() * ha + g1(arb(b1)))
    val = quad(ac, bc) + g2(ac) + g1(bc)
    ga = -(S / 2) * (2 * A - B) + d2(A)
    gb = -(S / 2) * (B - A) + d1(B)
    return up(val + abs(ga) * ha + abs(gb) * hb)


def certify_I(target=0.814, hmin=2.0 ** -11):
    """adaptive bisection on [0.4, 12.51] x [0, 12.51] (cells of side 1/2 first, clipped)"""
    from fractions import Fraction as Fr
    cells = []
    a = Fr(3999, 10000)          # a little below 0.4, so that float rounding cannot leave a gap
    while a < Fr(1252, 100):
        a1 = min(a + Fr(1, 2), Fr(1252, 100))
        b = Fr(0)
        while b < Fr(1252, 100):
            b1 = min(b + Fr(1, 2), Fr(1252, 100))
            cells.append((a, a1, b, b1))
            b = b1
        a = a1
    best, n, worst_small = 0.0, 0, None
    while cells:
        a0, a1, b0, b1 = cells.pop()
        n += 1
        bd = lam_cell(*(arb(str(float(v))) if False else float(v) for v in (a0, a1, b0, b1)))
        if bd > target and (a1 - a0) > hmin:
            am, bm = (a0 + a1) / 2, (b0 + b1) / 2
            cells += [(a0, am, b0, bm), (am, a1, b0, bm), (a0, am, bm, b1), (am, a1, bm, b1)]
            continue
        if bd > best:
            best = bd
            worst_small = (float(a0), float(a1), float(b0), float(b1))
    # outside the square: a^2 + b^2 > 12.51^2
    lam0 = (3 - arb(5).sqrt()) / 4
    out = PI ** 2 / (3 * S) - (S / 2) * lam0 * arb("12.51") ** 2
    return best, n, worst_small, out


def J_cell(which, a0, a1):
    A = ball(a0, a1)
    ac, ha = (arb(a0) + arb(a1)) / 2, (arb(a1) - arb(a0)) / 2
    if a0 == 0:
        # first cell: g1 >= 0 and increasing on [0, 2 a1], g2 decreasing on [0, a1]
        B2 = ball(0, 2 * a1)
        if up(abs(1 - acb(-B2 * Z).exp())) > 1:
            return float("inf")
        if which == 1:
            return up(g1(arb(2 * a1)))
        if float(abs(1 + acb(-A * Z).exp()).lower()) < 1:
            return float("inf")
        return up(-g2(arb(a1)) + g1(arb(2 * a1)))
    gi = g1 if which == 1 else g2
    di = d1 if which == 1 else d2
    val = -(S / 2) * ac * ac - gi(ac) + g1(2 * ac)
    der = -S * A - di(A) + 2 * d1(2 * A)
    return up(val + abs(der) * ha)


def certify_J(which, target, hmin=2.0 ** -14):
    cells = [(k / 8, (k + 1) / 8) for k in range(48)]
    best, n, wc = 0.0, 0, None
    while cells:
        a0, a1 = cells.pop()
        n += 1
        bd = J_cell(which, a0, a1)
        if bd > target and (a1 - a0) > hmin:
            m = (a0 + a1) / 2
            cells += [(a0, m), (m, a1)]
            continue
        if bd > best:
            best, wc = bd, (a0, a1)
    li = acb(-6 * S).exp().real.polylog(2) if False else acb(arb(-6) * S).exp().polylog(2).real
    tail = -18 * S + 2 * li if which == 1 else -18 * S + PI ** 2 / 4 * S + 2 * li
    return best, n, wc, tail


def part_a():
    print("(a) Lemma P103 with my own ball-arithmetic certificate (96 bits)")
    bI, nI, cI, out = certify_I()
    print("   (I): max over [0.4, 12.51] x [0, 12.51] of the cell bounds: %.6f (needed 0.82; v122: 0.8168), %d cells, the worst cell %s;"
          % (bI, nI, cI))
    print("        outside (a or b > 12.51): Lambda <= pi^2/(3s) - (s/2) lambda0 12.51^2 = %s %s" % (out.str(10, radius=False), el()))
    for which, target, need, v122 in ((1, 0.262, 0.27, 0.2650), (2, 1.50, 1.6, 1.5116)):
        b, n, c, tail = certify_J(which, target)
        print("   (I') J%d: max over [0, 6] of the cell bounds: %.6f (needed %s; v122: %s), %d cells, the worst cell %s; a >= 6: "
              "J%d <= %s %s" % (which, b, need, v122, n, c, which, tail.str(8, radius=False), el()))
    # largest values on a fine grid (not a certificate; for comparison with v121/v122: 0.8114, 0.2585, 1.4953)
    import itertools
    best = max((float(((-(S / 2) * (arb(a) ** 2 - arb(a) * arb(b) + arb(b) ** 2 / 2)) + g2(arb(a)) + g1(arb(b))).mid()), a, b)
               for a, b in itertools.product([0.4 + 0.002 * i for i in range(30)], [1.0 + 0.002 * j for j in range(80)]))
    print("   largest value of Lambda found on a grid of step 0.002 near the maximum: %.6f at (a, b) = (%.3f, %.3f)" % best)


def part_b():
    print("\n(b) constants, as balls (96 bits): printed value, enclosure, side")
    s, cl2 = S, None
    cl2 = (acb(0, PI / 3).exp().polylog(2)).imag     # Cl2(pi/3) = Im Li2(e^{i pi/3})
    cos1 = 2 * S
    lam0 = (3 - arb(5).sqrt()) / 4
    li6 = acb(arb(-6) * S).exp().polylog(2).real
    T = (arb(-6) * S).exp() / (S * (1 - (arb(-6) * S).exp()))
    Ts = (arb(-6) * S).exp() / (1 - (arb(-6) * S).exp())
    phi = (arb(5).sqrt() - 1) / 2
    bstar = -2 * phi.log()
    hmax = -bstar ** 2 / 4 + PI ** 2 / 6 - acb(-bstar).exp().polylog(2).real
    rows = [
        ("Cl2 cos eps1 (main rate, v121)", "0.9078 (also 0.90779)", cl2 * cos1, "lower bound used against the others: printed must be <= value", "le"),
        ("K sin eps1 = (pi^2/6) sin eps1 (Lemma P102 (iii) -> P101)", "0.7357", PI ** 2 / 6 * s, "upper bound", "ge"),
        ("K' sin eps1 = (11 pi^2/60) sin eps1", "0.8092", 11 * PI ** 2 / 60 * s, "upper bound", "ge"),
        ("max h = pi^2/10 (Lemma P102 (iii))", "pi^2/10", hmax - PI ** 2 / 10, "equality (difference shown)", "eq"),
        ("0.2 sqrt5/2 (|c| <= 0.2237 cos eps/|t|)", "0.2237", arb("0.2") * arb(5).sqrt() / 2, "upper bound", "ge"),
        ("0.2237^2/(4 0.3374) (Lemma P102 (ii))", "0.0371", arb("0.2237") ** 2 / (4 * arb("0.3374")), "upper bound", "ge"),
        ("0.2237 - 0.3374 (for |r| >= 1)", "-0.1137", arb("0.2237") - arb("0.3374"), "upper bound", "ge"),
        ("lambda0 = (3 - sqrt5)/4 (Step 3)", "0.19098", lam0, "lower bound on the eigenvalue: printed must be <= value", "le"),
        ("pi^2/(3s) - gamma 12.5^2, gamma = lambda0 s/2 (Step 3)", "0.683697 (< 0.684)", PI ** 2 / (3 * s) - lam0 * s / 2 * arb("12.5") ** 2, "upper bound", "ge"),
        ("the same with 12.51 in place of 12.5 (for comparison)", "-", PI ** 2 / (3 * s) - lam0 * s / 2 * arb("12.51") ** 2, "upper bound", "ge"),
        ("(pi^2/12) sin eps1 (H(1), H(-1/p), Step 5)", "0.3678", PI ** 2 / 12 * s, "upper bound", "ge"),
        ("(2 pi^2/3) sin eps1 (H(1/p), Step 5)", "2.942", 2 * PI ** 2 / 3 * s, "lower bound (decay): printed must be <= value", "le"),
        ("0.27 + 0.3678 (alpha_+ H(1), beta_- H(-1/p))", "0.64", arb("0.27") + PI ** 2 / 12 * s, "upper bound", "ge"),
        ("1.6 - 2.942 (beta_+ H(1/p))", "< 0.64", arb("1.6") - 2 * PI ** 2 / 3 * s, "upper bound", "ge"),
        ("T = e^{-6s}/(s(1 - e^{-6s})) (v122 (e))", "0.16402", T, "upper bound on Li2(e^{-6s})", "ge"),
        ("T* = e^{-6s}/(1 - e^{-6s}) (v127)", "0.07335 / 0.0733512", Ts, "upper bound on Li2(e^{-6s})", "ge"),
        ("Li2(e^{-6s}) itself", "0.0695430", li6, "(reference)", "eq"),
        ("-18s + 2T (J1 tail, v122)", "-7.7218 (< -7.72)", -18 * s + 2 * T, "upper bound", "ge"),
        ("-18s + (pi^2/4)s + 2T (J2 tail, v122 as corrected)", "-6.6183 (< -6.61)", -18 * s + PI ** 2 / 4 * s + 2 * T, "upper bound", "ge"),
        ("-18s + 2T* (v127)", "-7.9031 (< -7.90)", -18 * s + 2 * Ts, "upper bound", "ge"),
        ("-18s + (pi^2/4)s + 2T* (v127)", "-6.7996 (< -6.79)", -18 * s + PI ** 2 / 4 * s + 2 * Ts, "upper bound", "ge"),
        ("|c_{r+1}/c_r| bound 2^{-1/2} (v121 §1)", "0.7071", 1 / arb(2).sqrt(), "(exact)", "eq"),
        ("(2r+3) rho cos eps1/2 <= 0.4 + 1.5 rho < pi/2 at r = 0.4/rho", "0.4", arb("0.4") * cos1 / 2 * 2, "must be < pi/2 = 1.5708", "eq"),
        ("Cl2 cos eps1 - 0.82 (margin of Step 3)", "> 0", cl2 * cos1 - arb("0.82"), "positive", "eq"),
        ("Cl2 cos eps1 - 0.8092 (margin of Corollary 14)", "> 0", cl2 * cos1 - 11 * PI ** 2 / 60 * s, "positive", "eq"),
        ("|A_+|, |A_-| (v121)", "1.1151, 0.7300", None, "nonzero", "amp"),
    ]
    for name, printed, val, side, kind in rows:
        if kind == "amp":
            kap = arb(2).sqrt() * arb(3) ** (arb(-1) / 4)
            w = acb(0, -PI / 6).exp() / 2
            ap = kap / 2 * (1 / (1 - w) - acb(0, 1) / (1 + w))
            am = kap / 2 * (1 / (1 + w) - acb(0, 1) / (1 - w))
            print("   %-58s printed %-22s |A_+| = %s, |A_-| = %s: nonzero" % (name, printed, abs(ap).str(8), abs(am).str(8)))
            continue
        print("   %-58s printed %-22s enclosure %s  [%s]" % (name, printed, val.str(12), side))


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": lambda: None}[sys.argv[1]]()


def part_c():
    """the closed forms of g1, g2 (which the certificate uses) against quadrature of the defining integrals"""
    import mpmath as mp
    mp.mp.dps = 30
    s = 1 / mp.sqrt(5)
    z = mp.mpc(1, -2) * s
    print("\n(c) closed forms of g1, g2 against quadrature of g1(b) = -int_0^b log|1 - e^{-uz}| du, g2(a) = -int_0^a log|1 + e^{-uz}| du")
    for x in ("0.05", "0.4", "1.128", "3", "8"):
        xv = mp.mpf(x)
        q1 = -mp.quad(lambda u: mp.log(abs(1 - mp.exp(-u * z))), [0, xv / 2, xv])
        q2 = -mp.quad(lambda u: mp.log(abs(1 + mp.exp(-u * z))), [0, xv])
        c1, c2 = g1(arb(x)), g2(arb(x))
        print("   x = %-6s g1: quadrature %s, closed form %s; g2: quadrature %s, closed form %s" % (x, mp.nstr(q1, 15), c1.str(15),
              mp.nstr(q2, 15), c2.str(15)))


if __name__ == "__main__" and sys.argv[1] == "c":
    part_c()
