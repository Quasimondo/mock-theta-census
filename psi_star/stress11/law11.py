"""Round 11, Priority 1: Theorems 100, 101, 102 of v96 and Lemma P70, Corollary 3 / Theorem 99 of v93-v95, own code.
Integrals: above the axis round 4's quadratures (core4.kernel_integral, core4.kfree_integral, via stress10/law_up.py);
below the axis round 6's series route (stress6b/thm3738.py, thm37/thm38) and, as a second route for I, round 6's direct
line quadrature (thm3738.quad_line). B0'(1/2) by Cauchy's formula on a circle of radius r around c0 = 1/2 with M nodes:
B0'(1/2) = (1/M) sum_k B0(1/2 + r w^k) w^{-k}/r, w = e^{2 pi i/M}; error ~ (r/R)^M, R the distance to the nearest singularity
of B0 in c0. Each line is reported with two (r, M) so the derivative error is visible.
 a: Theorem 101 / Proposition M: I(0), I(1/b), I(b), I(b + 1/b) against the closed forms, above (round 4) and below (round 6,
    both routes); the relation (R) at generic v
 b: Theorem 100 (the law above the axis) with B0' by Cauchy, three x, three a each
 c: Theorem 102 (a): G+(x) - x^{-1} N G+(-1/x) - psi(x) above the axis, |x| from 0.3 to 3, Re x of both signs
 d: Theorem 102 (b) / Corollary 3 / Theorem 99 below the axis: psi(x) (round 6 integrals) against -f(x) + x^{-1} N f(-1/x) with f
    from the cone sums (exact integer series of maass11.py); control +f; Lemma P70: 2g = psi + x^{-1} N psi(-1/x)
 e: the law below the axis on the lattice, a = 1/2 and a = 1/2 + x, against g (Theorem 102 (b) is this law; here directly
    with v96's formula, B0' by Cauchy)"""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress4", "stress6b", "stress10"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
sys.path.insert(0, HERE)
import mpmath as mp          # noqa: E402
import law_up as LU          # noqa: E402
import thm3738 as T          # noqa: E402
import maass11 as M11        # noqa: E402

I = mp.mpc(0, 1)
PI = mp.pi
T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def consts():
    s1, s2 = mp.sin(PI / 5), mp.sin(2 * PI / 5)
    N = (2 / mp.sqrt(5)) * mp.matrix([[-s2, s1], [s1, s2]])
    return s1, s2, N, (mp.mpf(11) / 60, mp.mpf(59) / 60)


# -------------------------------------------------------------------------------- integrals on either side
def I_up(v, x):
    return LU.Ifree(v, x)


def I_dn(v, x):
    """below the axis: round 6's series route; thm37(x, a)[1] = I(a/b)"""
    b = mp.sqrt(x)
    return T.thm37(x, v * b)[1]


def I_dn_quad(v, x):
    return T.quad_line(v, x)


def B0_up(x, a, c0):
    return LU.B0(x, a, c0)


def B0_dn(x, a, c0):
    b = mp.sqrt(x)
    wt = mp.exp(2 * PI * I * c0 / x)
    p = mp.exp(-PI * I / x)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    return T.thm38(x, a, c0) - wt * T.thm37(x, a - c0 - 1)[1] + wt * p * Tv * T.thm37(x, a - c0)[1]


def dB_cauchy(B0, x, a, r, Mn):
    s = mp.mpc(0)
    half = mp.mpf(1) / 2
    for k in range(Mn):
        w = mp.exp(2 * PI * I * k / Mn)
        s += B0(x, a, half + r * w) / w
    return s / (Mn * r)


def nu_el(a, x):
    return -(mp.exp(PI * I / 4) / (2 * PI)) * mp.exp(-PI * I * a - PI * I * a / x + PI * I / (6 * x) - PI * I * x / 3)


def propM(x):
    """(I(0), I(1/b), I(b), I(b+1/b)) of Proposition M (v24) with eps = e^{-pi i/4}; q^s = e^{2 pi i x s}, p^s = e^{-pi i s/x}"""
    s1, s2, _, _ = consts()
    eps = mp.exp(-PI * I / 4)
    c = 2 / mp.sqrt(5)

    def q(s):
        return mp.exp(2 * PI * I * x * s)

    def p(s):
        return mp.exp(-PI * I * s / x)
    return (eps * c * s2 * q(-mp.mpf(1) / 60) * p(mp.mpf(1) / 30), eps * c * s1 * q(-mp.mpf(1) / 60) * p(mp.mpf(19) / 30),
            eps * c * s1 * q(-mp.mpf(19) / 60) * p(mp.mpf(1) / 30), -eps * c * s2 * q(-mp.mpf(19) / 60) * p(mp.mpf(19) / 30))


def part_a():
    mp.mp.dps = 30
    print("(a) Theorem 101 / Proposition M: |I(v) - closed form|/|closed form| at v = 0, 1/b, b, b + 1/b (30 digits)")
    for side, xs in (("above", (mp.mpc(0.3, 0.8), mp.mpc(-0.45, 1.1), mp.mpc(1.2, 0.5), mp.mpc(-0.15, 0.25))),
                     ("below", (mp.mpc(0.3, -0.8), mp.mpc(-0.45, -1.1), mp.mpc(1.2, -0.5), mp.mpc(-1.5, -0.3)))):
        for x in xs:
            b = mp.sqrt(x)
            vs = (mp.mpf(0), 1 / b, b, b + 1 / b)
            ref = propM(x)
            if side == "above":
                rows = [("round 4", [I_up(v, x) for v in vs])]
            else:
                rows = [("round 6 series", [I_dn(v, x) for v in vs]), ("round 6 line", [I_dn_quad(v, x) for v in vs])]
            for name, vals in rows:
                print("   %s, x = %-13s %-15s %s %s" % (side, mp.nstr(x, 3), name, "  ".join(mp.nstr(abs(vv - rr) / abs(rr), 3) for vv, rr in zip(vals, ref)), el()))
            sys.stdout.flush()
    print("   control: the same with eps -> -eps would give 2; with s1 <-> s2 at v = 0: %s (x = 0.3+0.8i)" %
          mp.nstr(abs(I_up(0, mp.mpc(0.3, 0.8)) - propM(mp.mpc(0.3, 0.8))[0] * mp.sin(PI / 5) / mp.sin(2 * PI / 5)) / abs(propM(mp.mpc(0.3, 0.8))[0]), 3))
    print("   relation (R): |I(v - 1/b) - p e^{2 pi i v/b}[I(v) + I(v + 1/b)/p]| / |I(v - 1/b)| at generic v")
    for side, x, v in (("above", mp.mpc(0.3, 0.8), mp.mpc(0.37, 0.21)), ("above", mp.mpc(-0.6, 0.7), mp.mpc(-0.5, 0.3)),
                       ("above", mp.mpc(1.4, 0.4), mp.mpc(0.2, -0.4)), ("below", mp.mpc(0.3, -0.8), mp.mpc(0.37, 0.21)),
                       ("below", mp.mpc(-0.9, -0.5), mp.mpc(0.1, 0.6))):
        b = mp.sqrt(x)
        p = mp.exp(-PI * I / x)
        F = I_up if side == "above" else I_dn
        L = F(v - 1 / b, x)
        R = p * mp.exp(2 * PI * I * v / b) * (F(v, x) + F(v + 1 / b, x) / p)
        Rc = p * mp.exp(2 * PI * I * v / b) * (F(v, x) - F(v + 1 / b, x) / p)
        print("   %s, x = %-12s v = %-12s (R) %s; control (sign of the second term flipped) %s %s" %
              (side, mp.nstr(x, 3), mp.nstr(v, 3), mp.nstr(abs(L - R) / abs(L), 3), mp.nstr(abs(L - Rc) / abs(L), 3), el()))
        sys.stdout.flush()


def law_up_rhs(x, a, dB):
    b = mp.sqrt(x)
    q, p = mp.exp(2 * PI * I * x), mp.exp(-PI * I / x)
    Tv = mp.exp(PI * I * (2 * a - 1) / x)
    a1 = a - mp.mpf(1) / 2
    nu0 = -(b / (2 * PI)) * LU.poch(q, q) * mp.exp(-PI * I * a + PI * I / (4 * x) - PI * I * a / x) / (mp.exp(2 * PI * I * x / 8) * LU.poch(p * p, p * p))
    return nu0 * (dB + (2 * PI * I / x) * (-p * Tv * I_up((a1 - 1) / b, x) * LU.member(-p * p * Tv, p * p)
                                          + p ** 4 * Tv ** 2 * I_up(a1 / b, x) * LU.member(-p ** 4 * Tv, p * p)))


def part_b():
    mp.mp.dps = 30
    print("\n(b) Theorem 100 above the axis, B0'(1/2) by Cauchy's formula: |G(z;q) - law|/|G| for (r, M) = (0.02, 16) and (0.05, 24) (30 digits)")
    for x in (mp.mpc(0.3, 0.8), mp.mpc(-0.5, 0.9), mp.mpc(1.1, 0.6)):
        for a in (mp.mpc(0.37, 0.1), mp.mpc(0.8, -0.15), mp.mpc(-0.2, 0.25)):
            z, q = mp.exp(2 * PI * I * a), mp.exp(2 * PI * I * x)
            G = LU.member(z, q)
            out = []
            for r, Mn in ((mp.mpf("0.02"), 16), (mp.mpf("0.05"), 24)):
                dB = dB_cauchy(B0_up, x, a, r, Mn)
                out.append(mp.nstr(abs(G - law_up_rhs(x, a, dB)) / abs(G), 3))
            print("   x = %-12s a = %-13s law %s, %s; |B0(1/2)| %s %s" % (mp.nstr(x, 3), mp.nstr(a, 3), out[0], out[1],
                  mp.nstr(abs(B0_up(x, a, mp.mpf(1) / 2)), 2), el()))
            sys.stdout.flush()


def Gplus(x):
    q = mp.exp(2 * PI * I * x)
    _, _, _, e = consts()
    return mp.matrix([mp.exp(2 * PI * I * x * e[0]) * LU.member(-1, q), mp.exp(2 * PI * I * x * e[1]) * LU.member(-q, q)])


def psi(x, side, r=mp.mpf("0.02"), Mn=16):
    _, _, _, e = consts()
    b = mp.sqrt(x)
    B0, Ifn = (B0_up, I_up) if side == "up" else (B0_dn, I_dn)
    out = []
    for j, a in enumerate((mp.mpf(1) / 2, mp.mpf(1) / 2 + x)):
        dB = dB_cauchy(B0, x, a, r, Mn)
        out.append(mp.exp(2 * PI * I * x * e[j]) * nu_el(a, x) * (dB - (2 * PI * I / x) * Ifn((a - mp.mpf(1) / 2) / b, x)))
    return mp.matrix(out)


def part_c():
    mp.mp.dps = 30
    _, _, N, _ = consts()
    print("\n(c) Theorem 102 (a) above the axis: |G+(x) - x^{-1} N G+(-1/x) - psi(x)| (max norm), psi with B0' by Cauchy (r, M) = (0.02, 16)")
    print("    and (0.05, 24); control: N replaced by its transpose-with-sign diag(1,-1) N diag(1,-1)")
    xs = (mp.mpc(0.3, 0.8), mp.mpc(-0.45, 1.1), mp.mpc(1.0, 0.5), mp.mpc(-1.6, 0.9), mp.mpc(0.12, 0.27), mp.mpc(-0.2, 0.22),
          mp.mpc(2.4, 1.6), mp.mpc(-0.3, 2.9))
    if len(sys.argv) > 2:
        xs = xs[int(sys.argv[2]):int(sys.argv[3]) if len(sys.argv) > 3 else None]
    Dg = mp.matrix([[1, 0], [0, -1]])
    for x in xs:
        lhs = Gplus(x) - N * Gplus(-1 / x) / x
        p1, p2 = psi(x, "up"), psi(x, "up", mp.mpf("0.05"), 24)
        lc = Gplus(x) - Dg * N * Dg * Gplus(-1 / x) / x
        print("   x = %-12s |x| = %.2f: %s, %s (|psi| %s); control %s %s" % (mp.nstr(x, 3), float(abs(x)), mp.nstr(mp.mnorm(lhs - p1, 1), 3),
              mp.nstr(mp.mnorm(lhs - p2, 1), 3), mp.nstr(mp.mnorm(p1, 1), 3), mp.nstr(mp.mnorm(lc - p1, 1), 3), el()))
        sys.stdout.flush()


_SER = {}


def fvec(x):
    """f(x) = (Q^{-11/60} P1, Q^{1/60} P3), Q = e^{-2 pi i x}, Im x < 0; P from the exact integer series (2P) of maass11"""
    if not _SER:
        L = 900
        _SER["P1"], _SER["P3"] = M11.double_P1(L), M11.double_P3(L)
    Q = mp.exp(-2 * PI * I * x)
    out = []
    for key, ex in (("P1", -mp.mpf(11) / 60), ("P3", mp.mpf(1) / 60)):
        s, Qk = mp.mpc(0), mp.mpc(1)
        ser = _SER[key]
        for k, c in enumerate(ser):
            if c:
                s += c * Qk
            Qk *= Q
            if k > 20 and abs(Qk) * 1e6 < mp.mpf(10) ** (-mp.mp.dps):
                break
        else:
            raise RuntimeError("series too short at x = %s" % x)
        out.append(mp.exp(-2 * PI * I * x * ex) * s / 2)
    return mp.matrix(out)


def part_d():
    mp.mp.dps = 30
    _, _, N, _ = consts()
    print("\n(d) below the axis: psi(x) from round 6's integrals (B0' by Cauchy (0.02, 16)) against -f(x) + x^{-1} N f(-1/x) (Corollary 3 with")
    print("    Theorem 99 g = -f, i.e. Theorem 102 (b)); f from the cone sums; control +f(x) + x^{-1} N f(-1/x); Lemma P70 |2g - psi - x^{-1} N psi(-1/x)|")
    xs = (mp.mpc(0.3, -0.8), mp.mpc(-0.45, -1.1), mp.mpc(1.2, -0.5), mp.mpc(-1.5, -0.3), mp.mpc(0.15, -0.25), mp.mpc(-0.2, -0.2),
          mp.mpc(2.6, -1.2), mp.mpc(-0.8, -0.15))
    if len(sys.argv) > 2:
        xs = xs[int(sys.argv[2]):int(sys.argv[3]) if len(sys.argv) > 3 else None]
    for x in xs:
        f, fm = fvec(x), fvec(-1 / x)
        ps = psi(x, "dn")
        rhs = -f + N * fm / x
        ctl = f + N * fm / x
        psm = psi(-1 / x, "dn")
        p70 = -2 * f - ps - N * psm / x
        print("   x = %-12s |x| = %.2f: Thm 102 (b) %s (|psi| %s); control %s; Lemma P70 %s %s" % (mp.nstr(x, 3), float(abs(x)),
              mp.nstr(mp.mnorm(ps - rhs, 1), 3), mp.nstr(mp.mnorm(ps, 1), 3), mp.nstr(mp.mnorm(ps - ctl, 1), 3), mp.nstr(mp.mnorm(p70, 1), 3), el()))
        sys.stdout.flush()


def part_e():
    """the law below the axis at a = 1/2, 1/2 + x (v96 Thm 102 (b) proof: u = psi^raw + A u~0 + B u~-1) is part (d) up to the factor
    Q^{-e_j}; here the r-dependence of B0' below the axis alone, at x = 0.3 - 0.8i: (r, M) = (0.01, 12), (0.02, 16), (0.05, 24), (0.1, 32)"""
    mp.mp.dps = 30
    x = mp.mpc(0.3, -0.8)
    print("\n(e) B0'(1/2) below the axis by Cauchy's formula, dependence on (r, M), x = %s" % mp.nstr(x, 3))
    for a in (mp.mpf(1) / 2, mp.mpf(1) / 2 + x):
        vals = [(r, Mn, dB_cauchy(B0_dn, x, a, mp.mpf(r), Mn)) for r, Mn in (("0.01", 12), ("0.02", 16), ("0.05", 24), ("0.1", 32))]
        ref = vals[-1][2]
        print("   a = %-12s B0'(1/2) = %s; differences to (0.1, 32): %s %s" % (mp.nstr(a, 3), mp.nstr(ref, 8),
              ", ".join("(%s, %d) %s" % (r, Mn, mp.nstr(abs(v - ref), 2)) for r, Mn, v in vals[:-1]), el()))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e}[sys.argv[1]]()
