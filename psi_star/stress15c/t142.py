"""Round 15c, block 1: v142 (Lemmas P114, P115, Theorems 137-139, Corollary 18), exactly where possible.

Own code; reuses my rounds 13d/14c modules (Laurent polynomials, K, J, K deg, J deg, the sequences of Theorems
131-134 from their definitions, truncated series).
 a  Lemma P114 (a)-(f) for L <= 30 and r, s in -8 .. 12 (outside 1..4 too), exactly
 b  Theorem 137 (a), (b), (d) for m, n <= 20, exactly, from the sequences of Theorems 131-134; controls
 c  the Durfee rectangle identity (d = -6 .. 6) and Lemma P115 (r, s in -3 .. 8) to Q^250
 d  the Macdonald identity of type C_n in the determinant form quoted in v142 (n = 1..4) at five random
    arguments (seed 1501), mpmath; the general statement det(Q^{-rho l} N^(k)(rho, 2l)) = Q^{-k(k+1)(2k+1)/6} (Q)^k:
    exactly as series for k <= 5 (to Q^150), numerically for k = 6, 7 at two Q
 e  Corollary 18 exactly for i, m <= 12 from the double sums
"""
import sys, os, time, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
sys.path.insert(0, os.path.join(HERE, "..", "stress14c"))
import flint
import mpmath as mp
from lp import L, gb, poch, ONE, ZERO          # noqa: E402
from sums import K, J, Ko, Jo                  # noqa: E402
from t136 import coeff_tables, trunc, mul, invpoch   # noqa: E402

P = flint.fmpz_poly
T0 = time.time()
q = L.mono(1)


def Y(Ln, u, v):
    tot = ZERO
    for k in range(-Ln - 3, Ln + 4):
        b = gb(Ln, v - 5 * k)
        if not b.iszero():
            tot = tot + b.shift(20 * k * k + u * k)
    return tot


def X(Ln, r, s):
    if (Ln - r + s) % 2:
        return None
    return Y(Ln, 5 * r - 4 * s, (Ln - r + s) // 2) - Y(Ln, 5 * r + 4 * s, (Ln - r - s) // 2).shift(r * s)


def block_a(LM=30):
    print(f"== 15c.1a Lemma P114 for L <= {LM}, r, s in -8..12 ==")
    bad = {k: 0 for k in ("a1", "a2", "a3", "b1", "b2", "b3", "R1", "d", "e", "S", "D")}
    n = 0
    for Ln in range(0, LM + 1):
        for u in (-13, 0, 7, 22):
            for v in range(-3, Ln + 4):
                if not (Y(Ln, u, v) == Y(Ln, -u, Ln - v)): bad["a1"] += 1
                if not (Y(Ln, u, v) == Y(Ln, u + 40, v - 5).shift(20 + u)): bad["a2"] += 1
                if Ln >= 1 and not (Y(Ln, u, v) == Y(Ln - 1, u, v - 1) + Y(Ln - 1, u - 5, v).shift(v)): bad["a3"] += 1
        for r in range(-8, 13):
            for s in range(-8, 13):
                x = X(Ln, r, s)
                if x is None:
                    continue
                n += 1
                if not (X(Ln, -r, -s) == x): bad["b1"] += 1
                if not (X(Ln, r, -s).shift(r * s) == -x): bad["b2"] += 1
                if (r == 0 or s == 0 or s == 5) and not x.iszero(): bad["b3"] += 1
                if Ln >= 1 and not (x == X(Ln - 1, 4 - r, 5 - s) + X(Ln - 1, r - 1, s).shift((Ln - r + s) // 2)):
                    bad["R1"] += 1
        if Ln == 0:
            for r in range(1, 5):
                for s in range(1, 5):
                    x = X(0, r, s)
                    if x is not None and not (x == (ONE if r == s else ZERO)): bad["d"] += 1
                    if x is None and r == s: bad["d"] += 1
        if Ln >= 1:
            for s in range(-4, 9):
                for r, rhs in ((1, lambda: X(Ln - 1, 3, 5 - s)),
                               (2, lambda: X(Ln - 1, 2, 5 - s) + X(Ln - 1, 1, s).shift((Ln - 2 + s) // 2)),
                               (3, lambda: X(Ln - 1, 1, 5 - s) + X(Ln - 1, 2, s).shift((Ln - 3 + s) // 2)),
                               (4, lambda: X(Ln - 1, 3, s).shift((Ln - 4 + s) // 2))):
                    x = X(Ln, r, s)
                    if x is None:
                        continue
                    if not (x == rhs()): bad["e"] += 1
                    if r == 4 and not (x == X(Ln, 1, 5 - s).shift((Ln - 4 + s) // 2)): bad["e"] += 1
        if Ln >= 2:
            for s in range(-4, 9):
                if (Ln - s) % 2 == 1:   # L = s + 1 mod 2
                    x1 = lambda Lx: X(Lx, 1, s); x2 = lambda Lx: X(Lx, 2, 5 - s); x3 = lambda Lx: X(Lx, 3, s)
                    e1 = x1(Ln) == x1(Ln - 2) + x2(Ln - 2).shift((Ln + 1 - s) // 2)
                    e2 = x2(Ln) == x2(Ln - 2) + x1(Ln - 2).shift((Ln - 3 + s) // 2) + x3(Ln - 2).shift((Ln + 3 - s) // 2)
                    e3 = x3(Ln) == x3(Ln - 2) + x2(Ln - 2).shift((Ln - 3 + s) // 2) + x1(Ln - 2).shift(Ln - 3 + s)
                    bad["S"] += (not e1) + (not e2) + (not e3)
                else:
                    lhs = X(Ln, 2, s) - X(Ln - 2, 2, s)
                    rhs = X(Ln - 2, 1, 5 - s).shift((Ln + 2 - s) // 2) + X(Ln - 1, 1, s).shift((Ln - 2 + s) // 2)
                    bad["D"] += not (lhs == rhs)
    print(f"  {n} values X_L(r, s); failures: {bad}")
    print("  X_3(2,1) =", X(3, 2, 1), "; X_4(1,1) =", X(4, 1, 1))
    return all(v == 0 for v in bad.values())


def block_b(MX=20):
    print(f"== 15c.1b Theorem 137 (a), (b), (d) for m, n <= {MX} ==")
    T = coeff_tables(MX + 4)
    from t133 import seqs131, seqs132
    a, b, c, e = seqs131(MX + 4)
    A, B, co, eo = seqs132(MX + 4)
    q1 = 1 + q
    bad = []
    for m in range(0, MX + 1):
        chk = [
            ("a", a[m], X(2 * m, 1, 1)), ("b", b[m], -X(2 * m, 1, 3)), ("c", c[m], -X(2 * m, 3, 1).shift(2)),
            ("e", e[m], X(2 * m, 3, 3)), ("A+", A[m] + q1 * B[m], X(2 * m + 1, 1, 2)), ("B", B[m], X(2 * m + 1, 1, 4)),
            ("c0+", co[m] + q1 * eo[m], -X(2 * m + 1, 3, 2).shift(2)), ("e0", eo[m], -X(2 * m + 1, 3, 4)),
            ("g", T["g"][m], X(2 * m + 1, 2, 1)), ("h", T["h"][m], -X(2 * m + 1, 2, 3).shift(-1)),
            ("go+", T["go"][m] + q1 * T["ho"][m], X(2 * m, 2, 2)), ("ho", T["ho"][m], X(2 * m, 2, 4).shift(-1)),
            ("d1", c[m + 1] - c[m], -q * a[m + 1] + q * (1 - L.mono(2 * m + 1)) * a[m]),
            ("d2", e[m + 1] - e[m], -q * b[m + 1] + q * (1 - L.mono(2 * m + 1)) * b[m]),
            ("d3", co[m + 1] - co[m], -L.mono(2) * A[m + 1] + L.mono(2) * (1 - L.mono(2 * m + 2)) * A[m]),
            ("d4", eo[m + 1] - eo[m], -L.mono(2) * B[m + 1] + L.mono(2) * (1 - L.mono(2 * m + 2)) * B[m]),
        ]
        for nm, x, y in chk:
            if not (x == y):
                bad.append((nm, m))
    for n in range(-1, MX + 1):
        G, H, Go, Ho = T["G"][n], T["H"][n], T["Go"][n], T["Ho"][n]
        chk = [("G1", G, X(2 * n + 3, 1, 4)), ("G2", G, X(2 * n + 2, 3, 1)), ("G3", G, X(2 * n + 3, 4, 1).shift(-n)),
               ("H1", H, -X(2 * n + 3, 1, 2).shift(-2)), ("H2", H, -X(2 * n + 2, 3, 3).shift(-2)), ("H3", H, -X(2 * n + 3, 4, 3).shift(-n - 3)),
               ("Go1", Go + q1 * Ho, X(2 * n + 2, 1, 3)), ("Go2", Go + q1 * Ho, X(2 * n + 2, 4, 2).shift(-n)),
               ("Ho1", Ho, X(2 * n + 2, 1, 1).shift(-2)), ("Ho2", Ho, X(2 * n + 2, 4, 4).shift(-n - 3))]
        if n >= 0:
            chk += [("Go3", Go + q1 * Ho, X(2 * n + 1, 3, 2)), ("Ho3", Ho, X(2 * n + 1, 3, 4).shift(-2))]
        for nm, x, y in chk:
            if not (x == y):
                bad.append((nm, n))
    # controls: b_m against +X (sign) and G against X_{2n+3}(1, 2)
    ctl = sum(1 for m in range(1, 10) if b[m] == X(2 * m, 1, 3)) + sum(1 for n in range(0, 9) if T["G"][n] == X(2 * n + 3, 1, 2))
    print(f"  failures: {bad[:10]} ({len(bad)}); controls that wrongly agree: {ctl}")
    return not bad and ctl == 0


def block_c(N=250):
    print(f"== 15c.1c Durfee rectangle identity and Lemma P115 to Q^{N} ==")
    NP = N + 300                          # extra precision: X_L and N(s, 2r) have negative exponents for r, s outside 1..4
    qinv = ONE
    for j in range(1, NP):
        geo = L(0, P([1 if k % j == 0 else 0 for k in range(NP)]))
        qinv = mul(qinv, geo, NP)         # 1/(Q)_inf mod Q^NP
    ok = True
    for d in range(-6, 7):
        tot = ZERO
        for n1 in range(0, N + 1):
            n2 = n1 + d
            if n2 < 0:
                continue
            if n1 * n2 >= N:
                break
            tot = tot + mul(invpoch(n1, N + 2), invpoch(n2, N + 2), N + 2).shift(n1 * n2)
        ok &= trunc(tot, N) == trunc(qinv, N)
    print("  Durfee: sum_{n2-n1=d} Q^{n1 n2}/((Q)_n1 (Q)_n2) = 1/(Q)_inf, d = -6..6:", ok)
    okp = True; cnt = 0; badp = []
    for r in range(-3, 9):
        for s in range(-3, 9):
            tot = ZERO
            Ln = abs(r - s) % 2
            while Ln * Ln // 4 - 30 * (abs(r) + abs(s) + 2) < N:
                x = X(Ln, r, s)
                if x is not None and not x.iszero():
                    ex = (Ln * Ln - (r - s) ** 2) // 4
                    tot = tot + mul(x.shift(ex), invpoch(Ln, NP), N + 2)
                Ln += 2
                if Ln > 80:
                    break
            Nrs = ZERO
            for n in range(-12, 13):
                e1 = n * (45 * n + 9 * s - 10 * r); e2 = (5 * n + s) * (9 * n + 2 * r)
                if e1 < NP: Nrs = Nrs + L.mono(e1)
                if e2 < NP: Nrs = Nrs - L.mono(e2)
            rhs = mul(Nrs, qinv, N)
            cnt += 1
            good = trunc(tot, N) == rhs
            okp &= good
            if not good:
                badp.append((r, s))
    print(f"  Lemma P115 for {cnt} pairs (r, s) in -3..8: {okp}; failing pairs: {badp[:40]}")
    return ok and okp


def block_d():
    print("== 15c.1d Macdonald identity of type C_n (determinant form), and the general statement ==")
    mp.mp.dps = 40
    rnd = random.Random(1501)
    th = lambda x, p: mp.qp(x, p) * mp.qp(p / x, p)
    worst = mp.mpf(0)
    for n in range(1, 5):
        for trial in range(5):
            p = mp.mpf(rnd.uniform(0.05, 0.4)) * mp.exp(1j * rnd.uniform(-1, 1))
            xs = [mp.mpc(rnd.uniform(0.6, 1.4), rnd.uniform(-0.4, 0.4)) for _ in range(n)]
            M = mp.matrix(n, n)
            for i in range(n):
                for j in range(1, n + 1):
                    xi = xs[i]
                    M[i, j - 1] = xi ** (j - n - 1) * th(-p ** j * xi ** (2 * n + 2), p ** (2 * n + 2)) - xi ** (n + 1 - j) * th(-p ** j * xi ** (-2 * n - 2), p ** (2 * n + 2))
            lhs = mp.det(M)
            rhs = (mp.qp(p, p) ** n / mp.qp(p ** (2 * n + 2), p ** (2 * n + 2)) ** n)
            for i in range(n):
                rhs *= th(xs[i] ** 2, p) / xs[i]
            for i in range(n):
                for j in range(i + 1, n):
                    rhs *= th(xs[i] * xs[j], p) * th(xs[i] / xs[j], p) / xs[i]
            worst = max(worst, abs(lhs / rhs - 1))
    print("  C_n, n = 1..4, five random (p, x) each: max |lhs/rhs - 1| =", mp.nstr(worst, 3))
    ok = worst < mp.mpf(10) ** -30

    def Nk(k, rho, sig, Qv):
        pp, ppp = k + 1, 2 * k + 1
        s = mp.mpc(0)
        for n in range(-30, 31):
            s += Qv ** (n * (pp * ppp * n + ppp * rho - pp * sig)) - Qv ** ((pp * n + rho) * (ppp * n + sig))
        return s

    # exact as series for k <= 5? numerically at two Q for k = 1..7
    for k in range(1, 8):
        res = []
        for Qv in (mp.mpf("0.31"), mp.mpf("0.45") * mp.exp(0.7j)):
            M = mp.matrix(k, k)
            for rho in range(1, k + 1):
                for l in range(1, k + 1):
                    M[rho - 1, l - 1] = Qv ** (-rho * l) * Nk(k, rho, 2 * l, Qv)
            lhs = mp.det(M)
            rhs = Qv ** mp.mpf(-k * (k + 1) * (2 * k + 1) / 6.0) * mp.qp(Qv) ** k
            res.append(abs(lhs / rhs - 1))
            # control: exponent shifted by one
        ctl = abs(lhs / (rhs * Qv) - 1)
        print(f"  k={k}: |det/rhs - 1| at two Q: {mp.nstr(res[0], 3)}, {mp.nstr(res[1], 3)}; control (exponent +1) {mp.nstr(ctl, 3)}")
        ok &= max(res) < mp.mpf(10) ** -25 and ctl > 0.1
    return ok


def block_e(MX=12):
    print(f"== 15c.1e Corollary 18 for i, m <= {MX} ==")
    bad = 0
    for i in range(0, MX + 1):
        for m in range(0, MX + 1):
            if not (J(i, m + 1) - J(i, m) == -q * K(i, m + 1) + q * (1 - L.mono(2 * m + 1)) * K(i, m)):
                bad += 1
            if not (Jo(i, m + 1) - Jo(i, m) == -q * Ko(i, m + 1) + q * (1 - L.mono(2 * m + 2)) * Ko(i, m)):
                bad += 1
    print(f"  failures: {bad} of {2 * (MX + 1) ** 2}")
    return bad == 0


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abcde"
    r = {}
    for k, f in (("a", block_a), ("b", block_b), ("c", block_c), ("d", block_d), ("e", block_e)):
        if k in which:
            r[k] = f()
            print(f"   [{time.time() - T0:.0f}s]")
    print("15c.1 results:", r, f"({time.time() - T0:.0f}s)")
