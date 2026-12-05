"""Round 13d, block 3: Theorem 132 and Lemma P111 (v138), the odd array.

Own code.
 a  the certificate of Lemma P111 (c) with c3, c4 symbolic (generic d), and at d = 1..8;
    the d = 0 term, G_1, and the final relation (A deg), (B deg); the inhomogeneous terms
 b  "relations of this shape form exactly a two-parameter family": linear algebra over an
    ansatz box for G_d = [alpha R_d + beta R_{d-1}]/(Qw;Q)_{2d-2}, at two rational Q
 c  Lemma P111 (a): generating functions vs K deg, J deg, m <= 4
 d  Theorem 132 (a) on finite sums with negative i (where each relation holds)
 e  Theorem 132 (b)-(d): K deg(i,m) = A_m U_i + B_m V_i and Q J deg = c U + e V for
    i, m <= 25; U0, V0, U1, V1; reflection i, m <= 25; the quoted A_2, A_3, B_2, B_3
"""
import sys, time
import sympy as sp
from lp import L, gb, ONE, ZERO
from sums import Ko, Lo, Jo, K
from t131 import R_, S_, FH_series, block_a as p109b

Qs, w, x, Rd, Rd1, D, c3, c4 = sp.symbols("Q w x R_d R_dm1 D c3 c4")
zz = 1 / w


def cert_parts(C3, C4):
    c1 = C4 * (Qs ** 3 - 1 - 1 / Qs) + C3 * (Qs - 1 - 1 / Qs)
    c2 = C4 * (Qs + 1 / Qs) + C3 / Qs
    return c1, c2


def block_a(R, S):
    print("== 13d.3a certificate of Lemma P111 (c), c3, c4 symbolic ==")
    c1, c2 = cert_parts(c3, c4)
    C = c3 + c4
    Rp1 = (1 + Qs) * Rd - (Qs - x ** 2 * w) * Rd1
    fac = (1 - x ** 2 * w / Qs) * (1 - x ** 2 * w)
    Sd_x = (Rd - Rp1)  # Q^d S_d
    T = (c1 * x ** 2 * Rd + c2 * w * x ** 4 * Rd + c3 * x ** 2 * Sd_x + c4 * w * x ** 4 * Sd_x) / (D * fac)
    Gd = (-C * zz * Rd + (c4 * Qs * x ** 2 + C * Qs * zz) * Rd1) / D
    Gd1 = (-C * zz * Rp1 + (c4 * Qs ** 3 * x ** 2 + C * Qs * zz) * Rd) / (D * fac)
    res = sp.simplify(sp.together(T - (Gd1 - Gd)))
    print("  generic residue:", res)
    # control: wrong c1
    Tbad = T + x ** 2 * Rd / (D * fac)
    print("  control (c1 + 1):", sp.simplify(sp.together(Tbad - (Gd1 - Gd))) != 0)
    def Dn(n):
        return sp.prod([1 - Qs ** j * w for j in range(1, n + 1)])
    okc = True
    for d in range(1, 9):
        X = Qs ** d
        Td = (c1 * X ** 2 * R[d] + c2 * w * X ** 4 * R[d] + c3 * X ** 3 * S[d] + c4 * w * X ** 5 * S[d]) / Dn(2 * d)
        G = lambda dd: (-C * zz * R[dd] + (c4 * Qs ** (2 * dd + 1) + C * Qs * zz) * R[dd - 1]) / Dn(2 * dd - 2)
        okc &= sp.cancel(sp.together(Td - G(d + 1) + G(d))) == 0
    print("  concrete d = 1..8 with c3, c4 symbolic:", okc)
    G1 = sp.simplify(-C * zz * R[1] + (c4 * Qs ** 3 + C * Qs * zz) * R[0])
    print("  G_1 =", sp.factor(G1), " (claimed c4 Q^3 - (c3+c4)(1-Q) z)")
    okG = sp.simplify(G1 - (c4 * Qs ** 3 - C * (1 - Qs) * zz)) == 0
    fin = sp.simplify(Qs * w * (c1 + c2 * w - G1) - (w - 1) * (c3 * (w + Qs ** 2 - Qs) + c4 * ((1 + Qs ** 2) * w + Qs ** 2 - Qs)))
    print("  final relation residue:", fin)
    # (A deg), (B deg) from (1,0), (0,1)
    for (a3, a4, name) in ((1, 0, "A"), (0, 1, "B")):
        k1, k2 = cert_parts(a3, a4)
        print(f"  ({name} deg): c1 = {sp.factor(k1)}, c2 = {sp.factor(k2)}; times Q:",
              sp.expand(Qs * k1), "|", sp.expand(Qs * k2))
    inh = [sp.simplify(Qs * w ** 3 * (1 - w) * (1 - w / Qs) / (1 - zz) - (w ** 5 - Qs * w ** 4)),
           sp.simplify((w - 1) * (w + Qs ** 2 - Qs) / (1 - zz) - (w ** 2 + (Qs ** 2 - Qs) * w)),
           sp.simplify((w - 1) * ((1 + Qs ** 2) * w + Qs ** 2 - Qs) / (1 - zz) - ((1 + Qs ** 2) * w ** 2 + (Qs ** 2 - Qs) * w))]
    print("  inhomogeneous terms (m=2):", inh)
    # system (b) of P111: pi_d relations at X = Q^{2m+2} -- same as P109; summation check
    return res == 0 and okc and okG and fin == 0 and all(i == 0 for i in inh)


def block_b():
    print("== 13d.3b the family of telescoping relations of this shape ==")
    # ansatz alpha, beta = sum_{p=0..Px, r=-Rz..Rz} coef * x^p * w^r ; unknowns cc1..cc4
    out = {}
    for Qv in (sp.Rational(3, 7), sp.Rational(-5, 11)):
        for (Px, Rz) in ((4, 2), (6, 3)):
            cc = sp.symbols("k1:5")
            al = {(p, r): sp.Symbol(f"a_{p}_{r}") for p in range(Px + 1) for r in range(-Rz, Rz + 1)}
            be = {(p, r): sp.Symbol(f"b_{p}_{r}") for p in range(Px + 1) for r in range(-Rz, Rz + 1)}
            A = sum(v * x ** p * w ** r for (p, r), v in al.items())
            B = sum(v * x ** p * w ** r for (p, r), v in be.items())
            Q = Qv
            Rp1 = (1 + Q) * Rd - (Q - x ** 2 * w) * Rd1
            fac = (1 - x ** 2 * w / Q) * (1 - x ** 2 * w)
            Sx = Rd - Rp1
            T = cc[0] * x ** 2 * Rd + cc[1] * w * x ** 4 * Rd + cc[2] * x ** 2 * Sx + cc[3] * w * x ** 4 * Sx
            # G_{d+1}: x -> Q x, R_d -> R_{d+1}, R_{d-1} -> R_d ; denominators D*fac vs D
            Ash = A.subs(x, Q * x)
            Bsh = B.subs(x, Q * x)
            num = sp.expand((T - (Ash * Rp1 + Bsh * Rd) + (A * Rd + B * Rd1) * fac) * w ** (Rz + 3))
            unknowns = list(cc) + list(al.values()) + list(be.values())
            eqs = []
            P = sp.Poly(num, x, w, Rd, Rd1)
            eqs = [sp.expand(c) for c in P.coeffs()]
            M = sp.Matrix([[sp.diff(e, u) for u in unknowns] for e in eqs])
            ns = M.nullspace()
            proj = sp.Matrix([[v[i] for i in range(4)] for v in ns]) if ns else sp.zeros(0, 4)
            rk = proj.rank() if ns else 0
            out[(str(Qv), Px, Rz)] = (len(ns), rk)
            print(f"  Q = {Qv}, box x^0..x^{Px}, z^-{Rz}..z^{Rz}: kernel dim {len(ns)}, projection to (c1..c4) rank {rk}")
    return all(v == (2, 2) for v in out.values())


def block_c(N=7, mmax=4):
    print(f"== 13d.3c Lemma P111 (a): generating functions, m <= {mmax}, i <= {N} ==")
    ok = True
    for m in range(mmax + 1):
        for which, fn in (("F", Ko), ("H", Jo)):
            ser = FH_series(m, N, which, off=2)
            acc = ZERO
            for i in range(min(ser), N + 1):
                acc = acc + ser.get(i, ZERO)
                val = fn(i, m) if i >= -m - 1 else ZERO
                if not (acc == val):
                    ok = False
                    print("   mismatch", which, m, i)
    print("  all coefficients agree:", ok)
    return ok


def block_d(I=9, Mx=7):
    print("== 13d.3d Theorem 132 (a) on finite sums, i from -m-4 to 9 ==")
    q = L.mono(1)
    def Kx(i, m):
        return Ko(i, m) if i + m + 1 >= 0 else ZERO
    def Jx(i, m):
        return Jo(i, m) if i + m + 1 >= 0 else ZERO
    f = {"A": [], "B": [], "a": [], "b": []}
    for m in range(Mx + 1):
        for i in range(-m - 4, I + 1):
            if m == 0:
                if not (q * Jx(i, 0) == (1 + q - L.mono(2)) * Kx(i, 0) - Kx(i, 1)):
                    f["A"].append(i)
                if not (q * Jx(i, 1) == (1 + q - L.mono(4)) * Kx(i, 0) - (1 + L.mono(2)) * Kx(i, 1)):
                    f["B"].append(i)
            if not (Kx(i, m + 2) == (1 + q) * Kx(i, m + 1) - q * (1 - L.mono(2 * m + 2)) * Kx(i, m) - L.mono(2 * m + 3) * Jx(i, m)):
                f["a"].append((m, i))
            if not (Jx(i, m + 2) == (1 + q) * Jx(i, m + 1) - q * (1 - L.mono(2 * m + 3)) * Jx(i, m) - L.mono(2 * m + 5) * Kx(i, m + 1)):
                f["b"].append((m, i))
    for k, cl in (("A", "i != -1, -2"), ("B", "i != -1, -2"), ("a", "i >= -m-1"), ("b", "all i")):
        print(f"  ({k} deg) fails at {f[k]}  (claimed to hold for {cl})")
    return (set(f["A"]) <= {-1, -2} and set(f["B"]) <= {-1, -2} and f["b"] == []
            and all(i < -m - 1 for m, i in f["a"]))


def block_e(N=25):
    print(f"== 13d.3e Theorem 132 (b)-(d), i, m <= {N} ==")
    q = L.mono(1)
    A = [ONE, ZERO]; B = [ZERO, ONE]
    c = [1 + q - L.mono(2), ZERO]; e = [-ONE, ZERO]
    c[1] = 1 + q - L.mono(4); e[1] = -(1 + L.mono(2))
    for m in range(0, N - 1):
        A.append((1 + q) * A[m + 1] - q * (1 - L.mono(2 * m + 2)) * A[m] - L.mono(2 * m + 2) * c[m])
        c.append((1 + q) * c[m + 1] - q * (1 - L.mono(2 * m + 3)) * c[m] - L.mono(2 * m + 6) * A[m + 1])
        B.append((1 + q) * B[m + 1] - q * (1 - L.mono(2 * m + 2)) * B[m] - L.mono(2 * m + 2) * e[m])
        e.append((1 + q) * e[m + 1] - q * (1 - L.mono(2 * m + 3)) * e[m] - L.mono(2 * m + 6) * B[m + 1])
    U = [Ko(i, 0) for i in range(N + 1)]
    V = [Ko(i, 1) for i in range(N + 1)]
    print("  U0, V0, U1, V1 =", U[0], "|", V[0], "|", U[1], "|", V[1], "; det =", U[0] * V[1] - U[1] * V[0])
    okb = True; okJ = True; okr = True
    for i in range(N + 1):
        for m in range(N + 1):
            if not (Ko(i, m) == A[m] * U[i] + B[m] * V[i]):
                okb = False; print("   fails", i, m)
            if m <= 12 and i <= 12 and not (q * Jo(i, m) == c[m] * U[i] + e[m] * V[i]):
                okJ = False; print("   J fails", i, m)
            if not (Ko(i, m) == Ko(m, i).reflect()):
                okr = False
    print("  K deg(i,m) = A_m U_i + B_m V_i:", okb, "; Q J deg = c_m U_i + e_m V_i (<=12):", okJ, "; reflection:", okr)
    print("  A_2 =", A[2], "; B_2 =", B[2])
    print("  A_3 =", A[3], "; B_3 =", B[3])
    A3c = q * (1 + q + L.mono(2)) * (L.mono(5) - L.mono(4) + L.mono(2) - q - 1)
    B3c = 1 + q + 2 * L.mono(2) + L.mono(3) + L.mono(4) + L.mono(5) + L.mono(6)
    print("  quoted A_3, B_3 agree:", A[3] == A3c, B[3] == B3c, "; P_{4,1} = K deg(0,3) =", Ko(0, 3))
    # B_m non-negative coefficients (Remark 2), m <= 25
    negB = [m for m in range(N + 1) if any(cf < 0 for cf in B[m].coeffs()[1])]
    print("  m <= 25 with a negative coefficient in B_m:", negB)
    # the Cramer formulas of (c)
    okcr = all(A[m] == V[1] * Ko(0, m) - V[0] * Ko(1, m) and B[m] == Ko(1, m) - U[1] * Ko(0, m) for m in range(N + 1))
    print("  Cramer formulas of (c):", okcr)
    return okb and okJ and okr and okcr and (U[0] * V[1] - U[1] * V[0]) == 1 and A[3] == A3c and B[3] == B3c


if __name__ == "__main__":
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else "abcde"
    r = {}
    if "a" in which:
        R = [R_(d) for d in range(11)]
        S = [S_(d) for d in range(11)]
        r["a"] = block_a(R, S)
    if "b" in which: r["b"] = block_b()
    if "c" in which: r["c"] = block_c()
    if "d" in which: r["d"] = block_d()
    if "e" in which: r["e"] = block_e()
    print("13d.3 results:", r, f"({time.time() - t0:.1f}s)")
