"""Round 13d, block 2: Theorem 131 and Lemma P109 (v137), and Lemma P110.

Own code (sums.py, lp.py; sympy for the certificates).
 a  Lemma P109 (b): R_d, S_d from their definitions vs the recursions and (R), d <= 14
 b  the two certificates (A), (B) as identities of rational functions in
    x = Q^d, w, Q, R_d, R_{d-1}, D = (Qw;Q)_{2d-2} (generic d >= 1, using (R) only);
    the same with the actual R_d for d = 1..8; boundary values G_1; z-orders of G_d;
    the derivation of the system (c) as identities; the inhomogeneous terms
 c  Lemma P109 (a): coefficients of F_m/(1-z), H_m/(1-z) vs K(i,m), J(i,m) (z-series
    with exact Laurent coefficients), m <= 4, -m <= i <= 8
 d  Theorem 131 (a) on the finite sums, including negative i: where each relation holds
 e  Theorem 131 (b), (c): rank-two formula for i, m <= 25; a_m = C_m, b_m = C_m - D_m;
    rank exactly two; (e); reflection (d) for i, m <= 25 (brief: <= 10)
 f  Lemma P110 (C1)-(C4)
"""
import sys, time
import sympy as sp
from lp import L, gb, ONE, ZERO
from sums import K, Lsum, J, Pfam, E

Qs, w, x, Rd, Rd1, D, z = sp.symbols("Q w x R_d R_dm1 D z")


def Rpoly(d):
    return sum(Qs ** (2 * a * a) * w ** a * sp.prod([(1 - Qs ** (d - j)) / (1 - Qs ** (j + 1)) for j in range(2 * a)])
               for a in range(0, d // 2 + 1))


def qbin(n, k):
    if k < 0 or k > n or n < 0:
        return sp.Integer(0)
    return sp.cancel(sp.prod([(1 - Qs ** (n - j)) / (1 - Qs ** (j + 1)) for j in range(k)]))


def R_(d):
    return sp.expand(sp.cancel(sum(Qs ** (2 * a * a) * w ** a * qbin(d, 2 * a) for a in range(0, d // 2 + 1))))


def S_(d):
    return sp.expand(sp.cancel(-sum(Qs ** (2 * a * a - 2 * a + 1) * w ** a * qbin(d, 2 * a - 1) for a in range(1, d // 2 + 2))))


def block_a(N=14):
    print(f"== 13d.2a Lemma P109 (b), d <= {N} ==")
    R = [R_(d) for d in range(N + 2)]
    S = [S_(d) for d in range(N + 2)]
    ok = R[0] == 1 and S[0] == 0
    for d in range(1, N + 1):
        ok &= sp.expand(R[d] - (R[d - 1] - Qs ** (d - 1) * S[d - 1])) == 0
        ok &= sp.expand(S[d] - (S[d - 1] - Qs ** d * w * R[d - 1])) == 0
        ok &= sp.expand(Qs ** d * S[d] - (R[d] - R[d + 1])) == 0
        ok &= sp.expand(R[d + 1] - ((1 + Qs) * R[d] - Qs * (1 - Qs ** (2 * d - 1) * w) * R[d - 1])) == 0
    # (t;Q)_d = R_d + S_d / t with t^2 = Q w  (Remark 1 of v137)
    t = sp.symbols("t")
    ok2 = True
    for d in range(0, 9):
        lhs = sp.expand(sp.prod([1 - t * Qs ** j for j in range(d)]))
        rhs = sp.expand((R[d] + S[d] / t).subs(w, t ** 2 / Qs))
        ok2 &= sp.expand(lhs - rhs) == 0
    print("  recursions, Q^d S_d = R_d - R_{d+1}, (R):", ok, "; (t;Q)_d = R_d + S_d/t (d<=8):", ok2)
    print("  R_2 =", R[2], "; S_2 =", S[2])
    return ok and ok2, R, S


def block_b(R, S):
    print("== 13d.2b certificates (A), (B): generic d, concrete d, boundary terms ==")
    zz = 1 / w
    Rp1 = (1 + Qs) * Rd - (Qs - x ** 2 * w) * Rd1          # (R) at d
    fac = (1 - x ** 2 * w / Qs) * (1 - x ** 2 * w)          # D_{2d} / D_{2d-2}
    # (A): term_d = Q^d (R_{d+1} - Q^{2d} w R_d)/D_{2d};  G_d = z Q^{1-d}(R_d - R_{d-1})/D_{2d-2}
    termA = x * (Rp1 - x ** 2 * w * Rd) / (D * fac)
    GA_d = zz * Qs / x * (Rd - Rd1) / D
    GA_d1 = zz * Qs / (Qs * x) * (Rp1 - Rd) / (D * fac)
    resA = sp.simplify(sp.together(termA - (GA_d1 - GA_d)))
    # (B): term_d = Q^d[(Q^{2d}w - 1 - Q)(R_d - R_{d+1}) + Q^2 R_d]/D_{2d}
    termB = x * ((x ** 2 * w - 1 - Qs) * (Rd - Rp1) + Qs ** 2 * Rd) / (D * fac)
    GB_d = (Qs ** 2 / x * zz * (Rd - Rd1) + Qs * x * Rd1) / D
    GB_d1 = (Qs ** 2 / (Qs * x) * zz * (Rp1 - Rd) + Qs * Qs * x * Rd) / (D * fac)
    resB = sp.simplify(sp.together(termB - (GB_d1 - GB_d)))
    print("  generic identity residues: (A)", resA, " (B)", resB)
    # controls: perturb the certificate
    ctlA = sp.simplify(sp.together(termA - (GA_d1 - GA_d) * (1 + x * 0 + 0) + zz * Rd1 / D)) != 0
    print("  control (certificate + z R_{d-1}/D):", ctlA)
    # the differences F0 - F1 - H0 and H1 - (1+Q)H0 + Q^2F0 termwise
    ok = resA == 0 and resB == 0
    # concrete d with the actual polynomials, D_{2d} = (Qw;Q)_{2d}
    def Dn(n):
        return sp.prod([1 - Qs ** j * w for j in range(1, n + 1)])
    okc = True
    for d in range(1, 9):
        X = Qs ** d
        tA = X * (R[d + 1] - X ** 2 * w * R[d]) / Dn(2 * d)
        gA = lambda dd: zz * Qs ** (1 - dd) * (R[dd] - R[dd - 1]) / Dn(2 * dd - 2)
        tB = X * ((X ** 2 * w - 1 - Qs) * (R[d] - R[d + 1]) + Qs ** 2 * R[d]) / Dn(2 * d)
        gB = lambda dd: (Qs ** (2 - dd) * zz * (R[dd] - R[dd - 1]) + Qs ** (dd + 1) * R[dd - 1]) / Dn(2 * dd - 2)
        okc &= sp.cancel(sp.together(tA - gA(d + 1) + gA(d))) == 0
        okc &= sp.cancel(sp.together(tB - gB(d + 1) + gB(d))) == 0
        # also the claimed term forms from the definitions of F, H:
        # F0-F1-H0 term = Q^d R_d - w Q^{3d} R_d - Q^{2d} S_d
        okc &= sp.expand(X * R[d] - w * X ** 3 * R[d] - X ** 2 * S[d] - X * (R[d + 1] - X ** 2 * w * R[d])) == 0
        # H1-(1+Q)H0+Q^2F0 term = w Q^{4d} S_d - (1+Q) Q^{2d} S_d + Q^2 Q^d R_d
        okc &= sp.expand(w * X ** 4 * S[d] - (1 + Qs) * X ** 2 * S[d] + Qs ** 2 * X * R[d]
                         - X * ((X ** 2 * w - 1 - Qs) * (R[d] - R[d + 1]) + Qs ** 2 * R[d])) == 0
    print("  concrete d = 1..8 (actual R_d, S_d, (Qw;Q)_{2d}); term forms from F, H:", okc)
    # d = 0 terms and G_1
    t0A = sp.expand(R[1] - w * R[0])
    t0B = sp.expand(w * S[0] - (1 + Qs) * S[0] + Qs ** 2 * R[0])
    G1A = sp.simplify(zz * (R[1] - R[0]))
    G1B = sp.simplify(Qs * zz * (R[1] - R[0]) + Qs ** 2 * R[0])
    print(f"  d=0 terms: (A) {t0A}  (B) {t0B};  G_1: (A) {G1A}  (B) {G1B}")
    okb = t0A == 1 - w and t0B == Qs ** 2 and G1A == 0 and G1B == Qs ** 2
    # z-orders: R_d - R_{d-1} has w-degree <= floor(d/2); 1/(Qw;Q)_{2d-2} = z^{2d-2} * (unit)
    ordA, ordB = [], []
    for d in range(1, 15):
        degw = sp.degree(sp.expand(R[d] - R[d - 1]), w) if d > 1 else -10 ** 9
        degw1 = sp.degree(R[d - 1], w)
        ordA.append(1 + (2 * d - 2) - degw if d > 1 else None)
        ordB.append(min(1 + 2 * d - 2 - degw, 2 * d - 2 - degw1) if d > 1 else None)
    print("  lower bounds for the z-order of G_d, d=2..14: (A)", ordA[1:], " (B)", ordB[1:])
    okz = all(o >= 1.5 * dd - 2 for dd, o in zip(range(2, 15), ordA[1:])) and \
        all(o >= 1.5 * dd - 2.5 for dd, o in zip(range(2, 15), ordB[1:]))
    print("  orders >= 3d/2 - 2 (A) / 3d/2 - 5/2 (B), increasing to infinity:", okz)
    # derivation of (c): pi_d rho_d = rho_{d-1} - Q^{d-1} sigma_{d-1} etc.
    okd = True
    for d in range(1, 10):
        X = Qs ** d
        pi = (1 - X ** 2 * w / Qs) * (1 - X ** 2 * w)
        okd &= sp.cancel(pi * R[d] / Dn(2 * d) - (R[d - 1] - Qs ** (d - 1) * S[d - 1]) / Dn(2 * d - 2)) == 0
        okd &= sp.cancel(pi * S[d] / Dn(2 * d) - (S[d - 1] - X * w * R[d - 1]) / Dn(2 * d - 2)) == 0
        okd &= sp.expand(pi - (1 - (1 + 1 / Qs) * w * X ** 2 + w ** 2 * X ** 4 / Qs)) == 0
    # inhomogeneous terms
    inh1 = sp.simplify(Qs * w ** 3 * (1 - w) * (1 - w / Qs) / (1 - zz) - (w ** 5 - Qs * w ** 4))
    inh2 = sp.simplify(-(1 - w) / (1 - zz) - w)
    print("  pi_d relations d<=9:", okd, "; inhomogeneous terms (m=3; and (A)):", inh1, inh2)
    return ok and okc and okb and okz and okd and inh1 == 0 and inh2 == 0


# ---------------- z-series with exact Laurent coefficients -----------------

def zmul(A, B, N):
    C = {}
    for i, a in A.items():
        for j, b in B.items():
            if i + j > N:
                continue
            C[i + j] = C.get(i + j, ZERO) + a * b
    return C


def geo_prod(n, N):
    """prod_{j=1}^{n} 1/(1 - z Q^{-j}) truncated at z^N."""
    S = {0: ONE}
    for j in range(1, n + 1):
        G = {k: L.mono(-j * k) for k in range(N + 1)}
        S = zmul(S, G, N)
    return S


def FH_series(m, N, which, off=1):
    """F_m (which='F') or H_m ('H') as dict z-power -> L, truncated at z^N.
    off = 1 gives v137 (Q^{(2m+1)d}), off = 2 gives v138's calF (Q^{(2m+2)d}) with w^{m+1}."""
    out = {}
    wpow = m if off == 1 else m + 1
    for d in range(0, 2 * N + 2 * m + 6):
        if 1.5 * d - wpow - 2 > N:
            break
        gp = geo_prod(2 * d, N + wpow + d + 2)
        # R_d or S_d coefficient of w^a
        if which == "F":
            terms = [(a, gb(d, 2 * a).shift(2 * a * a)) for a in range(0, d // 2 + 1)]
            qexp = (2 * m + off) * d
        else:
            terms = [(a, -gb(d, 2 * a - 1).shift(2 * a * a - 2 * a + 1)) for a in range(1, d // 2 + 2)]
            qexp = (2 * m + off + 1) * d
        for a, c in terms:
            if c.iszero():
                continue
            zp = 2 * d - a - wpow
            coef = c.shift(qexp - d * (2 * d + 1))
            for k, g in gp.items():
                if zp + k > N:
                    continue
                out[zp + k] = out.get(zp + k, ZERO) + coef * g
    return out


def block_c(N=8, mmax=4):
    print(f"== 13d.2c Lemma P109 (a): generating functions, m <= {mmax}, i <= {N} ==")
    ok = True
    for m in range(mmax + 1):
        for which, fn in (("F", K), ("H", J)):
            ser = FH_series(m, N, which)
            lo = min(ser)
            acc = ZERO
            for i in range(lo, N + 1):
                acc = acc + ser.get(i, ZERO)
                val = fn(i, m) if i >= -m else ZERO
                if not (acc == val):
                    ok = False
                    print("   mismatch", which, m, i)
            # below -m the partial sums must vanish
        print(f"  m={m}: lowest z-power in F_m: {min(FH_series(m, 2, 'F'))}; coefficients agree so far: {ok}")
    return ok


def block_d(I=9, Mx=7):
    print("== 13d.2d Theorem 131 (a) on finite sums, i from -m-3 to 9 ==")
    def Kx(i, m):
        return K(i, m) if i + m >= 0 else ZERO
    def Jx(i, m):
        return J(i, m) if i + m >= 0 else ZERO
    fails = {"A": [], "B": [], "a": [], "b": []}
    for m in range(0, Mx + 1):
        for i in range(-m - 3, I + 1):
            if m == 0:
                if not (Kx(i, 1) == Kx(i, 0) - Jx(i, 0)):
                    fails["A"].append(i)
                if not (Jx(i, 1) == (1 + L.mono(1)) * Jx(i, 0) - L.mono(2) * Kx(i, 0)):
                    fails["B"].append(i)
            X1 = L.mono(2 * m + 1)
            a = (1 + L.mono(1)) * Kx(i, m + 1) - L.mono(1) * (1 - X1) * Kx(i, m) - L.mono(2 * m + 2) * Jx(i, m)
            if not (Kx(i, m + 2) == a):
                fails["a"].append((m, i))
            b = (1 + L.mono(1)) * Jx(i, m + 1) - L.mono(1) * (1 - L.mono(2 * m + 2)) * Jx(i, m) - L.mono(2 * m + 4) * Kx(i, m + 1)
            if not (Jx(i, m + 2) == b):
                fails["b"].append((m, i))
    print("  (A) fails at i =", fails["A"], " (claimed: only i = -1)")
    print("  (B) fails at i =", fails["B"], " (claimed: never)")
    print("  (a) fails at (m,i) =", fails["a"], " (claimed: only i < -m)")
    print("  (b) fails at (m,i) =", fails["b"], " (claimed: never)")
    ok = fails["A"] == [-1] and fails["B"] == [] and fails["b"] == [] and all(i < -m for m, i in fails["a"])
    return ok


def block_e(N=25):
    print(f"== 13d.2e Theorem 131 (b)-(e), i, m <= {N} ==")
    q = L.mono(1)
    C = [K(0, m) for m in range(N + 1)]
    Dm = [K(1, m) for m in range(N + 1)]
    # recurrences of (b)
    a = [ONE, ONE]; b = [ZERO, -ONE]; c = [ZERO, -L.mono(2)]; e = [ONE, 1 + q]
    for m in range(0, N - 1):
        a.append((1 + q) * a[m + 1] - q * (1 - L.mono(2 * m + 1)) * a[m] - L.mono(2 * m + 2) * c[m])
        c.append((1 + q) * c[m + 1] - q * (1 - L.mono(2 * m + 2)) * c[m] - L.mono(2 * m + 4) * a[m + 1])
        b.append((1 + q) * b[m + 1] - q * (1 - L.mono(2 * m + 1)) * b[m] - L.mono(2 * m + 2) * e[m])
        e.append((1 + q) * e[m + 1] - q * (1 - L.mono(2 * m + 2)) * e[m] - L.mono(2 * m + 4) * b[m + 1])
    okc = all(a[m] == C[m] and b[m] == C[m] - Dm[m] for m in range(N + 1))
    print("  a_m = C_m and b_m = C_m - D_m, m <= %d:" % N, okc)
    ok_rank = True
    ok_J = True
    ok_ref = True
    for i in range(N + 1):
        K0, K1 = K(i, 0), K(i, 1)
        J0 = J(i, 0)
        for m in range(N + 1):
            Kim = K(i, m)
            if not (Kim == C[m] * K0 + (Dm[m] - C[m]) * (K1 - K0)):
                ok_rank = False
                print("   rank-two fails", i, m)
            if m <= 12 and not (J(i, m) == c[m] * K0 + e[m] * J0):
                ok_J = False
            if not (Kim == K(m, i).reflect()):
                ok_ref = False
                print("   reflection fails", i, m)
    print("  rank-two formula K(i,m) = C_m K(i,0) + (D_m - C_m)(K(i,1) - K(i,0)):", ok_rank)
    print("  J(i,m) = c_m K(i,0) + e_m J(i,0) (m <= 12):", ok_J)
    print("  reflection K(i,m)(Q) = K(m,i)(1/Q), i, m <= %d:" % N, ok_ref)
    minor = K(0, 0) * K(1, 1) - K(0, 1) * K(1, 0)
    print("  minor at {0,1}^2:", minor, "; C_2, D_2 =", C[2], "|", Dm[2])
    # (e)
    oke = all(K(i, 2) == (1 + q + L.mono(2)) * K(i, 1) - q * K(i, 0) for i in range(N + 1))
    # symmetric form K = u_i(Q) u_m(1/Q) + v_i(Q) v_m(1/Q)
    u = [K(i, 0) for i in range(N + 1)]
    v = [K(i, 1) - K(i, 0) for i in range(N + 1)]
    oks = all(K(i, m) == u[i] * u[m].reflect() + v[i] * v[m].reflect() for i in range(13) for m in range(13))
    print("  (e):", oke, "; symmetric form (i, m <= 12):", oks)
    # controls: the rank-two formula with C_m and D_m swapped fails
    ctl = sum(1 for i in range(2, 8) for m in range(2, 8)
              if not (K(i, m) == Dm[m] * K(i, 0) + (C[m] - Dm[m]) * (K(i, 1) - K(i, 0))))
    print(f"  control (C, D swapped) fails at {ctl}/36")
    # W_m Casoratian values quoted in v137 Remark 2
    W = [C[m] * Dm[m + 1] - C[m + 1] * Dm[m] for m in range(3)]
    print("  W_m = C_m D_{m+1} - C_{m+1} D_m, m=0..2:", W)
    return okc and ok_rank and ok_J and ok_ref and minor == 1 and oke and oks and ctl == 36


def block_f():
    print("== 13d.2f Lemma P110 (C1)-(C4) ==")
    bad = {"C1": 0, "C2": 0, "C3": 0, "C1cond": []}
    n = 0
    for dl in range(-3, 4):
        for M in range(-2, 9):
            for ka in range(-1, 7):
                n += 1
                for eps in (0, 1):
                    lhs = Pfam(eps, dl, M + 1, ka)
                    rhs = Pfam(eps, dl, M, ka) + Pfam(eps, dl - 1, M + 1, ka).shift(M + 1)
                    if not (lhs == rhs):
                        if M >= -eps - dl:
                            bad["C1"] += 1
                        else:
                            bad["C1cond"].append((eps, dl, M))
                if not (Pfam(1, dl, M, ka) == Pfam(0, dl + 1, M, ka) + Pfam(1, dl + 2, M - 2, ka).shift(3 + 2 * dl - ka)):
                    bad["C2"] += 1
                br = gb(M + dl, dl) if M >= 0 else ZERO
                if not (Pfam(0, dl, M, ka) == Pfam(1, dl + 3, M - 3, ka).shift(6 + 3 * dl - 2 * ka)
                        + Pfam(0, dl + 2, M - 2, ka).shift(2 + 2 * dl - ka) + br):
                    bad["C3"] += 1
    # failures of C1 outside its condition (where both sides are not trivially empty)
    nontriv = sorted(set(t for t in bad["C1cond"]))
    print(f"  {n} (delta, M, kappa); (C1) fails inside its condition: {bad['C1']}; (C2): {bad['C2']}; (C3): {bad['C3']}")
    print("  (C1) fails outside its condition at (eps, delta, M):", nontriv[:12], "...")
    okc4 = True
    for i in range(0, 12):
        v = K(i, 1) - K(i, 0)
        okc4 &= v == Pfam(0, -1, i + 1, 2 * i).shift(i + 1)
        if i >= 1:
            okc4 &= v == Pfam(1, 1, i - 1, 2 * i).shift(2 - 2 * i)
    print("  (C4), i < 12:", okc4)
    return bad["C1"] == 0 and bad["C2"] == 0 and bad["C3"] == 0 and okc4


if __name__ == "__main__":
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else "abcdef"
    r = {}
    if "a" in which or "b" in which:
        oka, R, S = block_a()
        r["a"] = oka
        if "b" in which:
            r["b"] = block_b(R, S)
    if "c" in which: r["c"] = block_c()
    if "d" in which: r["d"] = block_d()
    if "e" in which: r["e"] = block_e()
    if "f" in which: r["f"] = block_f()
    print("13d.2 results:", r, f"({time.time() - t0:.1f}s)")
