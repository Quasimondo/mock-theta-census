"""Round 13a, Priority 2: the collapse and the identities underneath (v101, v104, v105, v107), own code from the text.
 a: Theorems 111 (v104) and 114 (v105) term by term: in the rule of v101 (k = 2) for F1(2, l), F3(2, l) and A3(2, l) the
    lattice values u_{-kappa} are kept as formal symbols; the coefficient of each u_{-kappa}, kappa <= 40, a Laurent series in Q,
    is computed exactly to Q^400 and compared with the coefficient on the right side of the theorem (Rogers' series times the
    weights of the u-sums). This is the claim "the sum over s does not depend on kappa", for every kappa separately.
 b: Lemma P83: z00 z10 - Q z01 z11 = 1, exactly to Q^3000
 c: Lemma P87 (a) for N <= 200, (b) (R00)-(R11) for j <= 100; Lemma P88 (Schur's polynomials D_k, e_k against the recursion)
    for k <= 200; Theorem 118 ((Q)_inf z = T_a) exactly to Q^3000; Theorem 115 (with a_k, b_k) to Q^2000"""
import sys
import time
import flint

T0 = time.time()
P = flint.fmpz_poly


def el():
    return "[%d s]" % (time.time() - T0)


def sh(p, s, L):
    """Q^s p truncated below degree L (s >= 0)"""
    c = p.coeffs()
    return P(([0] * s + c)[:L]) if s >= 0 else P(c[-s:][:L])


def tr(p, L):
    return P(p.coeffs()[:L])


def first_nz(p):
    for i, c in enumerate(p.coeffs()):
        if c != 0:
            return i
    return None


def inv_poch(n, L):
    """1/(Q;Q)_n to Q^{L-1}"""
    g = P([1])
    for k in range(1, n + 1):
        g = tr(g * P([1 if i % k == 0 else 0 for i in range(L)]), L)
    return g


def eta(L):
    c = [0] * L
    for n in range(-300, 301):
        e = n * (3 * n - 1) // 2
        if 0 <= e < L:
            c[e] += (-1) ** (n % 2)
    return P(c)


def gauss_rows(nmax, L):
    """rows[n][c] = [n; c] truncated at Q^{L-1}, n <= nmax (Pascal (P2): [n; c] = [n-1; c-1] + Q^c [n-1; c])"""
    rows = [[P([1])]]
    for n in range(1, nmax + 1):
        prev = rows[-1]
        row = []
        for c in range(n + 1):
            v = P(0)
            if c >= 1:
                v += prev[c - 1]
            if c <= n - 1:
                v += sh(prev[c], c, L)
            row.append(tr(v, L))
        rows.append(row)
    return rows


def zs(L):
    inv = [inv_poch(n, L) for n in range(0, 2 * int(L ** 0.5) + 4)]
    out = []
    for shf, odd in ((0, 0), (1, 1), (1, 0), (2, 1)):
        z = P(0)
        for j in range(0, len(inv) // 2):
            e = j * j + shf * j
            if e >= L:
                break
            z += sh(inv[2 * j + odd], e, L)
        out.append(tr(z, L))
    return out, inv


def part_a(L=401, KMAX=40):
    OFF = 60
    LL = L + OFF
    print("(a) Theorems 111, 114: coefficient of u_{-kappa} in the rule (k = 2), kappa = 0..%d, against the right side, exactly to Q^%d" % (KMAX, L - 1))
    MM = 45
    rows = gauss_rows(2 * MM + 2, LL)
    (z00, z01, z10, z11), inv = zs(LL)
    inv = [inv_poch(n, LL) for n in range(0, 2 * MM + 3)]

    def rule_coeffs(kind, chi):
        """dict kappa -> Q^OFF * coefficient of u_{-kappa}"""
        co = {}
        for m in range(0, MM):
            if kind == "F1":
                c = 2 * m + chi
            else:
                c = 2 * m + chi - 1
                if c < 0:
                    continue
            for j in range(0, c + 1):
                if kind == "F1":
                    kap = c - j                       # u_{j - c}
                    e = m * m + (chi - 1) * m + j * (j + 1) // 2 - m * j
                    sg = (-1) ** j
                elif kind == "F3":
                    kap = c + 1 - j                   # Q^{j-c-1} u_{j-c-1}, overall minus
                    e = -m * m + m * c + j * (j - 1) // 2 + (1 - m) * j + j - c - 1
                    sg = -(-1) ** j
                else:                                 # A3: Q^{j-c} u_{j-c}, overall minus
                    kap = c - j
                    e = -m * m + m * c + j * (j - 1) // 2 + (1 - m) * j + j - c
                    sg = -(-1) ** j
                if kap > KMAX or e + OFF >= LL:
                    continue
                assert e + OFF >= 0, (kind, m, j, e)
                term = sh(tr(rows[c][j] * inv[c], LL), e + OFF, LL)
                co[kap] = co.get(kap, P(0)) + sg * term
        return co

    def rhs(kind, chi, kap):
        """the theorem's coefficient of u_{-kappa}, times Q^OFF"""
        i, odd = kap // 2, kap % 2
        if kind == "F1":
            w = sh(inv[kap], (i * i - i) if not odd else i * i, LL)            # u-plus, u-minus weights
            if chi == 0:
                return tr(z00 * w, LL) if not odd else -tr(z01 * w, LL), 0
            return (-sh(tr(z11 * w, LL), 1, LL) if not odd else tr(z10 * w, LL)), 0
        if kind == "F3":                       # -Q^-2 (z00 v+ - z01 v-) and Q^-2 (Q z11 v+ - z10 v-)
            if not odd:
                if i == 0:
                    return P(0), 0
                w = sh(inv[2 * i - 1], (i - 1) * (i - 2), LL)
            else:
                w = sh(inv[2 * i], (i - 1) ** 2, LL)
            if chi == 0:
                v = -tr(z00 * w, LL) if not odd else tr(z01 * w, LL)
            else:
                v = sh(tr(z11 * w, LL), 1, LL) if not odd else -tr(z10 * w, LL)
            return v, -2
        # A3: w+ = sum Q^{i^2-2i} u_{-2i}/(Q)_{2i}, w- = sum Q^{i^2-i} u_{-2i-1}/(Q)_{2i+1}
        e = (i * i - 2 * i) if not odd else (i * i - i)
        if chi == 0:     # z01 w+ - Q^-1 z00 w-
            base = z01 if not odd else -z00
            extra = 0 if not odd else -1
        else:            # -z10 w+ + z11 w-
            base = -z10 if not odd else z11
            extra = 0
        tot = e + extra
        return tr(base * inv[kap], LL), tot

    for kind, chi, name in (("F1", 0, "Theorem 111, F1(2,1)"), ("F1", 1, "Theorem 111, F1(2,2)"), ("F3", 0, "Theorem 111, F3(2,1)"),
                            ("F3", 1, "Theorem 111, F3(2,2)"), ("A3", 0, "Theorem 114, A3(2,1)"), ("A3", 1, "Theorem 114, A3(2,2)")):
        co = rule_coeffs(kind, chi)
        bad = []
        for kap in range(0, KMAX + 1):
            v, s_ = rhs(kind, chi, kap)
            # v is Q^? : put on the same footing: rhs coefficient = Q^{s_} * v (v without offset) -> times Q^OFF
            ref = sh(v, OFF + s_, LL) if OFF + s_ >= 0 else None
            if kind == "F1":
                ref = sh(v, OFF, LL)
            got = co.get(kap, P(0))
            d = first_nz(tr(got - ref, LL))
            if d is not None:
                bad.append((kap, d - OFF))
        # control: the rule of this component against the right side of the other l
        nbad = 0
        for kap in range(0, KMAX + 1):
            v, s_ = rhs(kind, 1 - chi, kap)
            if first_nz(tr(co.get(kap, P(0)) - sh(v, OFF + s_, LL), LL)) is not None:
                nbad += 1
        print("   %-22s kappa = 0..%d: %s; control (right side of the other l): %d of %d coefficients differ %s" % (name, KMAX, "all coefficients equal to Q^%d" % (L - 1) if not bad else "MISMATCH at (kappa, exponent) %s" % bad[:6], nbad, KMAX + 1, el()))
        sys.stdout.flush()


def part_b(L=3001):
    (z00, z01, z10, z11), _ = zs(L)
    d = tr(z00 * z10 - sh(z01 * z11, 1, L), L) - P([1])
    print("\n(b) Lemma P83: z00 z10 - Q z01 z11 - 1: %s %s" % ("zero to Q^%d" % (L - 1) if first_nz(d) is None else "NONZERO at Q^%d" % first_nz(d), el()))


def part_c(L=3001):
    print("\n(c) Lemmas P87, P88 (Pascal-rule identities, Schur's polynomials), Theorem 118 (Rogers' identities as theta series)")
    NMAX = 201
    big = NMAX * NMAX // 4 + 10
    e = [P([1]), P([0])]
    D = [P([0]), P([1])]
    for k in range(0, NMAX + 1):
        e.append(e[k + 1] + sh(e[k], k, big))
        D.append(D[k + 1] + sh(D[k], k, big))
    bad, badR, badS = [], [], []
    row = [P([1])]                 # row n of Gaussian binomials, streamed
    for n in range(0, NMAX):
        if n > 0:
            prev = row
            row = []
            for c in range(n + 1):
                v = P(0)
                if c >= 1:
                    v += prev[c - 1]
                if c <= n - 1:
                    v += sh(prev[c], c, big)
                row.append(v)

        def gb(c, n=n, row=row):
            return row[c] if 0 <= c <= n else P(0)
        N = n
        if sum((sh(gb((N - 3 * l) // 2), l * (3 * l + 1) // 2, big) * (-1) ** (l % 2) for l in range(-N - 2, N + 3)), P(0)) != P([1]):
            bad.append(N)
        if n % 2 == 0 and n // 2 < 100:
            jj = n // 2
            r00 = sum((sh(gb(jj - 3 * m), 6 * m * m - m, big) - sh(gb(jj - 3 * m - 1), 6 * m * m + 5 * m + 1, big) for m in range(-40, 41)), P(0))
            r10 = sum((sh(gb(jj - 3 * m) - gb(jj - 3 * m - 1), 6 * m * m + 2 * m, big) for m in range(-40, 41)), P(0))
            if r00 != P([1]):
                badR.append(("R00", jj))
            if r10 != sh(P([1]), jj, big):
                badR.append(("R10", jj))
        if n % 2 == 1 and (n - 1) // 2 < 100:
            jj = (n - 1) // 2
            r01 = sum((sh(gb(jj - 3 * m + 1), 6 * m * m - m, big) - sh(gb(jj - 3 * m - 1), 6 * m * m + 5 * m + 1, big) for m in range(-40, 41)), P(0))
            r11 = sum((sh(gb(jj - 3 * m + 1), 6 * m * m - 4 * m, big) - sh(gb(jj - 3 * m - 1), 6 * m * m + 8 * m + 2, big) for m in range(-40, 41)), P(0))
            if r01 != P([1]):
                badR.append(("R01", jj))
            if r11 != sh(P([1]), jj, big):
                badR.append(("R11", jj))
        k = n + 1                   # Schur's sums for k use row k - 1 = n
        if k < NMAX:
            Dk = sum((sh(gb((k - 1 - 5 * m) // 2), m * (5 * m + 1) // 2, big) * (-1) ** (m % 2) for m in range(-60, 61)), P(0))
            ek = sum((sh(gb((k - 1 - 5 * m) // 2 + 1), m * (5 * m - 3) // 2, big) * (-1) ** (m % 2) for m in range(-60, 61)), P(0))
            if Dk != D[k]:
                badS.append(("D", k))
            if ek != e[k]:
                badS.append(("e", k))
    print("   P87 (a): P(N) = 1 for N = 0..%d: exceptions %s" % (NMAX - 1, bad))
    print("   P87 (b): (R00), (R01), (R10), (R11) for j = 0..99: exceptions %s" % badR[:5])
    print("   P88: D_k, e_k (Schur's sums) against the recursion for k = 1..%d: exceptions %s %s" % (NMAX - 1, badS[:5], el()))
    (z00, z01, z10, z11), _ = zs(L)
    et = eta(L)
    for nm, z, a in (("z00", z00, 2), ("z01", z01, 3), ("z10", z10, 1), ("z11", z11, 4)):
        c = [0] * L
        for n in range(-60, 61):
            for ex, sg in ((15 * n * n + (5 - 3 * a) * n, 1), (15 * n * n + (5 + 3 * a) * n + a, -1)):
                if 0 <= ex < L:
                    c[ex] += sg
        d = first_nz(tr(et * z, L) - P(c))
        print("   Theorem 118: (Q)_inf %s = T_%d: %s" % (nm, a, "holds to Q^%d" % (L - 1) if d is None else "FAILS at Q^%d" % d))
    print("   %s" % el())


def part_d(L=2001):
    """Theorem 115: w+-sums with a_k, b_k: N(1,2), N(3,2) (even), Q^3 N(4,2), N(2,2) (odd), divided by (Q)_inf"""
    K = 2 * int(L ** 0.5) + 10
    a = [P([1]), P([0])]
    b = [P([0]), P([1])]
    for k in range(K):
        for x in (a, b):
            x.append(tr(sh(x[k], k + 2, L) + sh(x[k + 1], 1, L), L))
    inv = [inv_poch(n, L) for n in range(0, K + 2)]
    et = eta(L)

    def Nser(r, s):
        c = [0] * L
        for n in range(-40, 41):
            for ex, sg in ((35 * n * n + (7 * r - 5 * s) * n, 1), (35 * n * n + (7 * r + 5 * s) * n + r * s, -1)):
                if 0 <= ex < L:
                    c[ex] += sg
        return P(c)
    print("\n(d) Theorem 115: (Q)_inf w+[a], w+[b], w-[a], w-[b] against N(1,2), N(3,2), Q^3 N(4,2), N(2,2)")
    # w+ = sum Q^{i^2-2i} x_{2i}/(Q)_{2i}: exponent i^2 - 2i = -1 at i = 1, so multiply by Q
    for lab, x, odd, ref in (("w+[a]", a, 0, (0, (1, 2))), ("w+[b]", b, 0, (0, (3, 2))), ("w-[a]", a, 1, (3, (4, 2))), ("w-[b]", b, 1, (0, (2, 2)))):
        s = P(0)
        for i in range(0, K // 2):
            ex = (i * i - 2 * i + 1) if not odd else (i * i - i + 1)
            if ex >= L:
                break
            s += sh(tr(x[2 * i + odd] * inv[2 * i + odd], L), ex, L)
        got = tr(s * et, L)
        want = sh(Nser(*ref[1]), ref[0] + 1, L)
        d = first_nz(tr(got - want, L))
        print("   %s: %s" % (lab, "holds to Q^%d" % (L - 2) if d is None or d >= L - 1 else "FAILS at Q^%d" % (d - 1)))
    print("   %s" % el())


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d}[sys.argv[1]]()
