"""Round 13d, block 6 (Priority 2, part): Lemma P107 (v132) and Theorem 128 (v133), k = 3.

Own code; exact in sympy, r a symbol, Q = r^2. s_m = (-1)^floor(m/2).
 a  Lemma P107: B_n(L gamma) = Q^n B_n(gamma) for a generic sequence gamma (symbols), n <= 8
 b  Theorem 128 directly: B_n(alpha) = (-r;Q)_n, n <= 15
 c  L alpha and L^2 alpha (by the definition of L) against the closed forms alpha', alpha'' of v132
 d  the six-term identity (E_n): (Q^n + Q^-n - r^-1) alpha_n = 2 alpha'_n - r^-1 alpha''_n, n <= 15
    (with alpha', alpha'' from L), and the Step 3 identity (2) for generic gamma, n <= 8;
    control: the identity with 2 alpha' replaced by alpha' fails
"""
import time
import sympy as sp

r = sp.symbols("r")
Q = r ** 2


def s(m):
    return (-1) ** (m // 2)


def qbin(n, k):
    if k < 0 or k > n:
        return sp.Integer(0)
    num = sp.prod([1 - Q ** (n - j) for j in range(k)])
    den = sp.prod([1 - Q ** (j + 1) for j in range(k)])
    return sp.cancel(num / den)


def B(n, g):
    return sp.expand(sum(g[j] * qbin(2 * n, n - j) for j in range(n + 1)))


def Lop(g, N):
    T = []
    acc = 0
    for k in range(N + 1):
        acc += Q ** (-k * k) * g[k]
        T.append(sp.expand(acc))
    out = [g[0]] + [sp.expand(Q ** (n * n + n) * T[n] - Q ** (n * n - n) * T[n - 1]) for n in range(1, N + 1)]
    return out


def alpha(N):
    return [sp.Integer(1)] + [s(n) * r ** (n * (3 * n - 1) // 2) - s(n - 1) * r ** (n * (3 * n + 1) // 2) for n in range(1, N + 1)]


def main(N=15, Ng=8):
    t0 = time.time()
    res = {}
    print("== 13d.6a Lemma P107, generic gamma ==")
    gs = sp.symbols(f"g0:{Ng + 1}")
    Lg = Lop(list(gs), Ng)
    res["a"] = all(sp.expand(B(n, Lg) - Q ** n * B(n, gs)) == 0 for n in range(Ng + 1))
    print(f"  B_n(L gamma) = Q^n B_n(gamma), n <= {Ng}:", res["a"])
    print("== 13d.6b Theorem 128 directly ==")
    al = alpha(N)
    res["b"] = all(sp.expand(B(n, al) - sp.prod([1 + r * Q ** j for j in range(n)])) == 0 for n in range(N + 1))
    print(f"  B_n(alpha) = (-r;Q)_n, n <= {N}:", res["b"])
    print("== 13d.6c L alpha, L^2 alpha against v132's closed forms ==")
    a1 = Lop(al, N)
    a2 = Lop(a1, N)
    ap = [sp.Integer(1)] + [s(n) * r ** (3 * n * (n + 1) // 2) - s(n - 1) * r ** (3 * n * (n - 1) // 2) for n in range(1, N + 1)]

    def u(m):  # u_{n-1} with m = n - 1 (formula of v133 Step 5), u_{-1} = -1
        n = m + 1
        if m == -1:
            return sp.Integer(-1)
        return s(n - 1) * (r ** ((3 * n * n + n) // 2) - r ** ((3 * n * n + 5 * n + 2) // 2)) - s(n) * r ** ((3 * n * n + 3 * n + 2) // 2)

    def u2(n):  # u_{n-2} as written in v133 Step 5 (n >= 2)
        return -s(n) * (r ** ((3 * n * n - 5 * n + 2) // 2) - r ** ((3 * n * n - n) // 2)) - s(n - 1) * r ** ((3 * n * n - 3 * n + 2) // 2)

    app = [sp.Integer(1)] + [sp.expand((u2(n) if n >= 2 else u(-1)) - u(n - 1)) for n in range(1, N + 1)]
    okc = all(sp.expand(a1[n] - ap[n]) == 0 for n in range(N + 1))
    okc2 = all(sp.expand(a2[n] - app[n]) == 0 for n in range(N + 1))
    # consistency of the two written forms of u: u_{n-2} at n equals u_{m} at m = n-2
    oku = all(sp.expand(u2(n) - u(n - 2)) == 0 for n in range(2, N + 1))
    res["c"] = okc and okc2 and oku
    print(f"  L alpha = alpha': {okc}; L^2 alpha = alpha'' (u-form of v133): {okc2}; the two u-formulas agree: {oku}")
    print("  alpha''_1..4 =", [sp.expand(a2[n]) for n in range(1, 5)])
    print("== 13d.6d the six-term identity (E_n) and identity (2) ==")
    okE = all(sp.expand((Q ** n + Q ** (-n) - 1 / r) * al[n] - (2 * a1[n] - a2[n] / r)) == 0 for n in range(N + 1))
    nterms = [len(sp.Add.make_args(sp.expand((Q ** n + Q ** (-n) - 1 / r) * al[n]))) for n in range(1, 8)]
    ctl = sum(1 for n in range(N + 1) if sp.expand((Q ** n + Q ** (-n) - 1 / r) * al[n] - (a1[n] - a2[n] / r)) != 0)
    ok2 = True
    for n in range(1, Ng + 1):
        lhs = sp.expand((1 - Q ** (2 * n - 1)) * (1 - Q ** (2 * n)) * sum(gs[j] * qbin(2 * n - 2, n - 1 - j) for j in range(n)))
        rhs = sp.expand(sum(gs[j] * (1 - Q ** (n - j)) * (1 - Q ** (n + j)) * qbin(2 * n, n - j) for j in range(n + 1)))
        ok2 &= sp.expand(lhs - rhs) == 0
    # (1) directly: (1 - rQ^{n-1})(1-Q^{2n}) B_n = (1-Q^{2n-1})(1-Q^{2n}) B_{n-1}
    ok1 = all(sp.expand((1 - r * Q ** (n - 1)) * (1 - Q ** (2 * n)) * B(n, al)
                        - (1 - Q ** (2 * n - 1)) * (1 - Q ** (2 * n)) * B(n - 1, al)) == 0 for n in range(1, N + 1))
    res["d"] = okE and ok2 and ok1 and ctl == N + 1
    print(f"  (E_n), n <= {N}: {okE}; number of monomials on the left, n = 1..7: {nterms}")
    print(f"  identity (2) for generic gamma, n <= {Ng}: {ok2}; relation (1) for alpha, n <= {N}: {ok1}; control fails at {ctl}/{N + 1}")
    print("13d.6 results:", res, f"({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
