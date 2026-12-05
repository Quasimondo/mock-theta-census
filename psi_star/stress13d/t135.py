"""Round 13d, block 1: Theorem 135 (v140), the terms T_l[s, kappa] of the rule R_{4,l}.

Own code. The rule terms are built from the definitions of v101 (1.1) at q = 1/Q
(e0 from the product over i <= 3 of q^{n_i^2+n_i}, the binomials at 1/Q, the factor
Q^{mc}), not from v140's rewritten form.

 a  the exponent identity, sympy, as a polynomial identity in seven variables
 b  rule terms against (-1)^s Q^F P/((Q)_kappa (Q)_s) exactly (Laurent polynomials),
    l = 1..4, s, kappa <= 16; vanishing for wrong parity / M < 0; controls
 c  the same in sympy with Q a symbol, an independent q-binomial, s, kappa <= 6
 d  full T (with denominators) at Q = 0.3, -0.6, 0.5i, 0.8 e(0.1), mpmath 40 digits
"""
import sys, time
import sympy as sp
import mpmath as mp
from lp import L, gb, poch, ONE, ZERO

CHI = {l: (int(l > 1), int(l > 2), int(l > 3)) for l in range(1, 5)}


def rule_terms(l, s, ka):
    """Return list of (exponent, [(n,k),(n,k)]) for the terms j=s, c-j=ka, without the
    common factor (-1)^s [c;s]/(Q)_c."""
    x1, x2, x3 = CHI[l]
    chi = x1 + x2 + x3
    c = s + ka
    out = []
    for m in range(0, c + 1):
        for n2 in range(0, m + 1):
            for n1 in range(0, n2 + 1):
                if 2 * (n1 + n2 + m) + chi != c:
                    continue
                c1 = 2 * n1 + x1
                c2 = c1 + 2 * n2 + x2
                cc = c2 + 2 * m + x3
                assert cc == c
                e0 = -(n1 * n1 + n1) - (n2 * n2 + n2) - (m * m + m) \
                     - (n2 - n1) * c1 - (m - n2) * c2 + m * cc
                ex = e0 + s * (s - 1) // 2 + (1 - m) * s
                out.append((ex, [(n2 - n1 + c1, n2 - n1), (m - n2 + c2, m - n2)]))
    return out


def formula_terms(l, s, ka, Fshift=0, swap=False):
    x1, x2, x3 = CHI[l]
    chi = x1 + x2 + x3
    if (s + ka - chi) % 2 or s + ka - chi < 0:
        return None
    M = (s + ka - chi) // 2
    F = M * M + M * (x1 + x2 + 2 * x3 - ka) + chi + x1 * x2 + x1 * x3 + x2 * x3 \
        - ka * chi + ka * (ka - 1) // 2 + Fshift
    out = []
    for n2 in range(0, M + 1):
        for n1 in range(0, n2 + 1):
            if n1 + 2 * n2 > M:
                continue
            if swap:
                H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 + (x1 + 2 * x2 - ka) * n1 + (2 * x1 + x2 - ka) * n2
            else:
                H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 + (2 * x1 + x2 - ka) * n1 + (x1 + 2 * x2 - ka) * n2
            out.append((F + H, [(n1 + n2 + x1, n2 - n1), (M + n1 + x1 + x2, M - n1 - 2 * n2)]))
    return out


def lsum(terms):
    r = ZERO
    for ex, bs in terms:
        t = ONE
        for n, k in bs:
            t = t * gb(n, k)
        r = r + t.shift(ex)
    return r


def block_a():
    print("== 13d.1a exponent identity (sympy) ==")
    a, b, M, ka, x1, x2, x3 = sp.symbols("a b M kappa chi1 chi2 chi3")
    chi = x1 + x2 + x3
    m = M - a - b
    s = 2 * M + chi - ka
    c1 = 2 * a + x1
    c2 = c1 + 2 * b + x2
    c = c2 + 2 * m + x3
    e0 = -(a ** 2 + a) - (b ** 2 + b) - (m ** 2 + m) - (b - a) * c1 - (m - b) * c2 + m * c
    lhs = e0 + s * (s - 1) / 2 + (1 - m) * s
    F = M ** 2 + M * (x1 + x2 + 2 * x3 - ka) + chi + x1 * x2 + x1 * x3 + x2 * x3 - ka * chi + ka * (ka - 1) / 2
    H = 2 * a ** 2 + 2 * a * b + 2 * b ** 2 + (2 * x1 + x2 - ka) * a + (x1 + 2 * x2 - ka) * b
    corr = sp.Rational(1, 2) * sum(x * (x - 1) for x in (x1, x2, x3))
    d = sp.expand(lhs - F - H - corr)
    print("  lhs - (F + H + 1/2 sum chi(chi-1)) expands to:", d)
    # check c = s + kappa
    print("  c - (s + kappa) =", sp.expand(c - s - ka))
    # control: without the correction term the difference is nonzero
    print("  control (drop correction):", sp.expand(lhs - F - H) != 0)
    # also: the binomial rewrites (symmetry) -- the arguments
    print("  binomial 1: (b-a+c1) - (a+b+chi1) =", sp.expand(b - a + c1 - (a + b + x1)),
          "; m-b+c2 - (M+a+chi1+chi2) =", sp.expand(m - b + c2 - (M + a + x1 + x2)),
          "; m-b - (M-a-2b) =", sp.expand(m - b - (M - a - 2 * b)))
    return d == 0


def block_b(N=16):
    print(f"== 13d.1b rule terms vs formula, exact, l=1..4, s,kappa<={N} ==")
    ok = True
    cnt = 0
    ctl = [0, 0]
    nonzero = 0
    for l in range(1, 5):
        for s in range(N + 1):
            for ka in range(N + 1):
                R = lsum(rule_terms(l, s, ka))
                ft = formula_terms(l, s, ka)
                if ft is None:
                    if not R.iszero():
                        ok = False
                        print("  nonzero for wrong parity", l, s, ka)
                    continue
                Fm = lsum(ft)
                if not (R == Fm):
                    ok = False
                    print("  MISMATCH", l, s, ka)
                cnt += 1
                if not R.iszero():
                    nonzero += 1
                    if not (lsum(formula_terms(l, s, ka, Fshift=1)) == R):
                        ctl[0] += 1
                    if not (lsum(formula_terms(l, s, ka, swap=True)) == R):
                        ctl[1] += 1
                # common factor [c;s](Q)_s(Q)_ka = (Q)_c
                c = s + ka
                if not (gb(c, s) * poch(s) * poch(ka) == poch(c)):
                    ok = False
    print(f"  {cnt} (l,s,kappa) with admissible parity, {nonzero} nonzero; all agree: {ok}")
    print(f"  controls: F+1 fails at {ctl[0]}/{nonzero}; chi1<->chi2 in H fails at {ctl[1]}/{nonzero}"
          " (it can only differ when chi1 != chi2, i.e. l = 2)")
    # examples
    for l in range(1, 5):
        print(f"  l={l}: T-numerator at (s,kappa)=(4,4+chi):", lsum(rule_terms(l, 4, 4 + sum(CHI[l]))))
    return ok


def block_c(N=6):
    print(f"== 13d.1c sympy, Q symbolic, own q-binomial, s,kappa<={N} ==")
    Q = sp.symbols("Q")

    def qp(n):
        return sp.prod([1 - Q ** j for j in range(1, n + 1)])

    def qb(n, k):
        if k < 0 or k > n or n < 0:
            return 0
        return sp.cancel(qp(n) / (qp(k) * qp(n - k)))

    ok = True
    cnt = 0
    for l in range(1, 5):
        for s in range(N + 1):
            for ka in range(N + 1):
                c = s + ka
                T = 0
                for ex, bs in rule_terms(l, s, ka):
                    T += Q ** ex * qb(*bs[0]) * qb(*bs[1])
                T = (-1) ** s * T * qb(c, s) / qp(c)
                ft = formula_terms(l, s, ka)
                if ft is None:
                    rhs = 0
                else:
                    Pm = 0
                    for ex, bs in ft:
                        Pm += Q ** ex * qb(*bs[0]) * qb(*bs[1])
                    rhs = (-1) ** s * Pm / (qp(ka) * qp(s))
                if sp.cancel(sp.together(T - rhs)) != 0:
                    ok = False
                    print("  MISMATCH", l, s, ka)
                cnt += 1
    print(f"  {cnt} cases, all identities of rational functions in Q: {ok}")
    return ok


def block_d(N=14):
    print(f"== 13d.1d full T at four values of Q, mpmath 40 digits, s,kappa<={N} ==")
    mp.mp.dps = 40
    vals = [mp.mpf("0.3"), mp.mpf("-0.6"), mp.mpc(0, 0.5), 0.8 * mp.exp(2j * mp.pi * 0.1)]

    def qp(x, n):
        r = mp.mpf(1)
        for j in range(1, n + 1):
            r *= 1 - x ** j
        return r

    def qb(x, n, k):
        if k < 0 or k > n or n < 0:
            return 0
        return qp(x, n) / (qp(x, k) * qp(x, n - k))

    ok = True
    for x in vals:
        worst = mp.mpf(0)
        for l in range(1, 5):
            for s in range(N + 1):
                for ka in range(N + 1):
                    c = s + ka
                    T = 0
                    for ex, bs in rule_terms(l, s, ka):
                        T += x ** ex * qb(x, *bs[0]) * qb(x, *bs[1])
                    T = (-1) ** s * T * qb(x, c, s) / qp(x, c)
                    ft = formula_terms(l, s, ka)
                    rhs = 0
                    if ft is not None:
                        for ex, bs in ft:
                            rhs += x ** ex * qb(x, *bs[0]) * qb(x, *bs[1])
                        rhs = (-1) ** s * rhs / (qp(x, ka) * qp(x, s))
                    sc = max(abs(T), abs(rhs), mp.mpf(1))
                    worst = max(worst, abs(T - rhs) / sc)
        print(f"  Q = {mp.nstr(x, 6)}: max relative difference {mp.nstr(worst, 3)}")
        ok &= worst < mp.mpf(10) ** -30
    return ok


if __name__ == "__main__":
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else "abcd"
    r = {}
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    if "c" in which: r["c"] = block_c()
    if "d" in which: r["d"] = block_d()
    print("13d.1 results:", r, f"({time.time() - t0:.1f}s)")
