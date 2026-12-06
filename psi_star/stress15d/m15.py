"""Round 15d, block 1: Observation M15 (v105) at higher order, and Theorem 113 / Corollary 9.

Own code.
 phi_alpha, psi_m: solved from their definitions in v105 §1 (the maps T_1, T_2 on the stated bases), sympy; checked
   against the first values printed in v105.
 The rule (v101 §1) for A_alpha (b = 1 type) and B_alpha (b = 0 type) with the extra factor of phi/psi: a monomial
   c q^b x^a gives the factor c Q^{-b} and shifts the lattice index: B: u_{j-c} -> u_{j-c-a};
   A: Q^{j-c-1} u_{j-c-1} -> Q^{j-c-a} u_{j-c-a} (a = 1 is F_3).
 The lattice values: 2u_0, 2u_1 from the double sums of Theorem 94 (b) (tested exactly in round 15a), the others by the
   recurrence u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2} (the equation of v86 at z = -Q^k), checked against the double sums.
 The negative cone sums: Q^{Q(a)} N_a^-(Q) with Lemma P79's weights (my round 14b lattice_np).
 a  M15: rule(A_alpha) = +N^- - sum_{i=1}^{d-1} Q^{i(d-i)}, rule(B_alpha) = -N^- + sum_{i=0}^{e} Q^{i(e-i)},
    beta = 2k - 2l + 1, d = (alpha - beta)/2, e = (beta - alpha)/2; k = 2, 3 to Q^NA, k = 4 to Q^NB;
    control: the component paired with the cone of the neighbouring beta
 b  Theorem 113 (i), (ii) and Corollary 9: A_alpha, B_alpha (from their definitions as q-series) against the Hecke
    double sums and against -+ N^+ -+ the Laurent polynomials, k = 2, 3, all alpha, to q^300
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
sys.path.insert(0, os.path.join(HERE, "..", "stress14b"))
import flint
import numpy as np
import sympy as sp
from lp import L, gb, poch, ONE, ZERO   # noqa: E402
from cor6 import lattice_np, H as Hn     # noqa: E402

P = flint.fmpz_poly
T0 = time.time()


def trunc(x, N):
    if x.iszero():
        return x
    e, c = x.coeffs()
    keep = N - e
    if keep <= 0:
        return ZERO
    return L(e, P(c[:keep]))


def mul(a, b, N):
    if a.iszero() or b.iszero():
        return ZERO
    return trunc(trunc(a, N - b.e) * trunc(b, N - a.e), N)


_inv = {}


def invpoch(n, N):
    key = (n, N)
    if key not in _inv:
        if n == 0:
            _inv[key] = ONE
        else:
            geo = L(0, P([1 if k % n == 0 else 0 for k in range(N)]))
            _inv[key] = mul(invpoch(n - 1, N), geo, N)
    return _inv[key]


# ---------------------------------------------------------------- phi, psi
qs, xs = sp.symbols("q x")


def qpoch_sym(a, n):
    return sp.prod([1 - a * qs ** i for i in range(n)])


def phi(alpha):
    if alpha == 1:
        return xs
    j = (alpha - 3) // 2
    cs = sp.symbols(f"c0:{j + 2}")
    # basis x, x^{-i}(x;q)_{i+1}, i <= j ; images x, x^{-i}(1-x)(x q^{-i};q)_{2i+1}
    dom = cs[0] * xs + sum(cs[i + 1] * xs ** (-i) * qpoch_sym(xs, i + 1) for i in range(j + 1))
    img = cs[0] * xs + sum(cs[i + 1] * xs ** (-i) * (1 - xs) * qpoch_sym(xs * qs ** (-i), 2 * i + 1) for i in range(j + 1))
    target = sp.expand(sp.cancel(xs ** (-j) * (1 + xs ** alpha) / (1 + xs)))
    eqs = sp.Poly(sp.expand((img - target) * xs ** (j + 2)), xs).coeffs()
    sol = sp.solve(eqs, cs, dict=True)[0]
    return sp.expand(dom.subs(sol))


def psi(m):
    cs = sp.symbols(f"d0:{m}")
    dom = sum(cs[i] * xs ** (-i) * qpoch_sym(qs * xs, i) for i in range(m))
    img = sum(cs[i] * xs ** (-i) * qpoch_sym(xs * qs ** (1 - i), 2 * i) for i in range(m))
    target = sp.expand(sp.cancel(xs ** (1 - m) * (1 - qs ** m * xs ** (2 * m)) / (1 - qs * xs ** 2)))
    eqs = sp.Poly(sp.expand((img - target) * xs ** (2 * m)), xs).coeffs()
    sol = sp.solve(eqs, cs, dict=True)[0]
    return sp.expand(dom.subs(sol))


def monomials(expr):
    """{(a, b): c} for c q^b x^a."""
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        c, rest = term.as_coeff_Mul()
        d = rest.as_powers_dict()
        a = int(d.get(xs, 0)); b = int(d.get(qs, 0))
        assert c == int(c)
        out[(a, b)] = out.get((a, b), 0) + int(c)
    return out


# ---------------------------------------------------------------- lattice values 2u_j
def two_u_double(K, N):
    """2u_K from Theorem 94 (b), as a series mod Q^N (integer coefficients)."""
    qi = trunc(poch(N + 2), N + 2)
    tot = ZERO
    if K >= 0:
        for a in range(1, N + 2):
            bmin = max(min(a, a + 1 - 2 * K), 1 - a)
            if K * (a - 1) + a * bmin > N + 2:
                break
            for b in range(bmin, N + 2):
                ex = K * (a - 1) + a * b
                if ex > N + 2:
                    break
                w = (1 if b >= a else 0) + (1 if b >= a + 1 - 2 * K else 0)
                if w:
                    tot = tot + invpoch(a + b - 1, N + 2).shift(ex) * w
        return mul(qi, tot, N)
    raise ValueError


def two_u_all(N, jmin, jmax):
    """2u_j for jmin <= j <= jmax, mod Q^N, by the recurrence from 2u_0, 2u_1 (computed to extra precision)."""
    extra = -jmin + 20
    P0 = N + extra
    u = {0: two_u_double(0, P0), 1: two_u_double(1, P0)}
    for k in range(2, jmax + 1):        # u_k = 1 - Q^{k-1}u_{k-1} + Q^{k-2}u_{k-2}  (times 2)
        u[k] = trunc(L.c(2) - u[k - 1].shift(k - 1) + u[k - 2].shift(k - 2), P0)
    prec = {0: P0, 1: P0}
    for j in range(-1, jmin - 1, -1):   # u_j = Q^{-j}(u_{j+2} - 1 + Q^{j+1} u_{j+1})
        v = u[j + 2] - L.c(2) + u[j + 1].shift(j + 1)
        u[j] = trunc(v.shift(-j), P0)
    return {j: trunc(x, N) for j, x in u.items()}


# ---------------------------------------------------------------- the rule with formal indices
def chis(k, l):
    return [1 if l > i else 0 for i in range(1, k)]


def rule_coeffs(k, l, bfam, N, emax):
    """dict (u-index offset t) -> Laurent coefficient sum: the rule of F_1 (bfam = 0) or F_3 (bfam = 1)
    as sum_t C_t * [Q^{?} u_{j-c-1}] ... returns list of (c, j, poly) with poly = Q^{...} binoms (-1)^j [c;j] (no 1/(Q)_c)."""
    chi = chis(k, l)
    out = []

    def rec(i, prev, ns):
        if i == k - 1:
            m = ns[-1]
            cs = []
            acc = 0
            for r in range(1, k):
                acc += 2 * ns[r - 1] + chi[r - 1]
                cs.append(acc - bfam * r)
            c = cs[-1]
            if any(ci < 0 for ci in cs):
                return
            e0 = -sum(n * n + (1 - bfam) * n for n in ns) - sum((ns[r] - ns[r - 1]) * cs[r - 1] for r in range(1, k - 1)) + m * c
            bin_ = ONE
            for r in range(1, k - 1):
                bin_ = bin_ * gb(ns[r] - ns[r - 1] + cs[r - 1], cs[r - 1])
            if bin_.iszero():
                return
            out.append((c, m, e0, bin_))
            return
        for v in range(prev, emax):
            if v * v > 3 * N + 50 and v > 3:
                break
            rec(i + 1, v, ns + [v])

    rec(0, 0, [])
    return out


def rule_series(k, l, fam, mono, two_u, N):
    """2 * rule(A_alpha) (fam = 'A') or 2 * rule(B_alpha) (fam = 'B'), mod Q^N."""
    bfam = 1 if fam == "A" else 0
    chains = rule_coeffs(k, l, bfam, N, 60)
    acc = {}   # (index, c) -> Laurent polynomial
    for c, m, e0, bin_ in chains:
        if bin_.e + e0 > N + 4 * c + 400:
            pass
        for j in range(0, c + 1):
            if bfam == 0:
                base = e0 + j * (j - 1) // 2 + (1 - m) * j
            else:
                base = e0 + j * (j - 1) // 2 + (1 - m) * j
            for (a, b), coef in mono.items():
                if bfam == 0:
                    idx = j - c - a; ex = base - b
                else:
                    idx = j - c - a; ex = base + (j - c - a) - b
                t = (bin_ * gb(c, j)).shift(ex) * coef
                if j % 2:
                    t = -t
                if bfam == 1:
                    t = -t
                acc[(idx, c)] = acc.get((idx, c), ZERO) + t
    tot = ZERO
    for (idx, c), poly in acc.items():
        if poly.iszero() or idx not in two_u:
            if not poly.iszero() and idx not in two_u:
                # contributions with u_idx of very negative index are O(Q^{|idx|}); require they are beyond N
                assert -idx + poly.e >= N, (idx, poly.e)
            continue
        uu = two_u[idx]
        if uu.iszero() or poly.e + uu.e >= N:
            continue
        tot = tot + mul(mul(trunc(poly, N - uu.e + 5), invpoch(c, N + 5), N + 5), uu, N)
    return trunc(tot, N)


def cone_minus(k, al, be, N):
    ex, co = lattice_np(k, al, be, N + 5, -1)
    d = {}
    for e, c in zip(ex, co):
        e = int(e)
        if e < N:
            d[e] = d.get(e, 0) + c
    lo = min(d) if d else 0
    # 2 * N^- as integer series
    return L(lo, P([int(round(2 * d.get(lo + i, 0))) for i in range(N - lo)])) if d else ZERO


def block_a(NA=300, NB=100, ks=(2, 3, 4)):
    print(f"== 15d.1a Observation M15: k = 2, 3 to Q^{NA}, k = 4 to Q^{NB} ==")
    t0 = time.time()
    phis = {al: monomials(phi(al)) for al in (1, 3, 5, 7, 9)}
    psis = {m: monomials(psi(m)) for m in range(1, 6)}
    chk = (sp.expand(phi(5) - (xs ** -1 + (1 - xs) / qs)) == 0, sp.expand(psi(2) - (1 + 1 / xs)) == 0,
           sp.expand(phi(7) - (xs ** -2 + (1 / qs + qs ** -2) / xs - 1 / qs - xs / qs ** 2)) == 0,
           sp.expand(psi(4) - (xs ** -3 + (1 + 1 / qs + qs ** -2) * xs ** -2 + qs ** -2 / xs - 1 / qs)) == 0)
    print(f"  phi_5, psi_2, phi_7, psi_4 equal the values printed in v105: {chk}  [{time.time() - t0:.0f}s]")
    ok = all(chk)
    total = 0; good = 0
    for k, N in [kn for kn in ((2, NA), (3, NA), (4, NB)) if kn[0] in ks]:
        p = 2 * k + 3
        two_u = two_u_all(N + 10, -(N + 10), 8)
        for l in range(1, k + 1):
            be = 2 * k - 2 * l + 1
            Nm = cone_minus(k, 0, 0, 2) if False else None
            for al in range(1, 2 * k + 2, 2):
                cm = cone_minus(k, al, be, N)
                for fam in ("A", "B"):
                    t1 = time.time()
                    if fam == "A":
                        mono = phis[al]
                        lhs = rule_series(k, l, "A", mono, two_u, N)
                        dd = (al - be) // 2
                        lp = ZERO
                        for i in range(1, dd):
                            lp = lp + L.mono(i * (dd - i))
                        rhs = trunc(cm - lp * 2, N)
                    else:
                        m_ = (p - al) // 2
                        mono = psis[m_]
                        lhs = rule_series(k, l, "B", mono, two_u, N)
                        ee = (be - al) // 2
                        lp = ZERO
                        for i in range(0, ee + 1):
                            lp = lp + L.mono(i * (ee - i))
                        rhs = trunc(-cm + lp * 2, N)
                    g = lhs == rhs
                    total += 1; good += g
                    if not g:
                        print(f"   FAIL k={k} l={l} alpha={al} {fam}")
                print(f"  k={k} l={l} alpha={al}: A and B checked  [{time.time() - T0:.0f}s]")
        # control: k = 2, l = 1, alpha = 3 with the cone of beta' = beta - 2
    k, l, al = 2, 1, 3
    be = 2 * k - 2 * l + 1
    two_u = two_u_all(110, -110, 8)
    lhs = rule_series(k, l, "B", psis[(7 - al) // 2], two_u, 100)
    ee = (be - al) // 2
    lp = ZERO
    for i in range(0, ee + 1):
        lp = lp + L.mono(i * (ee - i))
    ctl = lhs == trunc(-cone_minus(k, al, be - 2, 100) + lp * 2, 100)
    print(f"  {good}/{total} identities hold; control (cone of beta - 2) wrongly agrees: {ctl}")
    return ok and good == total and not ctl


def cone_plus(k, al, be, N):
    ex, co = lattice_np(k, al, be, N + 5, +1)
    d = {}
    for e, c in zip(ex, co):
        e = int(e)
        if e < N:
            d[e] = d.get(e, 0) + c
    lo = min(min(d), 0) if d else 0
    return L(lo, P([int(round(d.get(lo + i, 0))) for i in range(N - lo)])) if d else ZERO


def block_b(N=300):
    print(f"== 15d.1b Theorem 113 (i), (ii) and Corollary 9, k = 2, 3, all alpha, to q^{N} ==")
    phis = {al: monomials(phi(al)) for al in (1, 3, 5, 7)}
    psis = {m: monomials(psi(m)) for m in range(1, 5)}
    ok = True; cnt = 0
    for k in (2, 3):
        p, pp = 2 * k + 3, 2 * k + 1
        for l in range(1, k + 1):
            be = 2 * k - 2 * l + 1
            for al in range(1, 2 * k + 2, 2):
                # A_alpha from its definition
                A = ZERO
                n = 1
                while n * (n - 1) // 2 - 3 * n < N + 5:
                    base = (poch(n - 1) * Hn(k, l, 1, n)).shift(n * (n - 1) // 2)
                    for (a, b), c in phis[al].items():
                        t = base.shift(a * n + b) * c
                        A = A + (t if n % 2 == 0 else -t)
                    n += 1
                A = trunc(A, N)
                m_ = (p - al) // 2
                B = ZERO
                n = 0
                while n * (n + 1) // 2 - 4 * n < N + 5:
                    base = (poch(n) * Hn(k, l, 0, n)).shift(n * (n + 1) // 2)
                    for (a, b), c in psis[m_].items():
                        t = base.shift(a * n + b) * c
                        B = B + (t if n % 2 == 0 else -t)
                    n += 1
                B = trunc(B, N)
                # Hecke forms
                HA = ZERO
                for n in range(1, 60):
                    for nu in range(-n, n):
                        e1 = (p * n * n - al * n - pp * nu * nu - be * nu) // 2
                        sg = -1 if (n + nu) % 2 == 0 else 1
                        for ex in (e1, e1 + al * n):
                            if ex < N:
                                HA = HA + L.mono(ex) * sg
                HB = ZERO
                for n in range(0, 60):
                    for nu in range(-n, n + 1):
                        e1 = (p * n * n + al * n - pp * nu * nu - be * nu) // 2
                        sg = 1 if (n + nu) % 2 == 0 else -1
                        if e1 < N:
                            HB = HB + L.mono(e1) * sg
                        e2 = e1 + m_ * (2 * n + 1)
                        if e2 < N:
                            HB = HB - L.mono(e2) * sg
                cp = cone_plus(k, al, be, N)
                dd = (al - be) // 2; ee = (be - al) // 2
                lpA = ZERO
                for i in range(1, dd):
                    lpA = lpA + L.mono(-i * (dd - i))
                lpB = ZERO
                for i in range(0, ee + 1):
                    lpB = lpB + L.mono(-i * (ee - i))
                g1 = A == trunc(HA, N); g2 = B == trunc(HB, N)
                g3 = A == trunc(-cp - lpA, N); g4 = B == trunc(cp + lpB, N)
                cnt += 1
                ok &= g1 and g2 and g3 and g4
                print(f"  k={k} l={l} alpha={al}: Thm 113 (i) {g1}, (ii) {g2}; Cor 9 A {g3}, B {g4}")
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "a"
    r = {}
    if "a" in which:
        if len(sys.argv) > 4:
            r["a"] = block_a(int(sys.argv[2]), int(sys.argv[3]), tuple(int(c) for c in sys.argv[4]))
        elif len(sys.argv) > 3:
            r["a"] = block_a(int(sys.argv[2]), int(sys.argv[3]))
        else:
            r["a"] = block_a()
    if "b" in which:
        r["b"] = block_b()
    print("15d.1 results:", r, f"({time.time() - T0:.0f}s)")
