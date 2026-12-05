"""Round 14c, block 1: Theorem 136 and Observation M28 (v141), k = 4.

Own code; reuses my round 13d modules (stress13d: lp.py, sums.py, t133.py seqs, t135.py rule terms).
 a  summability: for N = 50, 100, 200 the largest s whose rule terms T_l[s, kappa] (from the rule of v101,
    not from Theorem 135) contribute below Q^N, against the bound of Lemma P113 (a) and of Theorem 136 (a)
 b  the collapse: for every kappa, sum_s T_l[s, kappa] (rule) = h_kappa(l) (sixteen Lambda's, table of
    Theorem 136 (b)), as power series to Q^200 (to Q^120 for l = 4 to save time? no: all l to Q^200)
 c  Observation M28 (a) to Q^600 and (b) det = Q^{-1} to Q^300; control: N(1,2) -> N(1,4)
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
import flint
from lp import L, gb, poch, ONE, ZERO                       # noqa: E402
from sums import K, J, Ko                                    # noqa: E402
from t133 import seqs131, seqs132                            # noqa: E402
from t135 import rule_terms, lsum, CHI                       # noqa: E402

P = flint.fmpz_poly
T0 = time.time()


def trunc(x, N):
    """keep the terms Q^e with e < N."""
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
    # truncate inputs relative to the other's order first
    a2 = trunc(a, N - b.e)
    b2 = trunc(b, N - a.e)
    return trunc(a2 * b2, N)


_inv = {}


def invpoch(n, N):
    """1/(Q;Q)_n mod Q^N."""
    key = (n, N)
    if key in _inv:
        return _inv[key]
    if n == 0:
        r = ONE
    else:
        prev = invpoch(n - 1, N)
        geo = L(0, P([1 if k % n == 0 else 0 for k in range(N)]))
        r = mul(prev, geo, N)
    _inv[key] = r
    return r


def ordr(x):
    return x.e if not x.iszero() else 10 ** 9


# ------------------------------------------------------------------ coefficients
def coeff_tables(MAX):
    a, b, c, e, A, B, co, eo = (None,) * 8
    a, b, c, e = seqs131(MAX + 6)
    A, B, co, eo = seqs132(MAX + 6)
    q = L.mono(1)
    g = [(c[m] - c[m + 1]).shift(-m - 2) for m in range(MAX + 4)]
    h = [(e[m] - e[m + 1]).shift(-m - 2) for m in range(MAX + 4)]
    go = [ONE] + [(co[m - 1] - co[m]).shift(-m - 2) for m in range(1, MAX + 4)]
    ho = [ZERO] + [(eo[m - 1] - eo[m]).shift(-m - 2) for m in range(1, MAX + 4)]
    G = {}; H = {}; Go = {}; Ho = {}
    for n in range(-1, MAX + 1):
        G[n] = (g[n + 2] - g[n + 1]).shift(-n - 3) - a[n + 2].shift(-1)
        H[n] = (h[n + 2] - h[n + 1]).shift(-n - 3) - b[n + 2].shift(-1)
        Go[n] = (go[n + 2] - go[n + 1]).shift(-n - 2) - A[n + 1]
        Ho[n] = (ho[n + 2] - ho[n + 1]).shift(-n - 2) - B[n + 1]
    return dict(a=a, b=b, A=A, B=B, g=g, h=h, go=go, ho=ho, G=G, H=H, Go=Go, Ho=Ho)


def table_rows(l, T, MAX):
    """list of (parity, s, g, alpha, beta) of the table of Theorem 136 (b)."""
    rows = []
    for m in range(0, MAX + 1):
        if l == 1:
            rows.append((0, 2 * m, m * m, T["a"][m], T["b"][m]))
            rows.append((1, 2 * m + 1, m * m + m, T["A"][m], T["B"][m]))
        elif l == 2:
            rows.append((0, 2 * m + 1, m * m + m + 1, T["g"][m], T["h"][m]))
            rows.append((1, 2 * m, m * m, T["go"][m], T["ho"][m]))
    for n in range(-1, MAX + 1):
        if l == 3:
            rows.append((0, 2 * n + 2, n * n + 2 * n + 3, T["G"][n], T["H"][n]))
            if n >= 0:
                rows.append((1, 2 * n + 1, n * n + n + 1, T["Go"][n], T["Ho"][n]))
        elif l == 4:
            rows.append((0, 2 * n + 3, n * n + 4 * n + 6, T["G"][n], T["H"][n]))
            rows.append((1, 2 * n + 2, n * n + 3 * n + 3, T["Go"][n], T["Ho"][n]))
    return rows


def Lambdas(l, T, N, MAX):
    q1 = 1 + L.mono(1)
    Lm = [ZERO] * 4
    for par, s, gg, al, be in table_rows(l, T, MAX):
        if s < 0:
            continue
        sg = -1 if s % 2 else 1
        inv = invpoch(s, N)
        if par == 0:
            Lm[0] = Lm[0] + mul((al.shift(gg)) * sg, inv, N)
            Lm[1] = Lm[1] + mul((be.shift(gg)) * sg, inv, N)
        else:
            Lm[2] = Lm[2] + mul(((al + q1 * be).shift(gg)) * sg, inv, N)
            Lm[3] = Lm[3] + mul((be.shift(gg)) * sg, inv, N)
    return [trunc(x, N) for x in Lm]


def block_a():
    print("== 14c.1a summability: largest s with a rule term below Q^N ==")
    res = {}
    for l in range(1, 5):
        orders = {}
        for s in range(0, 40):
            mo = 10 ** 9
            for ka in range(0, 50):
                if (s + ka - sum(CHI[l])) % 2:
                    continue
                Nm = lsum(rule_terms(l, s, ka))
                if not Nm.iszero():
                    mo = min(mo, Nm.e)
            orders[s] = mo
        line = []
        for N in (50, 100, 200):
            smax = max([s for s, o in orders.items() if o < N] or [-1])
            bound = max(s for s in range(0, 200) if s * s / 4 - s - 5 < N)
            line.append(f"N={N}: s_max = {smax} (Lemma P113 (a) allows s <= {bound})")
        res[l] = orders
        print(f"  l={l}: min_kappa ord T_l[s,kappa],  {[orders[s] for s in range(0, 40, 4)]} (s = 0, 4, .., 36; kappa < 50)")
        print("        " + "; ".join(line))
    return True


def block_b(N=200):
    print(f"== 14c.1b the collapse, coefficient by coefficient in u_(-kappa), to Q^{N} ==")
    MAX = 40
    T = coeff_tables(MAX)
    imax = 30
    Kw = [trunc(K(i, 0).shift(i * i - i), N + 40) for i in range(imax + 1)]
    Jw = [trunc(J(i, 0).shift(i * i - i), N + 40) for i in range(imax + 1)]
    Uw = [trunc(Ko(i, 0).shift(i * i), N + 40) for i in range(imax + 1)]
    Vw = [trunc((Ko(i, 1) - (1 + L.mono(1)) * Ko(i, 0)).shift(i * i), N + 40) for i in range(imax + 1)]
    ok = True
    for l in range(1, 5):
        t1 = time.time()
        Lm = Lambdas(l, T, N + 10, MAX)
        chi = sum(CHI[l])
        bad = []
        nk = 0
        for ka in range(0, 2 * imax):
            i = ka // 2
            if i * i / 3 - i - 6 >= N:
                continue
            if ka % 2 == 0:
                hk = mul(Lm[0], Kw[i], N + 10) + mul(Lm[1], Jw[i], N + 10)
                hk = mul(hk, invpoch(2 * i, N + 10), N)
            else:
                hk = mul(Lm[2], Uw[i], N + 10) + mul(Lm[3], Vw[i], N + 10)
                hk = mul(hk, invpoch(2 * i + 1, N + 10), N)
            # rule side
            rs = ZERO
            for s in range(0, 60):
                if (s + ka - chi) % 2:
                    continue
                if s * s / 4 - s - 5 + i * i / 3 - i - 2 >= N:   # Lemma P113 (verified in block a)
                    continue
                Nm = lsum(rule_terms(l, s, ka))
                if Nm.iszero() or Nm.e >= N:
                    continue
                t = mul(mul(Nm, invpoch(s, N), N), invpoch(ka, N), N)
                rs = rs + (t if s % 2 == 0 else -t)
            rs = trunc(rs, N)
            nk += 1
            if not (rs == hk):
                bad.append(ka)
        ok &= not bad
        print(f"  l={l}: kappa = 0..{2 * imax - 1} ({nk} coefficient series): agree to Q^{N}: {not bad} {bad[:5]}  [{time.time() - t1:.0f}s]")
    return ok


def Nchar(rho, sig, N):
    """N(rho, sigma) of M(5,9) mod Q^N, as dict."""
    d = {}
    for n in range(-40, 41):
        for ex, sgn in ((n * (45 * n + 9 * rho - 5 * sig), 1), ((5 * n + rho) * (9 * n + sig), -1)):
            if 0 <= ex < N:
                d[ex] = d.get(ex, 0) + sgn
    return L(0, P([d.get(k, 0) for k in range(N)]))


SIGNS = {  # (eps, c) of the table of M28 (a); rho_j = 1, 3, 2, 4
    1: [(1, 0), (-1, 1), (-1, 0), (-1, 2)],
    2: [(-1, 1), (1, 0), (1, 0), (1, 0)],
    3: [(1, 3), (-1, 0), (-1, 1), (-1, -1)],
    4: [(-1, 6), (1, 1), (1, 3), (1, -1)],
}
RHO = [1, 3, 2, 4]


def block_c(N=1000, Nd=600):
    print(f"== 14c.1c Observation M28: (a) to Q^{N}, (b) det to Q^{Nd} ==")
    MAX = 70
    T = coeff_tables(MAX)
    qinf = poch(N + 2)
    qinf = trunc(qinf, N + 5)
    ok = True
    Lams = {}
    for l in range(1, 5):
        t1 = time.time()
        Lm = Lambdas(l, T, N + 5, MAX)
        Lams[l] = Lm
        res = []
        for jj in range(4):
            lhs = mul(qinf, Lm[jj], N)
            eps, c = SIGNS[l][jj]
            rhs = trunc(Nchar(RHO[jj], 2 * l, N + 5).shift(c) * eps, N)
            res.append(lhs == rhs)
        ok &= all(res)
        print(f"  l={l}: (Q)_inf Lambda_(l,j) = eps Q^c N(rho_j, 2l) to Q^{N}: {res}  [{time.time() - t1:.0f}s]")
    # control
    lhs = mul(qinf, Lams[1][0], N)
    ctl = not (lhs == trunc(Nchar(1, 4, N + 5), N))
    print("  control: Lambda_(1,1) against N(1,4) in place of N(1,2) fails:", ctl)
    # determinant of the 4x4 matrix to Q^Nd (Laplace expansion with truncated products)
    M = [[trunc(Lams[l][j], Nd + 10) for j in range(4)] for l in range(1, 5)]

    def det(Mx, n):
        if n == 1:
            return Mx[0][0]
        tot = ZERO
        for col in range(n):
            minor = [row[:col] + row[col + 1:] for row in Mx[1:]]
            term = mul(Mx[0][col], det(minor, n - 1), Nd + 10)
            tot = tot + (term if col % 2 == 0 else -term)
        return tot
    m1 = trunc(mul(M[0][0], M[1][1], 5) - mul(M[0][1], M[1][0], 5), 3)
    m2 = trunc(mul(M[0][2], M[1][3], 5) - mul(M[0][3], M[1][2], 5), 3)
    print(f"  Theorem 136 (d): Lambda11 Lambda22 - Lambda12 Lambda21 = {m1} + O(Q^3); Lambda13 Lambda24 - Lambda14 Lambda23 = {m2} + O(Q^3)")
    D = trunc(det(M, 4), Nd)
    okd = D == L.mono(-1)
    print(f"  det(Lambda) = Q^-1 to Q^{Nd}: {okd} (leading terms {trunc(D, 3)})")
    return ok and ctl and okd


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "abc"
    r = {}
    if "a" in which: r["a"] = block_a()
    if "c" in which: r["c"] = block_c()
    if "b" in which: r["b"] = block_b()
    print("14c.1 results:", r, f"({time.time() - T0:.0f}s)")
