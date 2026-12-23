"""Independent check of addendum v271 (Claude Opus 5.5, 23 Dec 2026).

Own code from the definitions in docs/addendum-v271.md, v143 section 0 and the
papers as quoted there; nothing is imported from check_v271.py.
Laurent polynomials in Q are dicts {exponent: integer coefficient}.

Checks:
 1. Lemma P366 in the strong form (1.3): H_n(k, l; b; 1/Q) equals
    Q^{(k-1)bn-(k-1)n(n+1)} times a DIRECT count of the Gordon-type partitions
    G_{k-1,l,k;2n-b+1} (not the fermionic sum W5).
 2. Lemma P367: the terms of W5 with N_1+...+N_K = P against the direct count
    of those partitions with exactly P parts.
 3. Corollary 138: (Q)_c g_n(P) from the direct count against the bilinear
    form in X_s(l, rho), X~_kappa(1, rho) (bosonic formula of v143).
 4. The 'equivalently' of Corollary 138 and the cut-off argument of its proof:
    for each c (also c up to cmax + 3, where both sides must vanish), (Q)_c times the terms of H_n(k,l;0;1/Q) with c_{k-1} = c equals
    sum_s [c;s] (-1)^s(Q)_s(Q)_kappa T_l[s,kappa] Q^{-kappa n} with T_l summed
    over ALL tuples of v143 (also those with n_{k-1} > n).
 5. Lemma P368: (-1)^s(Q)_s(Q)_kappa T_l[s,kappa] against Q^{s(s+1)/2-(c-l+1)/2}
    times the summands of Berkovich-Paule's F_{nu,k-l}(c, kappa; 1/Q) with
    n_nu >= 0 and m_nu = 0, from their (3.6) and (3.14) as quoted.
 6. (4.6) of Berkovich-Paule II as quoted, against a direct count of paths.
 7. Corollary 138 with rho = kappa (wrong parity): must fail.
 8. Section 3c, Observation M112 (a), (b): summands of F~_{s,b}(L) (Berkovich-Paule
    (3.3)-(3.7) as quoted, n_nu >= -1) by m_nu (and N_1) against Bressoud's paths
    counted by horizontal steps (and peaks), enumerated directly.
 9. Section 3c, Observation M113 (a), (b): paths in a strip (no horizontal steps)
    against X_L(a+1, h+1) at 1/Q, and the numerator of T_l[s, kappa] against the
    cut formula; plus the cut identity D_{-M,L-M} = sum_h D_{0,M}(h,a;1/q) D_{0,L-M}(h,b;q)
    with the left side counted directly (weights of peaks at negative x).
"""
from itertools import product
from functools import lru_cache
import sys

def add(a, b, s=1):
    r = dict(a)
    for e, c in b.items():
        r[e] = r.get(e, 0) + s * c
        if r[e] == 0:
            del r[e]
    return r

def mul(a, b):
    r = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
    return {e: c for e, c in r.items() if c}

def shift(a, k):
    return {e + k: c for e, c in a.items()}

def inv(a):  # Q -> 1/Q
    return {-e: c for e, c in a.items()}

ONE = {0: 1}

@lru_cache(None)
def gb(A, B):
    """Gaussian binomial [A; B] in Q, 0 unless 0 <= B <= A."""
    if B < 0 or A < 0 or B > A:
        return ()
    if B == 0 or B == A:
        return ((0, 1),)
    # [A;B] = [A-1;B-1] + Q^B [A-1;B]
    r = add(dict(gb(A - 1, B - 1)), shift(dict(gb(A - 1, B)), B))
    return tuple(sorted(r.items()))

def G(A, B):
    return dict(gb(A, B))

def poch(n):  # (Q)_n
    r = ONE
    for i in range(1, n + 1):
        r = mul(r, {0: 1, i: -1})
    return r

# ---------- H_n of Bringmann-Lovejoy-Rolen, at 1/Q ----------
def H_terms(k, l, b, n):
    """yield (tuple n_1..n_{k-1}, c_{k-1}, term at 1/Q)"""
    chi = lambda t: 1 if l > t else 0
    for tup in product(range(n + 1), repeat=k - 1):
        if any(tup[i] > tup[i + 1] for i in range(k - 2)):
            continue
        ns = list(tup) + [n]
        term = ONE
        cs = []
        for i in range(1, k):
            ni = ns[i - 1]
            ci = sum(2 * ns[r - 1] + chi(r) for r in range(1, i + 1)) - b * i
            cs.append(ci)
            d = ns[i] - ni
            g = G(d + ci, d) if ci >= 0 or d == 0 and ci >= 0 else {}
            if ci < 0:
                g = {}
            term = mul(term, shift(g, ni * ni + (1 - b) * ni))
            if not term:
                break
        if term:
            yield tup, cs[-1], inv(term)

def H(k, l, b, n):
    r = {}
    for _, _, t in H_terms(k, l, b, n):
        r = add(r, t)
    return r

# ---------- direct count of Warnaar's partitions ----------
def direct(K, i, ip, L):
    """{P: generating function by size} for partitions sum_{j=1}^{L-1} j f_j,
    f_1 <= i-1, f_{L-1} <= ip-1, f_j+f_{j+1} <= K."""
    if L == 1:
        return {0: ONE}
    out = {}
    m = L - 1
    def rec(j, prev, size, parts):
        if j > m:
            out.setdefault(parts, {})
            out[parts][size] = out[parts].get(size, 0) + 1
            return
        hi = K - prev
        if j == 1:
            hi = min(hi, i - 1)
        if j == m:
            hi = min(hi, ip - 1)
        for f in range(hi + 1):
            rec(j + 1, f, size + j * f, parts + f)
    rec(1, 0, 0, 0)
    return out

def total(d):
    r = {}
    for v in d.values():
        r = add(r, v)
    return r

# ---------- Warnaar (W5) ----------
def W5_terms(K, i, ip, L):
    """yield (P = N_1+..+N_K, term) ; nu_j ranges bounded since m_j >= 0 needed"""
    bound = K * L + 2
    def rec(j, nus):
        if j > K:
            Ns = [sum(nus[t:]) for t in range(K)]
            term = ONE
            for jj in range(1, K + 1):
                mj = jj * (L - 2) + min(jj, i - 1) + min(jj, ip - 1) - 2 * sum(Ns[:jj])
                if mj < 0:
                    return
                term = mul(term, G(nus[jj - 1] + mj, nus[jj - 1]))
            e = sum(N * N for N in Ns) + sum(Ns[i - 1:])
            yield sum(Ns), shift(term, e)
            return
        for v in range(bound):
            yield from rec(j + 1, nus + [v])
    yield from rec(1, [])

# ---------- finitized characters of M(k, k+1), v143 ----------
def X(k, L, r, s):
    if (L - r + s) % 2:
        return {}
    res = {}
    for j in range(-L - 3, L + 4):
        a = (L - r + s) // 2 - (k + 1) * j
        res = add(res, shift(G(L, a), j * (k * (k + 1) * j + (k + 1) * r - k * s)))
        a2 = (L - r - s) // 2 - (k + 1) * j
        if (L - r - s) % 2 == 0:
            res = add(res, shift(G(L, a2), (k * j + r) * ((k + 1) * j + s)), -1)
    return res

def bilinear(k, l, s, kap):
    """sum_rho Q^{E1} X_s(l,rho) X~_kap(1,rho), rho = kap+1 mod 2; returns dict
    (exponents of E1 may be quarter-integers: use 4*E1 tracking)."""
    res = {}
    for rho in range(1, k + 1):
        if (rho - kap - 1) % 2:
            continue
        E4 = s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)
        if E4 % 4:
            t = mul(X(k, s, l, rho), inv(X(k, kap, 1, rho)))
            if t:
                raise ValueError("non-integral E1 with non-zero term")
            continue
        res = add(res, shift(mul(X(k, s, l, rho), inv(X(k, kap, 1, rho))), E4 // 4))
    return res

def bilinear_wrong(k, l, s, kap, par):
    res = {}
    for rho in range(1, k + 1):
        if (rho - kap - par) % 2:
            continue
        E4 = s * s + kap * kap - 2 * kap + (l - 1) * (l + 3 - 2 * rho)
        t = mul(X(k, s, l, rho), inv(X(k, kap, 1, rho)))
        if t and E4 % 4 == 0:
            res = add(res, shift(t, E4 // 4))
        elif t:
            return None
    return res

# ---------- T_l[s, kappa] of v143 (times (-1)^s (Q)_s (Q)_kappa) ----------
def Tnum(k, l, s, kap):
    chi = lambda t: 1 if l > t else 0
    c = s + kap
    res = {}
    # n_{k-1} = m with c_{k-1} = c: 2*sum n + sum chi = c bounds every n_i <= c/2
    for tup in product(range(c // 2 + 1), repeat=k - 1):
        if any(tup[i] > tup[i + 1] for i in range(k - 2)):
            continue
        cs = [sum(2 * tup[r] + chi(r + 1) for r in range(i + 1)) for i in range(k - 1)]
        if cs[-1] != c:
            continue
        m = tup[-1]
        e0 = -sum(x * x + x for x in tup) - sum((tup[i + 1] - tup[i]) * cs[i] for i in range(k - 2)) + m * c
        term = ONE
        for i in range(k - 2):
            term = mul(term, G(tup[i + 1] - tup[i] + cs[i], cs[i]))
        res = add(res, shift(term, e0 + s * (s - 1) // 2 + (1 - m) * s))
    return res

# ---------- Berkovich-Paule I, (3.6) and (3.14) ----------
def BP_F_mnu0(nu, s_, b_, L, M):
    """summands of F_{s,b}(L, M; q) with n_nu >= 0 and m_nu = 0, at q = 1/Q"""
    res = {}
    for ns in product(range(L + 2), repeat=nu):
        Ns = [sum(ns[t:]) for t in range(nu)]
        ms = []
        for i in range(1, nu + 1):
            ms.append(L - 2 * sum(Ns[:i]) - (i - s_ if i > s_ else 0) - (i - b_ if i > b_ else 0))
        if ms[-1] != 0 or min(ms) < 0:
            continue
        term = ONE
        for i in range(nu):
            term = mul(term, G(ns[i] + ms[i], ns[i]))
        e = sum(N * N for N in Ns) + sum(Ns[s_:]) - M * Ns[0]
        res = add(res, inv(shift(term, e)))
    return res

# ---------- Berkovich-Paule II, (4.6) ----------
def paths(nu, M, L, s0, bL):
    """generating function of paths f_M = s0, ..., f_L = bL, f >= 0,
    f_j + f_{j+1} <= nu, weight sum_{M<j<L} j f_j"""
    if L == M:
        return ONE if s0 == bL else {}
    res = {}
    def rec(j, prev, w):
        nonlocal res
        if j == L:
            if prev + bL <= nu:
                res[w] = res.get(w, 0) + 1
            return
        for f in range(nu - prev + 1):
            rec(j + 1, f, w + j * f)
    if s0 > nu or bL > nu:
        return {}
    if L == M + 1:
        return ONE if s0 + bL <= nu else {}
    rec(M + 1, s0, 0)
    return {e: c for e, c in res.items() if c}

def BP2_lhs(nu, L, M, s_, b_):
    a = lambda i, x: max(0, i - x)
    res = {}
    for ns in product(range(nu * L + 2), repeat=nu):
        Ns = [sum(ns[t:]) for t in range(nu)]
        term = ONE
        ok = True
        for i in range(1, nu + 1):
            mi = i * L - 2 * sum(Ns[:i]) - a(i, s_) - a(i, b_)
            if mi < 0:
                ok = False
                break
            term = mul(term, G(ns[i - 1] + mi, ns[i - 1]))
        if not ok:
            continue
        e = sum(N * N for N in Ns) + sum(Ns[s_:]) - M * sum(Ns)
        res = add(res, shift(term, e))
    return res

# ---------- Bressoud's paths ----------
def bressoud(nu, x0, a, L, b, horiz=True):
    """{(h, peaks): {weight: count}} for paths from (x0, a) to (L, b): steps NE, SE (from
    height > 0), horizontal (only on the axis); peaks (NE then SE) at height <= nu, weight =
    sum of the x of the peaks. Heights above nu are impossible without a peak above nu."""
    out = {}
    def rec(x, y, last, h, pk, w):
        if x == L:
            if y == b:
                key = (h, pk)
                out.setdefault(key, {})
                out[key][w] = out[key].get(w, 0) + 1
            return
        if y + 1 <= nu:
            rec(x + 1, y + 1, 'U', h, pk, w)
        if y > 0:
            if last == 'U':
                rec(x + 1, y - 1, 'D', h, pk + 1, w + x)
            else:
                rec(x + 1, y - 1, 'D', h, pk, w)
        if y == 0 and horiz:
            rec(x + 1, 0, 'H', h + 1, pk, w)
    rec(x0, a, None, 0, 0, 0)
    return out

def BP_Ftilde_by(nu, s_, b_, L):
    """summands of F~_{s,b}(L; q) grouped by (m_nu, N_1); n_nu >= -1"""
    out = {}
    for ns in product(range(-1, L + 2), repeat=nu):
        if any(x < 0 for x in ns[:-1]):
            continue
        Ns = [sum(ns[t:]) for t in range(nu)]
        ms = [L - 2 * sum(Ns[:i]) - (i - s_ if i > s_ else 0) - (i - b_ if i > b_ else 0)
              for i in range(1, nu + 1)]
        term = ONE
        for i in range(nu):
            n, m = ns[i], ms[i]
            if m < 0:
                term = {}
                break
            if n == -1:
                g = ONE if m == 0 else {}
            else:
                g = G(n + m, n)
            term = mul(term, g)
        if not term:
            continue
        e = sum(N * N for N in Ns) + sum(Ns[s_:])
        key = (ms[-1], Ns[0])
        out[key] = add(out.get(key, {}), shift(term, e))
    return {k: v for k, v in out.items() if v}

def D(nu, x0, a, L, b):
    r = bressoud(nu, x0, a, L, b, horiz=False)
    return r.get_total if False else total({k: v for k, v in r.items()})

def main():
    fails = 0
    def report(name, n, bad):
        nonlocal fails
        fails += bad
        print(f"{name}: {n} cases, {bad} failures")

    # 1
    n_cases = bad = 0
    for k in (2, 3, 4):
        for l in range(1, k + 1):
            for b in (0, 1):
                for n in range(0, 4):
                    L = 2 * n - b + 1
                    if L < 1 or (k == 4 and n > 2 and b == 0):
                        continue
                    lhs = H(k, l, b, n)
                    rhs = shift(total(direct(k - 1, l, k, L)), (k - 1) * b * n - (k - 1) * n * (n + 1))
                    n_cases += 1
                    bad += lhs != rhs
    report("1 Lemma P366 / (1.3) against a direct count", n_cases, bad)

    # 2
    n_cases = bad = 0
    for K in (1, 2, 3):
        for i in range(1, K + 2):
            for ip in range(1, K + 2):
                for L in range(2, 8):
                    if K == 3 and L > 6:
                        continue
                    d = direct(K, i, ip, L)
                    w = {}
                    for P, t in W5_terms(K, i, ip, L):
                        w[P] = add(w.get(P, {}), t)
                    w = {P: v for P, v in w.items() if v}
                    n_cases += 1
                    bad += w != d
    report("2 Lemma P367 (W5 graded by N_1+...+N_K vs parts)", n_cases, bad)

    # 3, 7
    n_cases = bad = nz = 0
    ctrl_cases = ctrl_fail = 0
    for k in (2, 3, 4, 5):
        for l in range(1, k + 1):
            for n in range(0, 4 if k <= 3 else 3):
                d = direct(k - 1, l, k, 2 * n + 1)
                for P in range(0, (k - 1) * n + l + 1):
                    c = 2 * (k - 1) * n + l - 1 - 2 * P
                    g = d.get(P, {})
                    if c < 0:
                        n_cases += 1
                        bad += bool(g)
                        continue
                    lhs = mul(poch(c), g)
                    rhs = {}
                    wr = {}
                    for s in range(c + 1):
                        kap = c - s
                        t = shift(mul(G(c, s), bilinear(k, l, s, kap)), -kap * n)
                        rhs = add(rhs, t if s % 2 == 0 else {e: -v for e, v in t.items()})
                        bw = bilinear_wrong(k, l, s, kap, 0)
                        if bw is not None:
                            tw = shift(mul(G(c, s), bw), -kap * n)
                            wr = add(wr, tw if s % 2 == 0 else {e: -v for e, v in tw.items()})
                    rhs = shift(rhs, (k - 1) * n * (n + 1))
                    wr = shift(wr, (k - 1) * n * (n + 1))
                    n_cases += 1
                    nz += bool(lhs)
                    bad += lhs != rhs
                    if lhs:
                        ctrl_cases += 1
                        ctrl_fail += (wr != lhs)
    report(f"3 Corollary 138 (k = 2..5; {nz} non-zero)", n_cases, bad)
    print(f"7 control, rho = kappa mod 2: {ctrl_cases} non-zero cases, identity fails in {ctrl_fail}")
    if ctrl_fail == 0:
        fails += 1

    # 4
    n_cases = bad = 0
    for k in (2, 3, 4):
        for l in range(1, k + 1):
            for n in range(0, 4 if k < 4 else 3):
                byc = {}
                for tup, c, t in H_terms(k, l, 0, n):
                    byc[c] = add(byc.get(c, {}), t)
                cmax = 2 * (k - 1) * n + l - 1
                for c in range(0, cmax + 4):  # c > cmax: the right side must vanish
                    lhs = mul(poch(c), byc.get(c, {}))
                    rhs = {}
                    for s in range(c + 1):
                        t = shift(mul(G(c, s), Tnum(k, l, s, c - s)), -(c - s) * n)
                        rhs = add(rhs, t if s % 2 == 0 else {e: -v for e, v in t.items()})
                    n_cases += 1
                    bad += lhs != rhs
                # and no tuple of H_n has c_{k-1} > cmax
                bad += any(c > cmax for c in byc)
    report("4 terms of H_n with c_{k-1} = c vs T_l over all tuples (cut-off)", n_cases, bad)

    # 5
    n_cases = bad = nz = 0
    for k in (2, 3, 4):
        nu = k - 1
        for l in range(1, k + 1):
            for s in range(0, 6 if k < 4 else 5):
                for kap in range(0, 6 if k < 4 else 5):
                    c = s + kap
                    lhs = Tnum(k, l, s, kap)  # already (-1)^s (Q)_s (Q)_kappa T_l[s, kappa]
                    if (c - l + 1) % 2:
                        n_cases += 1
                        bad += bool(lhs)
                        continue
                    rhs = shift(BP_F_mnu0(nu, nu, k - l, c, kap), s * (s + 1) // 2 - (c - l + 1) // 2)
                    n_cases += 1
                    nz += bool(lhs)
                    bad += lhs != rhs
    report(f"5 Lemma P368 ({nz} non-zero)", n_cases, bad)

    # 6
    n_cases = bad = 0
    for nu in (1, 2, 3):
        for L in range(2, 7 if nu < 3 else 6):
            for M in range(0, L + 1):
                for s_ in range(0, nu + 1):
                    for b_ in range(0, nu + 1):
                        lhs = BP2_lhs(nu, L, M, s_, b_)
                        rhs = {}
                        for sp in range(nu + 1):
                            rhs = add(rhs, mul(inv(paths(nu, 0, M, sp, nu - s_)), paths(nu, 0, L - M, sp, nu - b_)))
                        n_cases += 1
                        bad += lhs != rhs
    report("6 (4.6) of Berkovich-Paule II as quoted, paths counted", n_cases, bad)

    # 8
    na = nb = bada = badb = 0
    for nu in (1, 2, 3):
        for s_ in range(nu + 1):
            for b_ in range(nu + 1):
                for L in range(0, 8 if nu < 3 else 7):
                    F = BP_Ftilde_by(nu, s_, b_, L)
                    P = bressoud(nu, 0, nu - s_, L, nu - b_)
                    byh_F, byh_P = {}, {}
                    for (h, t1), v in F.items():
                        byh_F[h] = add(byh_F.get(h, {}), v)
                    for (h, pk), v in P.items():
                        byh_P[h] = add(byh_P.get(h, {}), v)
                    byh_F = {h: v for h, v in byh_F.items() if v}
                    byh_P = {h: v for h, v in byh_P.items() if v}
                    na += 1
                    bada += byh_F != byh_P
                    if s_ == nu or b_ == nu:
                        nb += 1
                        PP = {k: v for k, v in P.items() if v}
                        badb += F != PP
    report("8 Observation M112 (a), by horizontal steps", na, bada)
    report("8 Observation M112 (b), by horizontal steps and peaks, one end on the axis", nb, badb)

    # 9
    n1 = b1 = 0
    for k in (2, 3, 4):
        nu = k - 1
        for L in range(0, 8):
            for h in range(nu + 1):
                for a in range(nu + 1):
                    lhs = inv(D(nu, 0, h, L, a))
                    if (L - a + h) % 2:
                        n1 += 1
                        b1 += bool(lhs)
                        continue
                    e4 = -(L * L - (a - h) ** 2)
                    rhs = shift(X(k, L, a + 1, h + 1), e4 // 4) if e4 % 4 == 0 else ({} if not X(k, L, a + 1, h + 1) else None)
                    n1 += 1
                    b1 += lhs != rhs
    report("9 Observation M113 (a), strip paths vs X at 1/Q", n1, b1)
    n2 = b2 = 0
    for k in (2, 3, 4):
        nu = k - 1
        for l in range(1, k + 1):
            for s in range(0, 7 if k < 4 else 5):
                for kap in range(0, 7 if k < 4 else 5):
                    c = s + kap
                    lhs = Tnum(k, l, s, kap)
                    if (c - l + 1) % 2:
                        n2 += 1
                        b2 += bool(lhs)
                        continue
                    rhs = {}
                    for h in range(nu + 1):
                        rhs = add(rhs, mul(D(nu, 0, h, kap, 0), inv(D(nu, 0, h, s, l - 1))))
                    rhs = shift(rhs, s * (s + 1) // 2 - (c - l + 1) // 2)
                    n2 += 1
                    b2 += lhs != rhs
    report("9 Observation M113 (b), the cut formula for T_l", n2, b2)
    n3 = b3 = 0
    for nu in (1, 2, 3):
        for L in range(0, 7):
            for M in range(0, L + 1):
                for a in range(nu + 1):
                    for b_ in range(nu + 1):
                        lhs = D(nu, -M, a, L - M, b_)
                        rhs = {}
                        for h in range(nu + 1):
                            rhs = add(rhs, mul(inv(D(nu, 0, h, M, a)), D(nu, 0, h, L - M, b_)))
                        n3 += 1
                        b3 += lhs != rhs
    report("9 the cut identity of section 3c (left side counted at x from -M)", n3, b3)

    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    return fails

if __name__ == "__main__":
    sys.exit(main())
