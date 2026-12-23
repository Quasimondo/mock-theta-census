"""Checks for Section 4 of the paper and, numerically, for Theorem 2.6 (the rule gives the negative cone sums).

1. The lattice values: u_0, u_{-1} from (2.5), all u_j from (2.6); u_j in (1/2)Z[[Q]], ord u_{-kappa} >= kappa;
   Theorem 2.2, first part: N^-_{(3,1)} = -u_0, N^-_{(1,1)} = -u_{-1}/Q.
2. Lemma 4.2: the term of B_alpha and of A_alpha at q = 1/Q is Q^{-n(n+1)}(Q)_n R(Q^n), resp. Q^{-n^2}(Q)_{n-1} R(Q^n),
   with the Laurent polynomials R of (4.2), (4.3), summed over the tuples; exact, for small n.
3. Lemma 4.3: the exponent identity (4.5) for the tuples.
4. Theorem 2.6 from Definition 2.3, to order Q^M: rule(B_alpha) and rule(A_alpha) against the cone sums.
Series in Q are lists of integers (twice the series where halves occur). Usage: python3 verify_rule.py [kmax] [M]
"""
import sys, itertools
from functools import lru_cache
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
M = int(sys.argv[2]) if len(sys.argv) > 2 else 24
SL = 36                      # slack for negative powers of Q in intermediate factors
T = M + SL

# ---- truncated power series (lists of length T + 1) ----------------------------------------------
def smul(a, b):
    c = [0] * (T + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, T + 1 - i):
                y = b[j]
                if y: c[i + j] += x * y
    return c
def sinv(a):
    r = [0] * (T + 1); r[0] = 1
    for n in range(1, T + 1):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, n + 1) if a[k])
    return r
SONE = [1] + [0] * T
@lru_cache(None)
def spoch(n):
    r = SONE[:]
    for i in range(1, min(n, T) + 1):
        f = SONE[:]; f[i] = -1; r = smul(r, f)
    return tuple(r)
@lru_cache(None)
def sipoch(n): return tuple(sinv(list(spoch(n))))
@lru_cache(None)
def sqbin(A, B):
    if B < 0 or B > A: return tuple([0] * (T + 1))
    return tuple(smul(smul(list(spoch(A)), list(sipoch(B))), list(sipoch(A - B))))
def sshift(a, d):
    c = [0] * (T + 1)
    for i, x in enumerate(a):
        if x and 0 <= i + d <= T: c[i + d] = x
        elif x and i + d < 0: raise ValueError("negative exponent lost")
    return c
def sadd(a, b, s=1): return [x + s * y for x, y in zip(a, b)]

# ---- 1. lattice values ---------------------------------------------------------------------------
def lattice(J):
    """dict j -> list for 2 u_j, -J <= j <= 6"""
    u0 = [0] * (T + 1); um1 = [0] * (T + 1)
    for i in range(0, T + 1):
        for j in range(0, T + 1 - i):
            n = i + j
            t = smul(list(sqbin(n, i)), list(spoch(n)))             # (Q)_n^2/((Q)_i (Q)_j)
            if n + 1 <= T: u0 = sadd(u0, sshift_safe(t, n + 1))
            if n >= 1:
                t2 = smul(list(sqbin(n, i)), list(spoch(n - 1)))    # (Q)_{n-1}(Q)_n/((Q)_i (Q)_j)
                um1 = sadd(um1, sshift_safe(t2, n))
    # 2 u_0 = sum ... ;  2 u_{-1} = -Q (1 - sum ...)
    U = {0: u0}
    w = sadd(SONE, um1, -1)
    U[-1] = [0] + [-x for x in w[:T]]
    two = [2] + [0] * T
    for kap in range(2, J + 1):      # u_{-kap} = Q^kap (u_{2-kap} - 1) + Q u_{1-kap}
        a = sadd(U[2 - kap], two, -1)
        U[-kap] = sadd(sshift_safe(a, kap), sshift_safe(U[1 - kap], 1))
    # upwards: u_1 = 1 - u_0 + u_{-1}/Q ; u_j = 1 - Q^{j-1} u_{j-1} + Q^{j-2} u_{j-2}
    U[1] = sadd(sadd(two, U[0], -1), U[-1][1:] + [0])
    for j in range(2, 7):
        U[j] = sadd(sadd(two, sshift_safe(U[j - 1], j - 1), -1), sshift_safe(U[j - 2], j - 2))
    return U
def sshift_safe(a, d):
    c = [0] * (T + 1)
    for i, x in enumerate(a):
        if x and 0 <= i + d <= T: c[i + d] = x
    return c

def coneminus2(k, l, alpha, second=False):
    """2 N^-_{(alpha,beta)}(Q) as a list up to Q^T (first family: p = 2k+3, p' = 2k+1)"""
    p, pp, be = 2 * k + 3, 2 * k + 1, 2 * k - 2 * l + 1
    c = [0] * (T + 1); R = 3 * int(T ** 0.5) + 12
    for n in range(-R, R + 1):
        for nu in range(-R, R + 1):
            X, Y = 2 * p * n + alpha, 2 * pp * nu + be
            if abs(X) <= abs(Y):
                e = (pp * nu * nu + be * nu - p * n * n - alpha * n) // 2
                if 0 <= e <= T: c[e] += (1 if abs(X) == abs(Y) else 2) * (-1) ** ((n + nu) % 2)
    return c

fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + ")")
    if not ok: fails += 1

J = 2 * (KMAX - 1) * 14 + 40
U = lattice(J)
ok = all(min([i for i, x in enumerate(U[-kap]) if x] + [T + 1]) >= min(kap, T + 1) for kap in range(0, J + 1))
report("1a. ord u_{-kappa} >= kappa, kappa <= %d (to Q^%d)" % (J, T), ok, J + 1)
N31, N11 = coneminus2(1, 1, 3), coneminus2(1, 1, 1)
ok = all(N31[i] == -U[0][i] for i in range(T + 1)) and all(N11[i] == -U[-1][i + 1] for i in range(T))
report("1b. Theorem 2.2 (first part): N^-_(3,1) = -u_0 and N^-_(1,1) = -u_{-1}/Q, to Q^%d" % (T - 1), ok, 2)
print("      2 u_0 =", U[0][:8], " 2 u_{-1} =", U[-1][:8])

# ---- exact Laurent polynomials: dict (xexp, qexp) -> int, and dict qexp -> int ---------------------
def padd(a, b, s=1):
    c = dict(a)
    for e, v in b.items():
        w = c.get(e, 0) + s * v
        if w: c[e] = w
        else: c.pop(e, None)
    return c
def pmul(a, b):
    c = {}
    for (i, e), v in a.items():
        for (j2, f), w in b.items():
            c[(i + j2, e + f)] = c.get((i + j2, e + f), 0) + v * w
    return {e: v for e, v in c.items() if v}
@lru_cache(None)
def _qb(A, B):
    if B < 0 or B > A: return ()
    if B == 0 or B == A: return ((0, 1),)
    d = dict(_qb(A - 1, B - 1))
    for e, v in _qb(A - 1, B): d[e + B] = d.get(e + B, 0) + v
    return tuple(sorted(d.items()))
def xpoch(n, sh):
    r = {(0, 0): 1}
    for i in range(n): r = pmul(r, {(0, 0): 1, (1, sh + i): -1})
    return r
def phi(alpha):          # in x and q
    if alpha == 1: return {(1, 0): 1}
    j = (alpha - 3) // 2; f = {(1, 0): 1}
    for r in range(j + 1):
        cf = {(0, e - (r + 1) * (j - r)): v for e, v in _qb(j + r + 2, 2 * r + 2)}
        f = padd(f, pmul(cf, pmul({(-r, 0): 1}, xpoch(r + 1, 0))))
    return f
def psi(m):
    f = {}
    for r in range(m):
        cf = {(0, e - r * (m - 1 - r)): v for e, v in _qb(m + r, 2 * r + 1)}
        f = padd(f, pmul(cf, pmul({(-r, 0): 1}, xpoch(r, 1))))
    return f
def check_dual(f):       # f(q^n; q) at q = 1/Q as a Laurent polynomial in X = Q^n over Z[Q, 1/Q]
    return {(-i, -e): v for (i, e), v in f.items()}

def tuples(k, mmax):
    def rec(i, lo):
        if i == k: yield []; return
        for v in range(lo, mmax + 1):
            for rest in rec(i + 1, v): yield [v] + rest
    return rec(1, 0)
def data(k, l, b, ns):
    """c_1..c_{k-1}, pref exponent, pref polynomial (dict qexp -> int) or None if the tuple contributes 0"""
    if k == 1: return [0], 0, {0: 1}
    chi = [1 if r < l else 0 for r in range(1, k)]
    cs = []; run = 0
    for r in range(k - 1):
        run += 2 * ns[r] + chi[r] - b; cs.append(run)
    if any(c < 0 for c in cs): return None
    m, c = ns[-1], cs[-1]
    e = -sum(x * x + (1 - b) * x for x in ns) - sum((ns[i + 1] - ns[i]) * cs[i] for i in range(k - 2)) + m * c
    pol = {0: 1}
    for i in range(k - 2):
        nb = dict(_qb(ns[i + 1] - ns[i] + cs[i], cs[i])); new = {}
        for e1, v1 in pol.items():
            for e2, v2 in nb.items(): new[e1 + e2] = new.get(e1 + e2, 0) + v1 * v2
        pol = new
    return cs, e, pol

# ---- 3. the exponent identity (4.5) -----------------------------------------------------------------
ok, cnt = True, 0
for k in range(2, KMAX + 2):
    for l in range(1, k + 1):
        chi = [1 if r < l else 0 for r in range(1, k)]
        for b in (0, 1):
            for ns in tuples(k, 5):
                d = data(k, l, b, ns)
                if d is None: continue
                cs, e, pol = d; m = ns[-1]
                for j in range(0, cs[-1] + 1):
                    E = e + j * (j - 1) // 2 + (1 - m) * j
                    rhs2 = 2 * sum(x * x - x for x in ns[:-1]) + (m * m - 2 * m) + (j - m) ** 2 + j + 2 * sum(ch * x for ch, x in zip(chi, ns))
                    ok &= (2 * E == rhs2) and E >= 0; cnt += 1
report("3. Lemma 4.3: E = sum(n_i^2 - n_i) + m^2/2 - m + (j-m)^2/2 + j/2 + sum chi_i n_i >= 0", ok, cnt)

# ---- 2. the terms at q = 1/Q, exact (dict arithmetic), small n -------------------------------------
def dmul(a, b):
    c = {}
    for e, v in a.items():
        for f, w in b.items(): c[e + f] = c.get(e + f, 0) + v * w
    return {e: v for e, v in c.items() if v}
def dadd(a, b, s=1):
    c = dict(a)
    for e, v in b.items():
        w = c.get(e, 0) + s * v
        if w: c[e] = w
        else: c.pop(e, None)
    return c
def dpoch(n):
    r = {0: 1}
    for i in range(1, n + 1): r = dmul(r, {0: 1, i: -1})
    return r
def Hq(k, l, b, n):
    out = {}
    chi = [1 if r < l else 0 for r in range(1, k)]
    for ns in tuples(k, n):
        full = ns + [n]; t = {0: 1}; run = 0
        for i in range(1, k):
            run += 2 * full[i - 1] + chi[i - 1] - b
            t = dmul(t, {full[i - 1] ** 2 + (1 - b) * full[i - 1]: 1})
            t = dmul(t, dict(_qb(full[i] - full[i - 1] + run, full[i] - full[i - 1])))
        out = dadd(out, t)
    return out
def at(f, n):
    c = {}
    for (i, e), v in f.items(): c[i * n + e] = c.get(i * n + e, 0) + v
    return {e: v for e, v in c.items() if v}
ok, cnt = True, 0
for k in range(2, min(KMAX, 3) + 1):
    for l in range(1, k + 1):
        for alpha in range(1, 2 * k + 2, 2):
            for fam in ("B", "A"):
                b = 0 if fam == "B" else 1
                w = psi((2 * k + 3 - alpha) // 2) if fam == "B" else phi(alpha)
                wd = check_dual(w)
                for n in range(0 if fam == "B" else 1, 5):
                    # the term of the series at q, then q -> 1/Q
                    if fam == "B": t = dmul(dmul({n * (n + 1) // 2: (-1) ** n}, dpoch(n)), dmul(at(w, n), Hq(k, l, 0, n)))
                    else: t = dmul(dmul({n * (n - 1) // 2: (-1) ** n}, dpoch(n - 1)), dmul(at(w, n), Hq(k, l, 1, n)))
                    lhs = {-e: v for e, v in t.items()}
                    # sum over all tuples with m <= n + 2 of prefactor * R(Q^n); (Q)_c divides out exactly
                    rhs = {}
                    for ns in tuples(k, n + 2):
                        d = data(k, l, b, ns)
                        if d is None: continue
                        cs, e, pol = d; m, c = (ns[-1] if ns else 0), cs[-1]
                        g = dict(_qb(n - m + c, c)) if n >= m else {}       # (Q^{n-m+1})_c/(Q)_c at X = Q^n
                        if n < m: assert m - c <= n, "no vanishing"
                        r = dmul(dmul(pol, {e - n * c: 1}), g)
                        r = dmul(r, at(wd, n))
                        if fam == "A": r = dmul(r, {n: -1})
                        rhs = dadd(rhs, r)
                    pre = dmul({-n * (n + 1): 1}, dpoch(n)) if fam == "B" else dmul({-n * n: 1}, dpoch(n - 1))
                    ok &= (lhs == dmul(pre, rhs)); cnt += 1
report("2. Lemma 4.2: the terms of B_alpha, A_alpha at q = 1/Q through R_n(Q^n), k <= 3, n <= 4 (exact)", ok, cnt)

# ---- 4. the rule against the cone sums ---------------------------------------------------------------
def to_series(pol, sh):
    """dict qexp -> int times Q^sh, as a list; exponents must be >= 0 after the shift, else None"""
    c = [0] * (T + 1)
    for e, v in pol.items():
        if e + sh < 0: return None
        if e + sh <= T: c[e + sh] += v
    return c
def rule2(k, l, alpha, fam, mmax):
    """2 * rule(B_alpha) or 2 * rule(A_alpha) to Q^M (Definition 2.3)"""
    b = 0 if fam == "B" else 1
    wd = check_dual(psi((2 * k + 3 - alpha) // 2) if fam == "B" else phi(alpha))
    tot = [0] * (T + 1)
    for ns in tuples(k, mmax):
        d = data(k, l, b, ns)
        if d is None: continue
        cs, e, pol = d; m, c = (ns[-1] if ns else 0), cs[-1]
        for j in range(0, c + 1):
            E = e + j * (j - 1) // 2 + (1 - m) * j
            if E - 14 > M: continue
            base = smul(list(sipoch(j)), list(sipoch(c - j)))
            for (i, ee), v in wd.items():
                # X-exponent: j - c + i (+1 for A); Lambda[X^t] = u_t, Lambda'[X^t] = Q^{t-1} u_{t-1}
                if fam == "B":
                    t = j - c + i; ser = U[t]; sh = E + ee; sign = (-1) ** j
                else:
                    t = j - c + i + 1; ser = U[t - 1]; sh = E + ee + (t - 1); sign = -(-1) ** j
                # ser has order >= -t resp. >= -(t-1) when the index is <= 0, so shift it first if needed
                lo = min([x for x, y in enumerate(ser) if y] + [T + 1])
                if lo + sh < 0 and min(pol) + lo + sh < 0: raise ValueError("negative order")
                s1 = sshift_safe(ser, sh) if sh >= 0 else ser[-sh:] + [0] * (-sh)
                polser = [0] * (T + 1)
                for e1, v1 in pol.items():
                    if 0 <= e1 <= T: polser[e1] += v1
                term = smul(smul(polser, base), s1)
                tot = sadd(tot, term, sign * v)
    return tot[:M + 1]
okB, okA, cnt = True, True, 0
mmax = int((2 * (M + 16)) ** 0.5) + 3
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        be = 2 * k - 2 * l + 1
        for alpha in range(1, 2 * k + 2, 2):
            Nm2 = coneminus2(k, l, alpha)[:M + 1]
            d, e = (alpha - be) // 2, (be - alpha) // 2
            pa = [0] * (M + 1); pb = [0] * (M + 1)
            for i in range(1, d):
                if i * (d - i) <= M: pa[i * (d - i)] += 2
            for i in range(0, e + 1):
                if i * (e - i) <= M: pb[i * (e - i)] += 2
            rb = rule2(k, l, alpha, "B", mmax); ra = rule2(k, l, alpha, "A", mmax)
            okB &= (rb == [-x + y for x, y in zip(Nm2, pb)])
            okA &= (ra == [x - y for x, y in zip(Nm2, pa)])
            cnt += 1
report("4a. Theorem 2.6: rule(B_alpha) = -N^- + polynomial, k <= %d, to Q^%d" % (KMAX, M), okB, cnt)
report("4b. Theorem 2.6: rule(A_alpha) = +N^- - polynomial, k <= %d, to Q^%d" % (KMAX, M), okA, cnt)
print("failures:", fails)
sys.exit(1 if fails else 0)
