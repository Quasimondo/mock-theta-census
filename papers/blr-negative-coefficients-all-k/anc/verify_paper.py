"""Checks of the displayed statements of the paper, from the definitions.

Part 3 (Section 3): Lemma 3.1 (the two expansions of H_n quoted from [BLR]), Lemma 3.2 (unit sums),
Lemma 3.4 (the weights), Proposition 3.6 (Hecke-type forms), Theorem 2.1.
Exact arithmetic with truncated Laurent series in q (dictionaries exponent -> integer).
Usage: python3 verify_paper.py [kmax] [N]
"""
import sys
from functools import lru_cache

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
N = int(sys.argv[2]) if len(sys.argv) > 2 else 60

def add(a, b, s=1):
    c = dict(a)
    for e, v in b.items():
        w = c.get(e, 0) + s * v
        if w: c[e] = w
        else: c.pop(e, None)
    return c

def mul(a, b, top=None):
    top = N if top is None else top
    c = {}
    for e, v in a.items():
        for f, w in b.items():
            g = e + f
            if g <= top:
                c[g] = c.get(g, 0) + v * w
    return {e: v for e, v in c.items() if v}

def mono(e, v=1): return {e: v}
ONE = {0: 1}

@lru_cache(None)
def poch(n, shift=1):
    """(q^shift; q)_n as a polynomial, exact (shift may be <= 0)."""
    r = ONE
    for i in range(n):
        r = mul(r, add(ONE, mono(shift + i), -1), top=10**9)
    return r

@lru_cache(None)
def qbin(A, B):
    if B < 0 or B > A: return {}
    if B == 0 or B == A: return ONE
    return add(qbin(A - 1, B - 1), mul(mono(B), qbin(A - 1, B), top=10**9))

def inv_poch(n, shift=1, top=None):
    """1/(q^shift; q)_n mod q^(top+1), shift >= 1."""
    top = N if top is None else top
    r = [0] * (top + 1); r[0] = 1
    for i in range(n):
        s = shift + i
        for e in range(s, top + 1):
            r[e] += r[e - s]
    return {e: v for e, v in enumerate(r) if v}

@lru_cache(None)
def H(k, l, b, n):
    """H_n(k, l; b; q) of (2.1), exact polynomial."""
    chi = [1 if r < l else 0 for r in range(1, k)]
    total = {}
    # iterative enumeration of n_1 <= n_2 <= ... <= n_{k-1} <= n_k = n
    def enum(i, lo, csum):
        """returns list of (n_i, csum_i, weight q^{...}) chains as generator of (ns, cs list)"""
        if i == k:
            yield [], []
            return
        for ni in range(lo, n + 1):
            cs = csum + 2 * ni + chi[i - 1]
            for ns, cl in enum(i + 1, ni, cs):
                yield [ni] + ns, [cs] + cl
    for ns, cl in enum(1, 0, 0):
        full = ns + [n]
        t = ONE
        for i in range(1, k):
            ni, nn = full[i - 1], full[i]
            ci = cl[i - 1] - b * i
            t = mul(t, mono(ni * ni + (1 - b) * ni), top=10**9)
            t = mul(t, qbin(nn - ni + ci, nn - ni), top=10**9)
            if not t: break
        total = add(total, t)
    return total

def trunc(a): return {e: v for e, v in a.items() if e <= N}
def eq(a, b): return trunc(a) == trunc(b)

fails = 0
def report(name, ok, n):
    global fails
    print(("PASS  " if ok else "FAIL  ") + name + "  (" + str(n) + " cases)")
    if not ok: fails += 1

# ---- Lemma 3.1 -------------------------------------------------------------------------------
def s_minus(k, l, r):
    pp, be = 2 * k + 1, 2 * k - 2 * l + 1
    return _sum(((-(pp * nu * nu + be * nu) // 2), (-1) ** (nu % 2)) for nu in range(-r, r))
def s_full(k, l, r):
    pp, be = 2 * k + 1, 2 * k - 2 * l + 1
    return _sum(((-(pp * nu * nu + be * nu) // 2), (-1) ** (nu % 2)) for nu in range(-r, r + 1))
def _sum(it):
    c = {}
    for e, v in it:
        c[e] = c.get(e, 0) + v
    return {e: v for e, v in c.items() if v}
def a1(k, l, r):   # a_r of (3.1)
    t = mul(mono((k + 1) * r * r - r, -1), add(ONE, mono(2 * r), -1), top=10**9)
    return mul(t, s_minus(k, l, r), top=10**9)
def a2num(k, l, r):  # (1-q) a'_r of (3.2)
    t = mul(mono((k + 1) * r * r + k * r), add(ONE, mono(2 * r + 1), -1), top=10**9)
    return mul(t, s_full(k, l, r), top=10**9)

ok, cnt = True, 0
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        for n in range(0, 6):
            if n >= 1:
                rhs = {}
                for r in range(1, n + 1):
                    rhs = add(rhs, mul(mul(a1(k, l, r), inv_poch(n - r)), inv_poch(n + r)))
                ok &= eq(H(k, l, 1, n), rhs); cnt += 1
            rhs = {}
            for r in range(0, n + 1):   # 1/((q)_{n-r}(q^2)_{n+r}) with a'_r = a2num/(1-q): 1/((1-q)(q^2)_{n+r}) = 1/(q)_{n+r+1}
                rhs = add(rhs, mul(mul(a2num(k, l, r), inv_poch(n - r)), inv_poch(n + r + 1)))
            ok &= eq(H(k, l, 0, n), rhs); cnt += 1
report("Lemma 3.1: the two expansions of H_n, n <= 5", ok, cnt)

# ---- Lemma 3.2 -------------------------------------------------------------------------------
ok, cnt = True, 0
nmax = 30
for j in range(-1, 5):
    for r in range(1, 7):
        lhs = {}
        for n in range(r, nmax):
            t = mul(mono(n * (n - 1) // 2 - j * n, (-1) ** (n % 2)), poch(n + j), top=N + 40)
            lhs = add(lhs, mul(mul(t, inv_poch(n - r, top=N + 40), top=N + 40), inv_poch(n + r, top=N + 40), top=N + 40))
        if j >= 0:
            rhs = mul(mono(r * (r - 1) // 2 - j * r, (-1) ** (r % 2)), poch(2 * j + 1, r - j), top=N + 40)
        else:
            rhs = mul(mono(r * (r + 1) // 2, (-1) ** (r % 2)), inv_poch(1, r, top=N + 40), top=N + 40)
        ok &= eq(lhs, rhs); cnt += 1
for j in range(0, 5):
    for r in range(0, 7):
        lhs = {}
        for n in range(r, nmax):
            t = mul(mono(n * (n + 1) // 2 - j * n, (-1) ** (n % 2)), poch(n + j), top=N + 40)
            # 1/((q)_{n-r}(q^2)_{n+r}) = (1-q)/((q)_{n-r}(q)_{n+r+1})
            t = mul(t, add(ONE, mono(1), -1), top=N + 40)
            lhs = add(lhs, mul(mul(t, inv_poch(n - r, top=N + 40), top=N + 40), inv_poch(n + r + 1, top=N + 40), top=N + 40))
        rhs = mul(mono(r * (r + 1) // 2 - j * r, (-1) ** (r % 2)), poch(2 * j, r + 1 - j), top=N + 40)
        rhs = mul(rhs, add(ONE, mono(1), -1), top=N + 40)
        ok &= eq(lhs, rhs); cnt += 1
report("Lemma 3.2: the unit sums, j <= 4, r <= 6", ok, cnt)

# ---- weights: Laurent polynomials in x over Z[q, 1/q], as dict (xexp, qexp) -> int ------------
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
            key = (i + j2, e + f)
            c[key] = c.get(key, 0) + v * w
    return {e: v for e, v in c.items() if v}
def lift(a): return {(0, e): v for e, v in a.items()}
def xq(i, e, v=1): return {(i, e): v}
P1 = {(0, 0): 1}
def xpoch(n, shift):   # (x q^shift; q)_n
    r = P1
    for i in range(n):
        r = pmul(r, padd(P1, xq(1, shift + i), -1))
    return r
def cA(j, r): return mul(mono(-(r + 1) * (j - r)), qbin(j + r + 2, 2 * r + 2), top=10**9)
def cB(m, r): return mul(mono(-r * (m - 1 - r)), qbin(m + r, 2 * r + 1), top=10**9)
def phi(alpha):
    if alpha == 1: return xq(1, 0)
    j = (alpha - 3) // 2
    f = xq(1, 0)
    for r in range(j + 1):
        f = padd(f, pmul(lift(cA(j, r)), pmul(xq(-r, 0), xpoch(r + 1, 0))))
    return f
def psi(m):
    f = {}
    for r in range(m):
        f = padd(f, pmul(lift(cB(m, r)), pmul(xq(-r, 0), xpoch(r, 1))))
    return f

ok, cnt = True, 0
for j in range(0, 7):   # (3.5): x + sum c x^{-r}(1-x)(x q^{-r})_{2r+1} = x^{-j}(1+x^{2j+3})/(1+x)
    lhs = xq(1, 0)
    for r in range(j + 1):
        lhs = padd(lhs, pmul(lift(cA(j, r)), pmul(pmul(xq(-r, 0), padd(P1, xq(1, 0), -1)), xpoch(2 * r + 1, -r))))
    rhs = {}
    for i in range(0, 2 * j + 3):
        rhs = padd(rhs, xq(-j + i, 0, (-1) ** i))
    ok &= (lhs == rhs); cnt += 1
for m in range(1, 8):   # (3.6): sum d x^{-r}(x q^{1-r})_{2r} = x^{1-m}(1 - q^m x^{2m})/(1 - q x^2)
    lhs = {}
    for r in range(m):
        lhs = padd(lhs, pmul(lift(cB(m, r)), pmul(xq(-r, 0), xpoch(2 * r, 1 - r))))
    rhs = {}
    for i in range(m):
        rhs = padd(rhs, xq(1 - m + 2 * i, i))
    ok &= (lhs == rhs); cnt += 1
report("Lemma 3.4: the weights, j <= 6, m <= 7 (exact)", ok, cnt)
ok = (phi(3) == P1) and (psi(1) == P1) and (psi(2) == padd(P1, xq(-1, 0)))
ok &= (phi(5) == padd(padd(xq(-1, 0), xq(0, -1)), xq(1, -1), -1))
report("phi_3 = 1, psi_1 = 1, psi_2 = 1 + 1/x, phi_5 = 1/x + (1 - x)/q", ok, 4)

def at(f, n):   # f(q^n)
    c = {}
    for (i, e), v in f.items():
        g = i * n + e
        c[g] = c.get(g, 0) + v
    return {e: v for e, v in c.items() if v}

# ---- the series A_alpha, B_alpha; Proposition 3.6; Theorem 2.1 --------------------------------
def Aser(k, l, alpha):
    f, tot, j = phi(alpha), {}, (alpha - 3) // 2
    n = 1
    while n * (n - 1) // 2 - max(j, 0) * n - max(j, 0) ** 2 <= N:
        t = mul(mono(n * (n - 1) // 2, (-1) ** (n % 2)), poch(n - 1), top=10**9)
        t = mul(t, at(f, n), top=10**9)
        tot = add(tot, trunc(mul(t, H(k, l, 1, n), top=N)))
        n += 1
    return trunc(tot)
def Bser(k, l, alpha):
    m = (2 * k + 3 - alpha) // 2
    f, tot = psi(m), {}
    n = 0
    while n * (n + 1) // 2 - m * n - m * m <= N:
        t = mul(mono(n * (n + 1) // 2, (-1) ** (n % 2)), poch(n), top=10**9)
        t = mul(t, at(f, n), top=10**9)
        tot = add(tot, trunc(mul(t, H(k, l, 0, n), top=N)))
        n += 1
    return trunc(tot)
def E(k, l, alpha, n, nu):
    p, pp, be = 2 * k + 3, 2 * k + 1, 2 * k - 2 * l + 1
    return (p * n * n + alpha * n - pp * nu * nu - be * nu) // 2
def Nplus(k, l, alpha):
    p, pp, be = 2 * k + 3, 2 * k + 1, 2 * k - 2 * l + 1
    c, R = {}, 60
    for n in range(-R, R + 1):
        for nu in range(-R, R + 1):
            if pp * abs(2 * p * n + alpha) > p * abs(2 * pp * nu + be):
                e = E(k, l, alpha, n, nu)
                if e <= N: c[e] = c.get(e, 0) + (-1) ** ((n + nu) % 2)
    return {e: v for e, v in c.items() if v}
def heckeA(k, l, alpha):
    c = {}
    for n in range(1, 60):
        for nu in range(-n, n):
            for e in (E(k, l, alpha, -n, nu), E(k, l, alpha, n, nu)):
                if e <= N: c[e] = c.get(e, 0) - (-1) ** ((n + nu) % 2)
    return {e: v for e, v in c.items() if v}
def heckeB(k, l, alpha):
    m = (2 * k + 3 - alpha) // 2
    c = {}
    for n in range(0, 60):
        for nu in range(-n, n + 1):
            e = E(k, l, alpha, n, nu); s = (-1) ** ((n + nu) % 2)
            if e <= N: c[e] = c.get(e, 0) + s
            if e + m * (2 * n + 1) <= N: c[e + m * (2 * n + 1)] = c.get(e + m * (2 * n + 1), 0) - s
    return {e: v for e, v in c.items() if v}

okH, okT, okC, cnt = True, True, True, 0
for k in range(1, KMAX + 1):
    for l in range(1, k + 1):
        be = 2 * k - 2 * l + 1
        for alpha in range(1, 2 * k + 2, 2):
            A, B, Np = Aser(k, l, alpha), Bser(k, l, alpha), Nplus(k, l, alpha)
            okH &= (A == heckeA(k, l, alpha)) and (B == heckeB(k, l, alpha))
            d, e = (alpha - be) // 2, (be - alpha) // 2
            LA = _sum((-i * (d - i), 1) for i in range(1, d))
            LB = _sum((-i * (e - i), 1) for i in range(0, e + 1))
            okT &= (add(add(A, Np), LA) == {}) and (add(add(B, Np, -1), LB, -1) == {})
            okC &= (add(A, Np, -1) != {})          # control: the other sign fails
            cnt += 1
report("Proposition 3.6: Hecke-type forms of A_alpha and B_alpha, k <= %d, to q^%d" % (KMAX, N), okH, 2 * cnt)
report("Theorem 2.1: A_alpha = -N+ - ..., B_alpha = N+ + ..., k <= %d, to q^%d" % (KMAX, N), okT, 2 * cnt)
report("control: A_alpha = +N+ fails in every case", okC, cnt)
def F3(k, l):
    tot = {}
    for n in range(1, 14):
        t = mul(mono(n * (n + 1) // 2, (-1) ** (n % 2)), poch(n - 1), top=10**9)
        tot = add(tot, trunc(mul(t, H(k, l, 1, n), top=N)))
    return trunc(tot)
def F1(k, l):
    tot = {}
    for n in range(0, 14):
        t = mul(mono(n * (n + 1) // 2, (-1) ** (n % 2)), poch(n), top=10**9)
        tot = add(tot, trunc(mul(t, H(k, l, 0, n), top=N)))
    return trunc(tot)
ok = all(Aser(k, l, 1) == F3(k, l) and Bser(k, l, 2 * k + 1) == F1(k, l) for k in range(1, KMAX + 1) for l in range(1, k + 1))
report("A_1 = F_3 and B_{2k+1} = F_1", ok, KMAX * (KMAX + 1))
print("failures:", fails)
sys.exit(1 if fails else 0)
