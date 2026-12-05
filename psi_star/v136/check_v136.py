"""Independent check of addendum v136 (k = 4, Observation M27), Claude Opus 5.5, 5 Dec 2026.
Own code, written from the text of v136 (notation line and §1); nothing from rank4.py.  Exact rational arithmetic.

  1. T_l[s, kappa] from the rule (the triple sum of the notation line, terms with j = s and c - j = kappa).
  2. (a): T against (-1)^s Q^F P^(l)_{M,kappa} / ((Q)_kappa (Q)_s).
  3. (b), (c): rank of all rows (l, s) on the columns kappa of one parity, and the basis rows l = 1, s = 0, 2 / 1, 3;
     w, w', v, v' of §0 item 2 against the basis rows.
  4. The Remark: the part n1 = 0 of P_{i,2i} = the part with integer powers of x in (-x^(1/2); x)_i (symbolic, sympy).
Values of Q not used in v136: 2/9, -5/13, 3/17; ranges s <= 24, kappa <= 31.
"""
import sys
from fractions import Fraction as Fr
from functools import lru_cache

def make(Q):
    @lru_cache(None)
    def qp(n):                         # (Q; Q)_n
        p = Fr(1)
        for k in range(1, n + 1): p *= 1 - Q ** k
        return p
    def qb(n, k):                      # [n; k]_Q
        if k < 0 or n < 0 or k > n: return Fr(0)
        return qp(n) / (qp(k) * qp(n - k))
    return qp, qb

def chis(l): return [1 if l > i else 0 for i in (1, 2, 3)]

def T_rule(Q, qp, qb, l, s, kap):
    c1_, c2_, c3_ = chis(l); chi = c1_ + c2_ + c3_
    if (s + kap - chi) % 2: return Fr(0)
    Mtot = (s + kap - chi) // 2
    if Mtot < 0: return Fr(0)
    tot = Fr(0)
    for m in range(Mtot + 1):
        for n2 in range(m + 1):
            n1 = Mtot - m - n2
            if not (0 <= n1 <= n2): continue
            c1 = 2 * n1 + c1_; c2 = 2 * (n1 + n2) + c1_ + c2_; c = 2 * (n1 + n2 + m) + chi
            assert c == s + kap
            e0 = -(n1 * n1 + n1 + n2 * n2 + n2 + m * m + m) - (n2 - n1) * c1 - (m - n2) * c2 + m * c
            j = s
            ej = j * (j - 1) // 2 + (1 - m) * j
            tot += Q ** (e0 + ej) * qb(n2 - n1 + c1, c1) * qb(m - n2 + c2, c2) / qp(c) * (-1) ** j * qb(c, j)
    return tot

def T_formula(Q, qp, qb, l, s, kap):
    x1, x2, x3 = chis(l); chi = x1 + x2 + x3
    if (s + kap - chi) % 2: return Fr(0)
    M = (s + kap - chi) // 2
    if M < 0: return Fr(0)
    F = M * M + M * (x1 + x2 + 2 * x3 - kap) + chi + x1 * x2 + x1 * x3 + x2 * x3 - kap * chi + kap * (kap - 1) // 2
    return (-1) ** s * Q ** F * P(Q, qb, l, M, kap) / (qp(kap) * qp(s))

def P(Q, qb, l, M, kap):
    x1, x2, x3 = chis(l); tot = Fr(0)
    for n2 in range(M + 1):
        for n1 in range(n2 + 1):
            if n1 + 2 * n2 > M: continue
            H = 2 * n1 * n1 + 2 * n1 * n2 + 2 * n2 * n2 + (2 * x1 + x2 - kap) * n1 + (x1 + 2 * x2 - kap) * n2
            tot += Q ** H * qb(n1 + n2 + x1, n2 - n1) * qb(M + n1 + x1 + x2, M - n1 - 2 * n2)
    return tot

def rank(rows):
    A = [list(r) for r in rows if any(r)]; rk = 0; ncol = len(A[0]) if A else 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(A)) if A[i][col] != 0), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]
        for i in range(len(A)):
            if i != rk and A[i][col] != 0:
                f = A[i][col] / A[rk][col]
                A[i] = [a - f * b for a, b in zip(A[i], A[rk])]
        rk += 1
    return rk

ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)

SMAX, KMAX = 24, 31
for Q in (Fr(2, 9), Fr(-5, 13), Fr(3, 17)):
    qp, qb = make(Q)
    # 2. (a) against the rule
    ok = all(T_rule(Q, qp, qb, l, s, k) == T_formula(Q, qp, qb, l, s, k)
             for l in range(1, 5) for s in range(13) for k in range(17))
    report(f'Q = {Q}: (a) the formula for T equals the rule, l = 1..4, s <= 12, kappa <= 16', ok)
    # 3. (b), (c)
    T = {(l, s, k): T_rule(Q, qp, qb, l, s, k) for l in range(1, 5) for s in range(SMAX + 1) for k in range(KMAX + 1)}
    for par, basis in ((0, (0, 2)), (1, (1, 3))):
        cols = [k for k in range(KMAX + 1) if k % 2 == par]
        rows = [[T[(l, s, k)] for k in cols] for l in range(1, 5) for s in range(SMAX + 1)]
        nz = sum(1 for r in rows if any(r))
        B = [[T[(1, s, k)] for k in cols] for s in basis]
        rk_all, rk_b = rank(rows), rank(B)
        rk_plus = max(rank(B + [r]) for r in rows)
        report(f'Q = {Q}: {"even" if par == 0 else "odd "} kappa: rank of the {nz} nonzero rows (l, s <= {SMAX}) on {len(cols)} columns = {rk_all}; '
               f'basis rows l = 1, s = {basis} have rank {rk_b} and span every row', rk_all == 2 and rk_b == 2 and rk_plus == 2)
    # w, w', v, v' of §0 item 2 against the basis rows
    ok = True
    for i in range(KMAX // 2):
        k = 2 * i
        w = Q ** (i * i - i) * P(Q, qb, 1, i, k) / qp(k)
        w2 = Q ** (i * i - i + 1) * P(Q, qb, 1, i + 1, k) / (qp(k) * qp(2))
        ok &= w == T[(1, 0, k)] and w2 == T[(1, 2, k)]
        k = 2 * i + 1
        if k > KMAX: continue
        v = -Q ** (i * i) * P(Q, qb, 1, i + 1, k) / (qp(k) * qp(1))
        v2 = -Q ** (i * i + 2) * P(Q, qb, 1, i + 2, k) / (qp(k) * qp(3))
        ok &= v == T[(1, 1, k)] and v2 == T[(1, 3, k)]
    report(f'Q = {Q}: w_i, w\'_i, v_i, v\'_i of §0 item 2 equal T_1[0], T_1[2], T_1[1], T_1[3], kappa <= {KMAX}', ok)

# 4. The Remark, symbolically
import sympy as sp
x = sp.symbols('x', positive=True); y = sp.symbols('y', positive=True)       # y = x^(1/2), Q = 1/x = y^-2
Qs = 1 / y ** 2
def qbs(n, k):
    if k < 0 or k > n: return sp.Integer(0)
    num = sp.prod([1 - Qs ** (n - t) for t in range(k)]); den = sp.prod([1 - Qs ** (t + 1) for t in range(k)])
    return sp.cancel(num / den)
ok = True
for i in range(0, 9):
    lhs = sp.expand(sp.cancel(sum(Qs ** (2 * n2 * n2 - 2 * i * n2) * qbs(i, 2 * n2) for n2 in range(i // 2 + 1))))
    full = sp.expand(sp.prod([1 + y ** (2 * m - 1) for m in range(1, i + 1)]))
    even = sp.Add(*[t for t in sp.Add.make_args(full) if sp.degree(t, y) % 2 == 0])
    ok &= sp.simplify(lhs - even) == 0
report('Remark: part n1 = 0 of P_{i,2i} = integer-power part of (-x^(1/2); x)_i, symbolically, i <= 8', ok)

print('\nALL OK' if ok_all else '\nSOME CHECKS FAILED')
