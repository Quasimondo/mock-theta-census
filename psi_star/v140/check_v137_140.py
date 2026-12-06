"""Independent check of addenda v137 to v140 (k = 4, Observation M27), Claude Opus 5.5, 6 Dec 2026. Own code from the texts and from
v101 §1 (the rule) and v136 (T_l[s, kappa]); nothing from the scripts of v137-v140 or of ChatGPT. Exact: Laurent polynomials in Q as
dicts.
  1. Theorem 135 (v140): (Q)_kappa (Q)_s T_l[s, kappa], collected from the tuples of the rule (n1 <= n2 <= m, j = s, c - j = kappa),
     against (-1)^s Q^F P^(l)_{M,kappa}, l = 1..4, s <= 10, kappa <= 12; and zero when s + kappa - chi is odd or negative.
  2. P_{M,kappa} in the (a, d) form of v137 = P^(1) of Theorem 135, M <= 12, kappa <= 12.
  3. Theorem 131 (v137): (A), (B), (a), (b) for -2 <= i <= 6 where stated, m <= 6; (b) the recurrences for a, b, c, e and
     K = a K(.,0) + b J(.,0), J = c K(.,0) + e J(.,0); (c) a_m = C_m, b_m = C_m - D_m, J(i,0) = -v_i; (d) K(i,m)(Q) = K(m,i)(1/Q);
     (e) K(i,2) = (1+Q+Q^2)K(i,1) - Q K(i,0).
  4. Theorem 132 (v138): (A deg), (B deg), (a deg), (b deg); (b) K deg = A U + B V, Q J deg = c U + e V; (c) U0, V0, U1, V1; (d) reflection.
  5. Theorem 133 (v139): (E), (O) for -2 <= i <= 6, m <= 6 (with the convention that the arrays vanish below their range); the two
     minors Q^2 and 1.
  6. Theorem 134 (v139): P^(1,1)_{M-2,kappa} = Q^(kappa-1)[Q^-M (P^(1,0)_{M,kappa} - P^(1,0)_{M-1,kappa}) - P^(0,0)_{M,kappa}], M, kappa <= 12.
Controls: 1 with n1 added to e0; 3 (e) with Q^2 in place of Q.
"""
from fractions import Fraction as Fr
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def add(a, b, c=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + c*v
        if out[e] == 0: del out[e]
    return out
def mul(a, b):
    out = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            out[e1 + e2] = out.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in out.items() if v}
def mono(e, c=1): return {e: c}
def sc(a, c): return {e: c*v for e, v in a.items()} if c else {}
def sh(a, e): return {k + e: v for k, v in a.items()}
def inv_Q(a): return {-e: v for e, v in a.items()}             # Q -> 1/Q
GB = {}
def gb(n, k):
    if k < 0 or k > n or n < 0: return {}
    if (n, k) not in GB:
        GB[(n, k)] = {0: 1} if k in (0, n) else add(gb(n - 1, k - 1), sh(gb(n - 1, k), k))
    return GB[(n, k)]
def poch(m):                                                     # (Q;Q)_m
    p = {0: 1}
    for i in range(1, m + 1): p = mul(p, {0: 1, i: -1})
    return p
ONE = {0: 1}

# ---------- P^(l) of Theorem 135 and the (a, d) form of v137
def chis(l): return (1 if l > 1 else 0, 1 if l > 2 else 0, 1 if l > 3 else 0)
def P_l(c1, c2, M, kap):
    out = {}
    if M < 0: return out
    for n1 in range(0, M + 1):
        for n2 in range(n1, M + 1):
            if n1 + 2*n2 > M: break
            H = 2*n1*n1 + 2*n1*n2 + 2*n2*n2 + (2*c1 + c2 - kap)*n1 + (c1 + 2*c2 - kap)*n2
            out = add(out, sh(mul(gb(n1 + n2 + c1, n2 - n1), gb(M + n1 + c1 + c2, M - n1 - 2*n2)), H))
    return out
def P_ad(M, kap, top=0):                                        # sum_{a,d} Q^{2(a^2-ad+d^2)-kap d} [d+top; 2a][M+a; 2d]
    out = {}
    for d in range(0, M + 3):
        for a in range(0, d + 2):
            b1 = gb(d + top, 2*a); b2 = gb(M + a, 2*d)
            if not b1 or not b2: continue
            out = add(out, sh(mul(b1, b2), 2*(a*a - a*d + d*d) - kap*d))
    return out

# ---------- 1. Theorem 135 against the rule
def T_rule(l, s, kap, bump=0):                                  # (Q)_kap (Q)_s T_l[s, kap] from the tuples of v101, k = 4
    c1x, c2x, c3x = chis(l)
    out = {}
    for m in range(0, 30):
        for n2 in range(0, m + 1):
            for n1 in range(0, n2 + 1):
                c_1 = 2*n1 + c1x; c_2 = c_1 + 2*n2 + c2x; c = c_2 + 2*m + c3x
                j = s
                if c - j != kap: continue
                ns = (n1, n2, m); cs = (c_1, c_2, c)
                e0 = -sum(n*n + n for n in ns) - (n2 - n1)*c_1 - (m - n2)*c_2 + m*c + bump*n1
                E = e0 + j*(j - 1)//2 + (1 - m)*j
                term = mul(gb(n2 - n1 + c_1, c_1), gb(m - n2 + c_2, c_2))   # times [c; j]/(Q)_c * (Q)_kap (Q)_s = 1
                out = add(out, sh(term, E), (-1)**j)
    return out
def T_thm(l, s, kap):
    c1, c2, c3 = chis(l); chi = c1 + c2 + c3
    if (s + kap - chi) % 2 or s + kap - chi < 0: return {}
    M = (s + kap - chi)//2
    F = M*M + M*(c1 + c2 + 2*c3 - kap) + chi + c1*c2 + c1*c3 + c2*c3 - kap*chi + kap*(kap - 1)//2
    return sc(sh(P_l(c1, c2, M, kap), F), (-1)**s)
ok = True; okc = True; cnt = 0
for l in (1, 2, 3, 4):
    for s in range(0, 11):
        for kap in range(0, 13):
            a, b = T_rule(l, s, kap), T_thm(l, s, kap)
            ok &= a == b; cnt += 1
            if l == 1 and s <= 4 and kap <= 6 and a: okc &= T_rule(l, s, kap, bump=1) == b
report('1. Theorem 135 (v140): the terms of the rule = (-1)^s Q^F P^(l)/((Q)_kap (Q)_s), %d cases (l <= 4, s <= 10, kappa <= 12)' % cnt, ok)
report('1 control: with n1 added to e0 it fails', not okc)

# ---------- 2. the two forms of P
report('2. P_{M,kappa}: the (a, d) form of v137 = P^(1) of Theorem 135, M, kappa <= 12',
       all(P_ad(M, kap) == P_l(0, 0, M, kap) for M in range(0, 13) for kap in range(0, 13)))

# ---------- 3. Theorem 131
def K(i, m): return P_ad(i + m, 2*i) if i + m >= 0 else {}
def Lf(i, m): return P_ad(i + m, 2*i, top=1) if i + m >= 0 else {}
def J(i, m): return add(K(i, m), Lf(i, m), -1)
Q1 = {1: 1}
ok = True
for i in range(-2, 7):
    for m in range(0, 7):
        if i != -1 and m == 0: ok &= K(i, 1) == add(K(i, 0), J(i, 0), -1)                                   # (A)
        if m == 0: ok &= J(i, 1) == add(mul({0: 1, 1: 1}, J(i, 0)), sh(K(i, 0), 2), -1)                       # (B)
        if i >= -m:
            ok &= K(i, m + 2) == add(add(mul({0: 1, 1: 1}, K(i, m + 1)), mul(sh({0: 1, 2*m + 1: -1}, 1), K(i, m)), -1), sh(J(i, m), 2*m + 2), -1)   # (a)
        ok &= J(i, m + 2) == add(add(mul({0: 1, 1: 1}, J(i, m + 1)), mul(sh({0: 1, 2*m + 2: -1}, 1), J(i, m)), -1), sh(K(i, m + 1), 2*m + 4), -1)  # (b)
report('3a. Theorem 131 (a): (A), (B), (a), (b), -2 <= i <= 6, m <= 6, in their stated ranges', ok)
co = {0: (ONE, {}, {}, ONE), 1: (ONE, {0: -1}, {2: -1}, {0: 1, 1: 1})}
for m in range(0, 8):
    a0, b0, c0, e0 = co[m]; a1, b1, c1, e1 = co[m + 1]
    def nxt(x0, x1, y0, y1):
        xx = add(add(mul({0: 1, 1: 1}, x1), mul(sh({0: 1, 2*m + 1: -1}, 1), x0), -1), sh(y0, 2*m + 2), -1)
        yy = add(add(mul({0: 1, 1: 1}, y1), mul(sh({0: 1, 2*m + 2: -1}, 1), y0), -1), sh(x1, 2*m + 4), -1)
        return xx, yy
    an, cn = nxt(a0, a1, c0, c1); bn, en = nxt(b0, b1, e0, e1)
    co[m + 2] = (an, bn, cn, en)
ok = True; okr = True
for m in range(0, 8):
    a, b, c, e = co[m]
    Cm, Dm = K(0, m), K(1, m)
    okr &= a == Cm and b == add(Cm, Dm, -1)
    for i in range(0, 7):
        ok &= K(i, m) == add(mul(a, K(i, 0)), mul(b, J(i, 0))) and J(i, m) == add(mul(c, K(i, 0)), mul(e, J(i, 0)))
okv = all(J(i, 0) == sc(add(K(i, 1), K(i, 0), -1), -1) for i in range(0, 7))
report('3b. Theorem 131 (b): K = a K(.,0) + b J(.,0), J = c K(.,0) + e J(.,0), m <= 7, i <= 6', ok)
report('3c. Theorem 131 (c): a_m = C_m, b_m = C_m - D_m, J(i,0) = -v_i', okr and okv)
report('3d. Theorem 131 (d): K(i,m)(Q) = K(m,i)(1/Q), i, m <= 6', all(K(i, m) == inv_Q(K(m, i)) for i in range(7) for m in range(7)))
report('3e. Theorem 131 (e): K(i,2) = (1+Q+Q^2) K(i,1) - Q K(i,0), i <= 8',
       all(K(i, 2) == add(mul({0: 1, 1: 1, 2: 1}, K(i, 1)), sh(K(i, 0), 1), -1) for i in range(9)))
report('3e control: with Q^2 K(i,0) it fails', not all(K(i, 2) == add(mul({0: 1, 1: 1, 2: 1}, K(i, 1)), sh(K(i, 0), 2), -1) for i in range(9)))

# ---------- 4. Theorem 132
def Ko(i, m): return P_ad(i + m + 1, 2*i + 1) if i + m + 1 >= 0 else {}
def Lo(i, m): return P_ad(i + m + 1, 2*i + 1, top=1) if i + m + 1 >= 0 else {}
def Jo(i, m): return add(Ko(i, m), Lo(i, m), -1)
U = lambda i: Ko(i, 0); V = lambda i: Ko(i, 1)
ok = True
for i in range(-3, 7):
    for m in range(0, 6):
        if m == 0 and i not in (-1, -2):
            ok &= sh(Jo(i, 0), 1) == add(mul({0: 1, 1: 1, 2: -1}, Ko(i, 0)), Ko(i, 1), -1)
            ok &= sh(Jo(i, 1), 1) == add(mul({0: 1, 1: 1, 4: -1}, Ko(i, 0)), mul({0: 1, 2: 1}, Ko(i, 1)), -1)
        if i >= -m - 1:
            ok &= Ko(i, m + 2) == add(add(mul({0: 1, 1: 1}, Ko(i, m + 1)), mul(sh({0: 1, 2*m + 2: -1}, 1), Ko(i, m)), -1), sh(Jo(i, m), 2*m + 3), -1)
        ok &= Jo(i, m + 2) == add(add(mul({0: 1, 1: 1}, Jo(i, m + 1)), mul(sh({0: 1, 2*m + 3: -1}, 1), Jo(i, m)), -1), sh(Ko(i, m + 1), 2*m + 5), -1)
report('4a. Theorem 132 (a): (A deg), (B deg), (a deg), (b deg) in their stated ranges, i <= 6, m <= 5', ok)
co = {0: (ONE, {}, {0: 1, 1: 1, 2: -1}, {0: -1}), 1: ({}, ONE, {0: 1, 1: 1, 4: -1}, {0: -1, 2: -1})}
for m in range(0, 7):
    A0, B0, c0, e0 = co[m]; A1, B1, c1, e1 = co[m + 1]
    def nxt(x0, x1, y0, y1):
        xx = add(add(mul({0: 1, 1: 1}, x1), mul(sh({0: 1, 2*m + 2: -1}, 1), x0), -1), sh(y0, 2*m + 2), -1)
        yy = add(add(mul({0: 1, 1: 1}, y1), mul(sh({0: 1, 2*m + 3: -1}, 1), y0), -1), sh(x1, 2*m + 6), -1)
        return xx, yy
    An, cn = nxt(A0, A1, c0, c1); Bn, en = nxt(B0, B1, e0, e1)
    co[m + 2] = (An, Bn, cn, en)
ok = all(Ko(i, m) == add(mul(co[m][0], U(i)), mul(co[m][1], V(i))) and sh(Jo(i, m), 1) == add(mul(co[m][2], U(i)), mul(co[m][3], V(i)))
         for m in range(0, 7) for i in range(0, 7))
report('4b. Theorem 132 (b): K deg = A U + B V, Q J deg = c U + e V, m <= 6, i <= 6', ok)
report('4c. Theorem 132 (c): U0 = 1, V0 = 1 + Q, U1 = 1 + 1/Q, V1 = Q + 3 + 1/Q',
       U(0) == ONE and V(0) == {0: 1, 1: 1} and U(1) == {0: 1, -1: 1} and V(1) == {1: 1, 0: 3, -1: 1})
report('4d. Theorem 132 (d): K deg(i,m)(Q) = K deg(m,i)(1/Q), i, m <= 6', all(Ko(i, m) == inv_Q(Ko(m, i)) for i in range(7) for m in range(7)))

# ---------- 5. Theorem 133
def P10(M, kap): return P_l(1, 0, M, kap)
ok = True
for i in range(-2, 7):
    for m in range(0, 7):
        if i + m >= 0:
            ok &= P10(i + m, 2*i) == sh(add(J(i, m), J(i, m + 1), -1), i - m - 2)
            ok &= P10(i + m, 2*i + 1) == sh(add(Jo(i, m - 1), Jo(i, m), -1), i - m - 1)
report('5a. Theorem 133 (a): (E), (O) for -2 <= i <= 6, m <= 6 (i + m >= 0)', ok)
def det2(a, b, c, d): return add(mul(a, d), mul(b, c), -1)
report('5b. Theorem 133 (c): the minors at i, m in {0, 1} are Q^2 (even) and 1 (odd)',
       det2(P10(0, 0), P10(1, 0), P10(1, 2), P10(2, 2)) == {2: 1} and det2(P10(0, 1), P10(1, 1), P10(1, 3), P10(2, 3)) == ONE)

# ---------- 6. Theorem 134
ok = True
for M in range(0, 13):
    for kap in range(0, 13):
        lhs = P_l(1, 1, M - 2, kap)
        rhs = sh(add(sh(add(P10(M, kap), P10(M - 1, kap), -1), -M), P_l(0, 0, M, kap), -1), kap - 1)
        ok &= lhs == rhs
report('6. Theorem 134 (a): P^(1,1)_{M-2,kappa} = Q^(kappa-1)[Q^-M (P^(1,0)_M - P^(1,0)_{M-1}) - P^(0,0)_M], M, kappa <= 12', ok)
print('ALL OK' if ok_all else 'SOME FAILED')
