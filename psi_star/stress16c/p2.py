"""Round 16c, block 2 (Priority 2): Theorem 129 (v134), Lemma P82 (v104), Theorem 130 (v135), v142 §6. Exact.

Own code: Laurent polynomials and truncated series (my round 13d lp.py, round 15d m15.trunc/mul/invpoch), the
sequences of Theorems 131 (b), 132 (b) (my round 13d t133.seqs131/seqs132, from their recurrences).
 129  eta_0 = 1, eta_{2j} = (-1)^j Q^{j(3j-1)} (1 + Q^{2j}), eta_{2j+1} = 0; (L g)_n = Q^{n^2+n} T_n - Q^{n^2-n} T_{n-1},
      T_n = sum_{k<=n} Q^{-k^2} g_k (Lemma P107); B_n(g) = sum_j g_j [2n; n-j].
      (i) the closed forms of eta', eta'' (n <= 60); (ii) B_n(eta) = (-Q;Q)_n, B_n(eta') = Q^n (-Q;Q)_n,
      B_n(eta'') = Q^{2n} (-Q;Q)_n (n <= 30); (iii) (Q)G_0 = Th1, (Q)G_1 = Th1 - Q Th5, (Q)G_2 = (1+Q)(Th1 - Q Th5) - Q Th3;
      (iv) the three products of modulus 14 for zeta_1, zeta_2, zeta_3 (from their definitions), to Q^500
 P82  a_k = Q^k e_k, b_k = Q^{k-1} D_k (y_{k+2} = y_{k+1} + Q^k y_k, e = (1, 0, ...), D = (0, 1, ...)); (E1), (E2), (O1), (O2)
      exactly for k <= 100
 130  the eight pairings to Q^300 (series in r = Q^{1/2} to r^600), control: N(1, 2) for N(1, 1) and N(2, 3) for N(2, 4)
 142  §6: the four recurrences of the weighted generating functions, coefficientwise in x (m <= 30), to Q^200, and the first-order
      relation (p(T) - x) C = -Q (p(T) - x) A - Q^2 x T A
"""
import sys, os, time, functools
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress15d", "stress13d", "stress14b", "stress13c"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
print = functools.partial(print, flush=True)
import flint
from lp import L, gb, ONE, ZERO
from m15 import trunc, mul, invpoch

P = flint.fmpz_poly
T0 = time.time()
q = L.mono(1)


def mono(k, c=1):
    return L.mono(k, c) if c != 1 else L.mono(k)


def poch_fin(a0, step, n, sign, N):
    """prod_{i<n} (1 - sign Q^{a0 + step i}) truncated mod Q^N"""
    r = ONE
    for i in range(n):
        k = a0 + step * i
        if k >= N:
            break
        r = trunc(r * (ONE - mono(k) * sign), N)
    return r


def inv_fin(s, a0, step, n, sign, N):
    """s / prod_{i<n} (1 - sign Q^{a0+step i}), a0 >= 1, as series mod Q^N"""
    e, c = s.coeffs() if not s.iszero() else (0, [])
    if s.iszero():
        return s
    # work with exponent offset e
    a = list(c) + [0] * max(0, N - e - len(c))
    a = a[:max(0, N - e)]
    i = 0
    while n == 'inf' or i < n:
        k = a0 + step * i
        if k >= N - e and k >= len(a):
            break
        for t in range(k, len(a)):
            a[t] += sign * a[t - k]
        i += 1
    return L(e, P(a)) if a else ZERO


def theta14(a, N):
    s = ZERO
    for j in range(-100, 101):
        ex = 7 * j * j + a * j
        if ex < N:
            s = s + mono(ex) * (-1) ** (j % 2)
    return s


def block_129(N=500):
    # eta, L
    M = 62
    eta = [ONE if n == 0 else (mono(j * (3 * j - 1)) * (-1) ** (j % 2) * (ONE + mono(2 * j)) if n % 2 == 0 else ZERO)
           for n in range(M) for j in [n // 2]]

    def Lmap(g):
        out = []; T = ZERO; Tprev = ZERO
        for n in range(M):
            Tprev = T
            T = T + g[n] * mono(-n * n)
            out.append(T * mono(n * n + n) - (Tprev * mono(n * n - n) if n else ZERO))
        return out
    e1 = Lmap(eta); e2 = Lmap(e1)
    ok_i = True
    for n in range(M):
        j = n // 2
        if n == 0:
            ok_i &= (e1[0] == ONE) and (e2[0] == ONE)
        elif n % 2 == 0:
            ok_i &= e1[n] == eta[n]
            ok_i &= e2[n] == (ONE + q * 2 - mono(2 * j + 1) - mono(1 - 2 * j)) * eta[n]
        else:
            cl = (mono(3 * j * j + 5 * j + 2) - mono(3 * j * j + j)) * (-1) ** (j % 2)
            ok_i &= e1[n] == cl
            ok_i &= e2[n] == (ONE + q) * cl
    ok_ii = True
    for n in range(0, 31):
        mq = ONE
        for i in range(1, n + 1):
            mq = mq * (ONE + mono(i))
        for g, sh in ((eta, 0), (e1, n), (e2, 2 * n)):
            B = ZERO
            for jj in range(0, n + 1):
                B = B + g[jj] * gb(2 * n, n - jj)
            ok_ii &= B == mq * mono(sh)
    # (iii) G_c = sum_n Q^{n^2 + c n} beta_n, beta_n = 1/((Q)_n (Q;Q^2)_n); times (Q)_inf
    Qinf = poch_fin(1, 1, N, 1, N)
    def G(c):
        s = ZERO; n = 0
        while n * n < N:
            t = inv_fin(inv_fin(mono(n * n + c * n), 1, 1, n, 1, N), 1, 2, n, 1, N)
            s = s + t; n += 1
        return trunc(s, N)
    G0, G1, G2 = G(0), G(1), G(2)
    Th1, Th3, Th5 = theta14(1, N), theta14(3, N), theta14(5, N)
    iii = [mul(Qinf, G0, N) == trunc(Th1, N), mul(Qinf, G1, N) == trunc(Th1 - q * Th5, N),
           mul(Qinf, G2, N) == trunc((ONE + q) * (Th1 - q * Th5) - q * Th3, N)]
    # (iv) zeta from their definitions
    z2 = G0
    z3 = ZERO; m = 0
    while m * m < N:
        z3 = z3 + inv_fin(poch_fin(1, 1, m, -1, N) * mono(m * m + 2 * m + 1), 1, 1, 2 * m + 1, 1, N); m += 1
    z1 = ZERO; n = 0
    while n * n < N:
        z1 = z1 + inv_fin(poch_fin(1, 1, n, -1, N) * mono(n * n + n), 1, 1, 2 * n + 1, 1, N); n += 1
    def prod14(a, b):
        r = poch_fin(a, 14, N, 1, N)
        r = trunc(r * poch_fin(b, 14, N, 1, N), N)
        return trunc(r * poch_fin(14, 14, N, 1, N), N)
    iv = [mul(Qinf, trunc(z2, N), N) == prod14(6, 8), mul(Qinf, trunc(z3, N), N) == trunc(q * prod14(2, 12), N),
          mul(Qinf, trunc(z1, N), N) == prod14(4, 10)]
    ctrl = mul(Qinf, trunc(z1, N), N) == prod14(6, 8)
    print("Theorem 129: (i) closed forms of eta', eta'' (n < %d): %s; (ii) the three Bailey pairs (n <= 30): %s;"
          " (iii) G_0, G_1, G_2 to Q^%d: %s; (iv) zeta_2, zeta_3, zeta_1 products: %s (control zeta_1 with the product of zeta_2: %s)   [%.0f s]" % (
              M, ok_i, ok_ii, N, iii, iv, ctrl, time.time() - T0))


def schur(K):
    e = [ONE, ZERO]; D = [ZERO, ONE]
    for k in range(0, K):
        e.append(e[k + 1] + mono(k) * e[k]); D.append(D[k + 1] + mono(k) * D[k])
    a = [mono(k) * e[k] for k in range(K + 2)]
    b = [mono(k - 1) * D[k] if k else ZERO for k in range(K + 2)]
    return a, b


def gbz(n, k):
    return gb(n, k) if 0 <= k <= n else ZERO


def block_p82(K=100):
    a, b = schur(K + 2)
    ok = [True] * 4
    for i in range(0, K // 2 + 1):
        def S(L_, sh, quad, lin, d1, d2):
            s = ZERO
            for j in range(-40, 41):
                t = gbz(L_, i - 5 * j - d1) - gbz(L_, i - 5 * j - d2)
                if not t.iszero():
                    s = s + t * mono(10 * j * j + lin * j)
            return s * mono(sh)
        if 2 * i <= K:
            ok[0] &= a[2 * i] == S(2 * i, i, 10, 2, 0, 1)
            ok[1] &= b[2 * i] == S(2 * i, i, 10, 6, 1, 2) or (i == 0 and b[0].iszero() and S(0, 0, 10, 6, 1, 2).iszero())
        if 2 * i + 1 <= K:
            ok[2] &= a[2 * i + 1] == S(2 * i + 1, i + 2, 10, 8, 1, 2)
            ok[3] &= b[2 * i + 1] == S(2 * i + 1, i, 10, 4, 0, 1)
    ctrl = all(a[2 * i] == (lambda i: sum((gbz(2 * i, i - 5 * j) - gbz(2 * i, i - 5 * j - 1)) * mono(10 * j * j + 3 * j)
                                       for j in range(-40, 41)) * mono(i))(i) for i in range(1, 12))
    print("Lemma P82: (E1), (E2), (O1), (O2) for kappa <= %d: %s; control (E1) with 10j^2 + 3j: %s   [%.0f s]" % (K, ok, ctrl, time.time() - T0))
    return a, b


def block_130(N=300):
    """series in r = Q^{1/2}: an L in the variable r; Q^k -> r^{2k}"""
    R = 2 * N
    a, b = schur(70)          # the sums need kappa <= 2i + 1 with i^2 - 4i < 2N, i <= 27
    def toR(x):          # polynomial in Q -> in r
        if x.iszero():
            return x
        e, c = x.coeffs()
        cc = [0] * (2 * len(c) - 1)
        for i, v in enumerate(c):
            cc[2 * i] = v
        return L(2 * e, P(cc))
    def rq(k):
        return mono(2 * k)
    def pochR(a0, step, n, sign):   # prod (1 - sign r^{a0 + step i})
        return poch_fin(a0, step, n, sign, R)
    def invR(s, a0, step, n, sign):
        return inv_fin(s, a0, step, n, sign, R)
    def U(x):
        s = ZERO; i = 0
        while i * i - 2 * i < R + 10:
            t = toR(x[2 * i]) * pochR(1, 2, i, -1) * mono(i * i - 2 * i)
            s = s + invR(trunc(t, R + 10), 2, 2, 2 * i, 1); i += 1
        return trunc(s, R)
    def Uo(x):
        s = ZERO; i = 0
        while i * (i - 1) < R + 10:
            t = toR(x[2 * i + 1]) * pochR(2, 2, i, -1) * mono(i * (i - 1))
            s = s + invR(trunc(t, R + 10), 2, 2, 2 * i + 1, 1); i += 1
        return trunc(s, R)
    def V(x):
        s = ZERO; i = 0
        while i * i - 4 * i < R + 10:
            t = toR(x[2 * i + 1]) * pochR(1, 2, i, -1) * mono(i * i - 4 * i)
            s = s + invR(trunc(t, R + 10), 2, 2, 2 * i, 1); i += 1
        return trunc(s, R)
    def Vo(x):
        s = ZERO; i = 1
        while i * i - 5 * i < R + 10:
            t = toR(x[2 * i]) * pochR(2, 2, i - 1, -1) * mono(i * i - 5 * i)
            s = s + invR(trunc(t, R + 10), 2, 2, 2 * i - 1, 1); i += 1
        return trunc(s, R)
    def Nrs(rho, sig):
        s = ZERO
        for n in range(-60, 61):
            e1 = 45 * n * n + (9 * rho - 5 * sig) * n
            e2 = 45 * n * n + (9 * rho + 5 * sig) * n + rho * sig
            if e1 < R:
                s = s + mono(e1)
            if e2 < R:
                s = s - mono(e2)
        return s
    # Pi_r = (-r;Q)/(Q), Pi_Q = (-Q;Q)/(Q), in r
    Qinf_inv = invR(ONE, 2, 2, 'inf', 1)
    Pr = trunc(pochR(1, 2, R, -1) * Qinf_inv, R)
    PQ = trunc(pochR(2, 2, R, -1) * Qinf_inv, R)
    def rhs(Pi, sh, rho, sig):
        return trunc(Pi * Nrs(rho, sig) * mono(sh), R)
    res = [U(a) == rhs(Pr, 0, 1, 1), U(b) == rhs(Pr, 1, 3, 1), Uo(a) == rhs(PQ, 6, 4, 1), Uo(b) == rhs(PQ, 0, 2, 1),
           V(a) == rhs(Pr, 3, 4, 4), V(b) == rhs(Pr, 0, 2, 4), Vo(a) == rhs(PQ, 0, 1, 4), trunc(Vo(b), R - 2) == trunc(rhs(PQ, -2, 3, 4), R - 2)]
    ctrl = [U(a) == rhs(Pr, 0, 1, 2), V(b) == rhs(Pr, 0, 2, 3)]
    print("Theorem 130: the eight pairings U[a], U[b], U°[a], U°[b], V[a], V[b], V°[a], V°[b] to Q^%d: %s;"
          " controls (wrong N): %s   [%.0f s]" % (N, res, ctrl, time.time() - T0))


def block_142(N=200, M=30):
    from t133 import seqs131, seqs132
    a, b, c, e = seqs131(M + 3)
    A, B, co, eo = seqs132(M + 3)
    om = [trunc(inv_fin(mono(m * m), 1, 1, 2 * m, 1, N + 4 * M * M), N + 4 * M * M) for m in range(M + 1)]
    omo = [trunc(inv_fin(mono(m * m + m), 1, 1, 2 * m + 1, 1, N + 4 * M * M), N + 4 * M * M) for m in range(M + 1)]
    def p(m):   # p(Q^{2m})
        return mono(1 - 2 * m) - (ONE + q) + mono(2 * m)
    def po(m):
        return mono(-2 * m) - (ONE + q) + mono(2 * m + 1)
    def r(m):
        return p(m) * p(m - 1)
    def ro(m):
        return po(m) * po(m - 1)
    def coeff(seq, w, m):
        return w[m] * seq[m] if 0 <= m <= M else ZERO
    ctrlA = True
    okA = okC = okAo = okCo = okB = okE = okBo = okEo = okF = True
    for m in range(0, M + 1):
        for (X, Y, w, rr, pp, sh1, sh2, tag) in ((a, c, om, r, p, 0, 0, "A"), (b, e, om, r, p, 0, 0, "B")):
            Am = lambda k: coeff(X, w, k); Cm = lambda k: coeff(Y, w, k)
            lhs = rr(m) * Am(m)
            rhs = (ONE + q) * p(m - 1) * Am(m - 1) - q * Am(m - 2) + mono(2) * mono(2 * (m - 2)) * (Am(m - 2) - Cm(m - 2))
            lhs2 = rr(m) * Cm(m)
            rhs2 = (ONE + q) * p(m - 1) * Cm(m - 1) - q * Cm(m - 2) + mono(3) * mono(2 * (m - 2)) * Cm(m - 2) \
                - mono(2) * mono(2 * (m - 1)) * p(m - 1) * Am(m - 1)
            g1 = trunc(lhs - rhs, N).iszero(); g2 = trunc(lhs2 - rhs2, N).iszero()
            if tag == "A" and m >= 2:
                rc = (ONE + q) * p(m - 1) * Am(m - 1) - q * Am(m - 2) + mono(3) * mono(2 * (m - 2)) * (Am(m - 2) - Cm(m - 2))
                ctrlA &= trunc(lhs - rc, N).iszero()
            if tag == "A":
                okA &= g1; okC &= g2
                # first order relation: (p(T) - x) C = -Q (p(T) - x) A - Q^2 x T A
                lf = p(m) * Cm(m) - Cm(m - 1)
                rf = -q * (p(m) * Am(m) - Am(m - 1)) - mono(2) * mono(2 * (m - 1)) * Am(m - 1)
                okF &= trunc(lf - rf, N).iszero()
            else:
                okB &= g1; okE &= g2
        for (X, Y, tag) in ((A, co, "A"), (B, eo, "B")):
            Am = lambda k: coeff(X, omo, k); Cm = lambda k: coeff(Y, omo, k)
            lhs = ro(m) * Am(m)
            rhs = (ONE + q) * po(m - 1) * Am(m - 1) - q * Am(m - 2) + mono(3) * mono(2 * (m - 2)) * Am(m - 2) \
                - mono(2) * mono(2 * (m - 2)) * Cm(m - 2)
            lhs2 = ro(m) * Cm(m)
            rhs2 = (ONE + q) * po(m - 1) * Cm(m - 1) - q * Cm(m - 2) + mono(4) * mono(2 * (m - 2)) * Cm(m - 2) \
                - mono(4) * mono(2 * (m - 1)) * po(m - 1) * Am(m - 1)
            g1 = trunc(lhs - rhs, N).iszero(); g2 = trunc(lhs2 - rhs2, N).iszero()
            if tag == "A":
                okAo &= g1; okCo &= g2
            else:
                okBo &= g1; okEo &= g2
    print("v142 §6: recurrences for (A, C), (B, E), (A°, C°), (B°, E°), coefficients x^m, m <= %d, to Q^%d: %s;"
          " first-order relation: %s; control (Q^3 for Q^2 in the first): %s   [%.0f s]" % (M, N, [okA, okC, okB, okE, okAo, okCo, okBo, okEo], okF, ctrlA, time.time() - T0))


if __name__ == "__main__":
    sel = sys.argv[1:] or ["129", "p82", "130", "142"]
    print("== 16c.2 Priority 2: Theorems 129, 130, Lemma P82, v142 §6 ==")
    for s in sel:
        dict(**{"129": block_129, "p82": block_p82, "130": block_130, "142": block_142})[s]()
