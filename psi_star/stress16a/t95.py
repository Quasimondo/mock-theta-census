"""Round 16a, block 4: Theorems 95, 96 (v92) as exact identities of series in Q (own code, ser.py), and Lemma P69.

M = (Q)_inf sum_{a,b>=1} Q^{ab}/(Q)_{a+b-1} = sum_{a,b} Q^{ab} (Q^{a+b};Q)_inf, D = sum_a Q^{a^2} (Q^{2a};Q)_inf,
h_j = (-1)^j Q^{-j(j+1)/2}/(Q)_j, H_k = sum_{j<=k} h_j, Phi_L = sum_{n<=L} Q^{-n(n+1)} (Q)_n.
 95 (i)   M = sum_n Q^{-n(n+1)} [(Q)_n - (Q)_inf sum_{N<=n} Q^{(n+1)N}/(Q)_N]     (exact to Q^100; the brackets cancel
          to O(Q^{(n+1)^2}), so the inner series must be carried to Q^{100 + n(n+1)})
 95 (ii)  M = sum_{m>=1} w_m Phi_{m-1}, w_m = (Q)_inf Q^{m^2}/(Q)_m^2; sum_{m>=0} w_m = 1        (to Q^300)
 95 (iii) M = sum_j h_j D_j, D_j = sum_{A,B>j} Q^{AB}                                         (to Q^300)
 95 (iv)  M = sum_A Q^{A^2}(1+Q^A)/(1-Q^A) H_{A-1}; D = sum_A Q^{A^2} H_{A-1};
          C(1) = -sum_A Q^{A^2} H_{A-1}/(1-Q^A) = -(M + D)/2                                   (to Q^300)
 95 (v)   M = (Q)_inf^{-1} sum_{m>=1} Q^{m^2} J_m/(Q)_m, J_m = sum_{k<m} (-1)^k (2k+1) Q^{-k(k+1)/2}   (to Q^300)
 96 (a)   c_k = [x^k] F: c_{-k} = c_k, c_0 = D, sum_k c_k = M
 96 (b)   coefficientwise: Q^k c_k = Q c_{k-2} + Q (Q)_inf [ [k<=1]/(Q)_{1-k} - [k>=1] Q^{k-1}/(Q)_{k-1} ], |k| <= 25
 96 (c)   [x^k] Ft = sum_n (-1)^n Q^{n(n-1)/2} c_{k+n}/(Q)_inf equals f_k (k >= 0) and -f_{-k-1} (k < 0),
          f_k = (-1)^k Q^{-k(k+1)/2} sum_{m>k} Q^{m^2} (Q^{m+1};Q)_inf; the relation Ft(xQ) + x Ft(x) = (Q)[(1/x;Q) - (xQ;Q)]
 96 (d)   Ft(Q^i) = (-1)^i Q^{i(i-1)/2} (Q)_inf^2 H_{i-1}, i = 1..6; M = (Q)_inf^{-2} sum_k (2k+1) f_k
 P69      the involutions R1, R2 symbolically (sympy) and on all lattice points |n|, |nu| <= 60
ctrl      (ii) with w_m Phi_m in place of w_m Phi_{m-1}; (iv) with H_A for H_{A-1}
"""
import time
from ser import add, neg, scal, shift, mul, zero_upto, inv_poch, poch, mono, norm, first_nonzero

T0 = time.time()
N = 301   # exponents < N, i.e. to Q^300


def pinf_from(N):
    """list PQ[m] = (Q^m;Q)_inf for m = 1..N (PQ[m] = 1 for m >= N)"""
    PQ = {1: poch('inf', N)}
    c = list(PQ[1][1])
    for m in range(1, N):
        c = list(c)
        for i in range(m, N):
            c[i] += c[i - m]
        PQ[m + 1] = (0, c)
    return PQ


def eq(a, b, N):
    return zero_upto(add(a, neg(b), N), N)


def M_ref(N, PQ):
    M = (0, [])
    for n in range(2, N + 1):
        cn = [0] * N
        for a in range(1, n):
            e = a * (n - a)
            if e < N:
                cn[e] += 1
        M = add(M, mul((0, cn), PQ[n] if n < N else mono(0), N), N)
    return M


def D_ref(N, PQ):
    D = (0, [])
    a = 1
    while a * a < N:
        D = add(D, shift(PQ[2 * a] if 2 * a < N else mono(0), a * a, N), N)
        a += 1
    return D


def hj(j, N):
    """h_j to exponent < N"""
    s = j * (j + 1) // 2
    ip = inv_poch(j, N + s)
    return ((-s), [(-1) ** j * v for v in ip[1]])


def part_i(N1, PQ1):
    tot = (0, [])
    n = 0
    while n + 1 < N1:
        L = N1 + n * (n + 1)
        # (Q)_n polynomial
        pn = poch(n, L)
        # sum_{N<=n} Q^{(n+1)N}/(Q)_N, built incrementally
        c = [0] * L; c[0] = 1
        S = [0] * L
        for Nn in range(0, n + 1):
            if Nn:
                for i in range(Nn, L):
                    c[i] += c[i - Nn]
            sh = (n + 1) * Nn
            for i in range(0, L - sh):
                S[i + sh] += c[i]
        A = mul(poch('inf', L), (0, S), L)
        br = add(pn, neg(A), L)
        fz = first_nonzero(br)
        assert fz is None or fz >= (n + 1) ** 2, (n, fz)
        tot = add(tot, norm(shift(br, -n * (n + 1), L), N1), N1)
        n += 1
    return tot


def main():
    print("== 16a.4 Theorems 95, 96 (v92), exact series; Lemma P69 ==")
    PQ = pinf_from(N)
    Qinf = PQ[1]
    M = M_ref(N, PQ); D = D_ref(N, PQ)
    print("M = %s ...;  D = %s ...   [%.0f s]" % (M[1][:12], D[1][:12], time.time() - T0))
    # (i)
    N1 = 101
    PQ1 = None
    t = part_i(N1, PQ1)
    print("95 (i)   to Q^100: %s   (each bracket checked O(Q^{(n+1)^2}))   [%.0f s]" % (eq(t, M, N1), time.time() - T0))
    # (ii)
    S2 = (0, []); S2c = (0, []); W = (0, [])
    Phi = (0, [])
    for m in range(0, N):
        # Phi_{m-1}
        wm = shift(mul(Qinf, mul(inv_poch(m, N), inv_poch(m, N), N), N), m * m, N)
        W = add(W, wm, N)
        if m >= 1:
            # Phi_{m-1} needed to exponents < N - m^2 ... but it carries negative powers; keep all (finite polynomial)
            bigN = N + m * m
            S2 = add(S2, mul(shift(mul(Qinf, mul(inv_poch(m, N), inv_poch(m, N), N), N), m * m, bigN), Phi, N), N)
        newPhi = shift(poch(m, m * (m + 1) // 2 + 1), -m * (m + 1), 10 ** 9)
        Phi = add(Phi, newPhi, 10 ** 9)
        if m >= 1:
            S2c = add(S2c, mul(shift(mul(Qinf, mul(inv_poch(m, N), inv_poch(m, N), N), N), m * m, N + m * m), Phi, N), N)
        if m * m - m * (m + 1) > N and m > 2:
            pass
    print("95 (ii)  sum w_m = 1: %s;  M = sum w_m Phi_{m-1}: %s;  control (Phi_m): %s   [%.0f s]" % (
        eq(W, mono(0), N), eq(S2, M, N), eq(S2c, M, N), time.time() - T0))
    # (iii)
    S3 = (0, [])
    j = 0
    while (j + 1) ** 2 - j * (j + 1) // 2 < N:
        NJ = N + j * (j + 1) // 2          # h_j carries Q^{-j(j+1)/2}: D_j is needed to that much more
        Dj = [0] * NJ
        for A in range(j + 1, NJ):
            for B in range(j + 1, NJ):
                if A * B >= NJ:
                    break
                Dj[A * B] += 1
        S3 = add(S3, mul(hj(j, N), (0, Dj), N), N)
        j += 1
    print("95 (iii) M = sum h_j D_j: %s (j <= %d)   [%.0f s]" % (eq(S3, M, N), j - 1, time.time() - T0))
    # (iv)
    S4 = (0, []); S4D = (0, []); S4C = (0, []); S4c = (0, [])
    H = (0, [])
    A = 1
    hprev = None
    while A * A - A * (A - 1) // 2 < N + 5:
        H = add(H, hj(A - 1, N + A * A), N + A * A)       # H_{A-1}
        Hn = add(H, hj(A, N + A * A), N + A * A)            # H_A (control)
        geo = [0] * N
        for i in range(0, N, A):
            geo[i] = 1                                       # 1/(1 - Q^A)
        lam = add((0, geo), shift((0, geo), A, N), N)         # (1 + Q^A)/(1 - Q^A)
        base = shift(H, A * A, N)
        S4 = add(S4, mul(lam, base, N), N)
        S4D = add(S4D, base, N)
        S4C = add(S4C, neg(mul((0, geo), base, N)), N)
        S4c = add(S4c, mul(lam, shift(Hn, A * A, N), N), N)
        A += 1
    C1 = scal(add(M, D, N), -1)
    print("95 (iv)  M Lambert: %s;  D: %s;  2 C(1) = -(M + D): %s;  control H_A: %s   [%.0f s]" % (
        eq(S4, M, N), eq(S4D, D, N), eq(scal(S4C, 2), C1, N), eq(S4c, M, N), time.time() - T0))
    # (v)
    S5 = (0, [])
    Jm = (0, [])
    m = 1
    while m * m - (m - 1) * m // 2 < N + 5:
        k = m - 1
        Jm = add(Jm, mono(-k * (k + 1) // 2, (-1) ** k * (2 * k + 1)), 10 ** 9)
        S5 = add(S5, mul(shift(Jm, m * m, N + m * m), inv_poch(m, N), N), N)
        m += 1
    S5 = mul(S5, inv_poch('inf', N), N)
    print("95 (v)   M = (Q)^-1 sum Q^{m^2} J_m/(Q)_m: %s   [%.0f s]" % (eq(S5, M, N), time.time() - T0))

    # Theorem 96 (internal precision NC: negative shifts up to 6*41 occur)
    N0 = N
    NC = N + 260
    PQ = pinf_from(NC)
    Qinf = PQ[1]
    K = 40
    c = {}
    for k in range(-NC - 2, NC + 3):
        ck = [0] * NC
        s = (0, [])
        for b in range(1, N0):
            a = b + k
            if a < 1:
                continue
            if a * b >= NC:
                break
            s = add(s, shift(PQ[a + b] if a + b < NC else mono(0), a * b, NC), NC)
        c[k] = s
    sym = all(eq(c[k], c[-k], N0) for k in range(1, N0))
    tot = (0, [])
    for k in c:
        tot = add(tot, c[k], NC)
    print("96 (a)   c_-k = c_k (k<=300): %s;  c_0 = D: %s;  sum_k c_k = M: %s" % (sym, eq(c[0], D, N0), eq(tot, M, N0)))
    okb = True
    for k in range(-25, 26):
        lhs = shift(c[k], k, NC)
        rhs = shift(c[k - 2], 1, NC)
        br = (0, [])
        if k <= 1:
            br = add(br, inv_poch(1 - k, NC), NC)
        if k >= 1:
            br = add(br, neg(shift(inv_poch(k - 1, NC), k - 1, NC)), NC)
        rhs = add(rhs, shift(mul(Qinf, br, NC), 1, NC), NC)
        okb = okb and eq(lhs, rhs, N0)
    print("96 (b)   functional equation, coefficients |k| <= 25: %s" % okb)
    iQ = inv_poch('inf', NC)

    def f(k):
        s = (0, [])
        m = k + 1
        while m * m - k * (k + 1) // 2 < NC:
            s = add(s, shift(PQ[m + 1] if m + 1 < NC else mono(0), m * m, NC + k * (k + 1) // 2), NC + k * (k + 1) // 2)
            m += 1
        return scal(shift(s, -k * (k + 1) // 2, NC), (-1) ** k)

    fk = {k: f(k) for k in range(0, 40)}
    okc = True
    Ft = {}
    for k in range(-15, 16):
        s = (0, [])
        for n in range(-K, K + 1):
            if k + n not in c:
                continue
            e = n * (n - 1) // 2
            if e >= NC:
                continue
            s = add(s, scal(shift(c[k + n], e, NC), -1 if n % 2 else 1), NC)
        Ft[k] = mul(s, iQ, NC)
        target = fk[k] if k >= 0 else neg(fk[-k - 1])
        okc = okc and eq(Ft[k], target, N0)
    # relation: Q^k Ft_k + Ft_{k-1} = (Q)_inf [ [x^k](1/x;Q) - [x^k](xQ;Q) ]
    okr = True
    for k in range(-14, 16):
        lhs = add(shift(Ft[k], k, NC), Ft[k - 1], NC)
        br = (0, [])
        if k <= 0:
            i = -k
            br = add(br, scal(shift(inv_poch(i, NC), i * (i - 1) // 2, NC), (-1) ** i), NC)
        if k >= 0:
            i = k
            br = add(br, neg(scal(shift(inv_poch(i, NC), i * (i + 1) // 2, NC), (-1) ** i)), NC)
        okr = okr and eq(lhs, mul(Qinf, br, NC), N0)
    print("96 (c)   Ft_k = f_k, -f_(-k-1) for |k| <= 15: %s;  relation: %s" % (okc, okr))
    Q2 = mul(Qinf, Qinf, NC)
    okd = []
    for i in range(1, 7):
        s = (0, [])
        for k in range(0, 40):
            s = add(s, add(shift(fk[k], i * k, NC), neg(shift(fk[k], -i * (k + 1), NC)), NC), NC)
        Hm = (0, [])
        for jj in range(0, i):
            Hm = add(Hm, hj(jj, NC + 40), NC + 40)
        target = scal(mul(Q2, shift(Hm, i * (i - 1) // 2, NC + 40), NC), (-1) ** i)
        okd.append(eq(s, target, N0))
    s = (0, [])
    for k in range(0, 40):
        s = add(s, scal(fk[k], 2 * k + 1), NC)
    s = mul(s, mul(iQ, iQ, NC), NC)
    print("96 (d)   Ft(Q^i) i=1..6: %s;  M = (Q)^-2 sum (2k+1) f_k: %s   [%.0f s]" % (okd, eq(s, M, N0), time.time() - T0))

    # Lemma P69
    import sympy as sp
    n, v = sp.symbols('n nu', integer=True)
    R1 = (-4 * n - 3 * v - 2, 5 * n + 4 * v + 2)
    R2 = (-4 * n + 3 * v - 1, -5 * n + 4 * v - 1)
    X = lambda p: 10 * p[0] + 3
    Y = lambda p: 6 * p[1] + 1
    sym_ok = []
    for R, MX in ((R1, (-4, -5, 3, 4)), (R2, (-4, 5, -3, 4))):
        RR = tuple(sp.expand(e.subs({n: R[0], v: R[1]}, simultaneous=True)) for e in R)
        inv = RR == (n, v)
        XY = (sp.expand(X(R) - (MX[0] * X((n, v)) + MX[1] * Y((n, v)))) == 0,
              sp.expand(Y(R) - (MX[2] * X((n, v)) + MX[3] * Y((n, v)))) == 0)
        form = sp.expand(3 * X(R) ** 2 - 5 * Y(R) ** 2 - 3 * X((n, v)) ** 2 + 5 * Y((n, v)) ** 2) == 0
        par = sp.expand(R[0] + R[1] - n - v)
        sym_ok.append((inv, XY, form, par))
    print("P69 sympy: R1: involution %s, (X,Y) map %s, form %s, n'+nu'-(n+nu) = %s" % sym_ok[0])
    print("           R2: involution %s, (X,Y) map %s, form %s, n'+nu'-(n+nu) = %s (even: %s)" % (
        *sym_ok[1], sp.simplify(sym_ok[1][3] % 2) if False else all(((sym_ok[1][3]).subs({n: a, v: b})) % 2 == 0
                                                                        for a in range(-5, 6) for b in range(-5, 6))))
    bad = 0; fixed_ok = True; cone_ok = True; sign_ok = True; expo_ok = True
    for a in range(-60, 61):
        for b in range(-60, 61):
            Xv, Yv = 10 * a + 3, 6 * b + 1
            ex = lambda p: sp.Rational(3 * p[1] ** 2 + p[1], 2) - sp.Rational(5 * p[0] ** 2 + 3 * p[0], 2)
            for R in ((-4 * a - 3 * b - 2, 5 * a + 4 * b + 2), (-4 * a + 3 * b - 1, -5 * a + 4 * b - 1)):
                Xr, Yr = 10 * R[0] + 3, 6 * R[1] + 1
                if (3 * b * b + b - 5 * a * a - 3 * a) != (3 * R[1] ** 2 + R[1] - 5 * R[0] ** 2 - 3 * R[0]):
                    expo_ok = False
                if (a + b - R[0] - R[1]) % 2:
                    bad += 1
                if 5 * Yv * Yv > 3 * Xv * Xv:
                    if (Yr > 0) != (Yv > 0):
                        sign_ok = False
                    if abs(Xv) < abs(Yv) and not abs(Xr) > abs(Yr):
                        cone_ok = False
            if Xv == -Yv and (-4 * a - 3 * b - 2, 5 * a + 4 * b + 2) != (a, b):
                fixed_ok = False
            if Xv == Yv and (-4 * a + 3 * b - 1, -5 * a + 4 * b - 1) != (a, b):
                fixed_ok = False
    print("P69 lattice |n|,|nu| <= 60: exponent preserved %s, parity changes %d, fixed lines %s, sign of Y %s, open cone -> complement %s" % (
        expo_ok, bad, fixed_ok, sign_ok, cone_ok))
    print("[%.0f s]" % (time.time() - T0))


if __name__ == "__main__":
    main()
