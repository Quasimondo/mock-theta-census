#!/usr/bin/env python3
"""Addendum v76: the weighted sums on the two lattices (Proposition U of v73 and (I1) of v60 among q-series).

  python3 lattice.py [a b c] [ORDER]

 a  exact Laurent series with integer coefficients (no library):
    the integer lattice (base q):  nu_i, Upsilon_i for -6 <= i <= 8 against Theorem 72; Proposition U in the form of v73;
    the half-integer lattice (base t, q = t^2):  N_I, Theta_I for -6 <= I <= 8 against Theorem 73; (P), (I1) in the form of v59.
 b  numerics (mpmath): Lemma P45 (the two theta quotients, also outside the annulus), the generating functions of Theorem 72 (b)
    and Theorem 73 (b) summed from the definitions.
 c  numerics: the generating function of the sums with the signed weights alpha (Remark 3).
"""
import sys

# ----------------------------------------------------------------------------- exact Laurent series: dict {exponent: integer}
def invp(j, base, M):
    """coefficients of 1/(x^base; x^base)_j up to x^M (list)"""
    c = [0]*(M + 1); c[0] = 1
    for s in range(1, j + 1):
        st = s*base
        for e in range(st, M + 1): c[e] += c[e - st]
    return c

def addterm(acc, e0, sign, w, plist, N):
    """acc += sign * x^e0 * w(x) * plist(x), truncated at x^N; w is a dict (may have negative exponents)"""
    for ew, vw in w.items():
        top = N - e0 - ew
        if top < 0: continue
        for k in range(min(top, len(plist) - 1) + 1):
            if plist[k]:
                e = e0 + ew + k
                acc[e] = acc.get(e, 0) + sign*vw*plist[k]

def clean(a, N): return {e: v for e, v in a.items() if v and e <= N}

def mulprod(a, prod, N):
    r = {}
    for e, v in a.items():
        for k, pk in enumerate(prod):
            if pk and e + k <= N: r[e + k] = r.get(e + k, 0) + v*pk
    return clean(r, N)

def polymul(a, b, M):
    r = [0]*(M + 1)
    for i, ai in enumerate(a):
        if ai:
            for k in range(min(M - i, len(b) - 1) + 1):
                if b[k]: r[i + k] += ai*b[k]
    return r

def qpoch(a, step, M, sign=-1):
    """(sign = -1): prod_{n>=0} (1 - x^(a + n step));  (sign = +1): prod (1 + x^(a + n step)); list up to x^M"""
    c = [0]*(M + 1); c[0] = 1
    e = a
    while e <= M:
        for k in range(M, e - 1, -1): c[k] += sign*c[k - e]
        e += step
    return c

def part_a(N):
    ok_all = True
    S = 80                                     # room for the negative exponents
    M = N + S
    # ---------------------------------------------------------------- integer lattice, base q
    def beta(n):                               # beta_n - beta_{n-1} = q^{-n(n+1)/2}, beta_{-1} = 0, beta_{-n-2} = -beta_n
        if n >= 0: return {-m*(m + 1)//2: 1 for m in range(n + 1)}
        if n == -1: return {}
        return {e: -v for e, v in beta(-n - 2).items()}
    P = {}
    def ip(j):
        if j not in P: P[j] = invp(j, 1, M)
        return P[j]
    def Nsum(i, weight):
        acc = {}
        for j in range(0, 200):
            w = weight(j)
            if not w: continue
            e0 = j*j + i*j
            if e0 + min(w) > N and j > abs(i) + 2: break
            addterm(acc, e0, (-1)**j, w, ip(j), N)
        return clean(acc, N)
    e_odd = qpoch(1, 2, M)                     # (q;q^2)_inf
    e_ev = qpoch(2, 2, M)                      # (q^2;q^2)_inf
    def closed(i, shift, extra):               # q^{-i(i-1)/2} sum_k (-1)^k q^{k^2 + extra k}/(q;q)_{i - shift + 2k}
        acc = {}
        k = -((i - shift)//2)
        while True:
            e0 = k*k + extra*k - i*(i - 1)//2
            if e0 > N and k > 0: break
            addterm(acc, e0, (-1)**k, {0: 1}, ip(i - shift + 2*k), N)
            k += 1
        return clean(acc, N)
    res = []
    for i in range(-6, 9):
        nu = Nsum(i, lambda j: {0: 1})
        up = Nsum(i, lambda j: beta(j + i - 1))
        r1 = nu == mulprod(closed(i, 0, 1), e_odd, N)
        r2 = up == mulprod(closed(i, 1, 0), e_ev, N)
        res.append(r1 and r2)
    print("(a) integer lattice, exact to q^%d, i = -6..8:" % N)
    print("    nu_i = (q;q^2) q^{-i(i-1)/2} sum_k (-1)^k q^{k^2+k}/(q;q)_{i+2k}  and")
    print("    Upsilon_i = (q^2;q^2) q^{-i(i-1)/2} sum_k (-1)^k q^{k^2}/(q;q)_{i-1+2k}:", all(res))
    ok_all &= all(res)
    # Proposition U in the form of v73
    u0 = Nsum(0, lambda j: beta(j - 1)); u1 = Nsum(1, lambda j: beta(j))
    ho = {}; he = {}
    for k in range(0, 60):
        if (k + 1)**2 <= N: addterm(ho, (k + 1)**2, (-1)**k, {0: 1}, ip(2*k + 1), N)   # q^{1/4} h_o
        if k*k <= N: addterm(he, k*k, (-1)**k, {0: 1}, ip(2*k), N)                      # h'_e
    r = (u0 == {e: -v for e, v in mulprod(clean(ho, N), e_ev, N).items()}) and (u1 == mulprod(clean(he, N), e_ev, N))
    print("    Proposition U of v73: Upsilon_0 = -(Q^2;Q^2) Q^{1/4} h_o, Upsilon_1 = (Q^2;Q^2) h'_e:", r)
    print("    Upsilon_1 =", [u1.get(e, 0) for e in range(12)])
    ok_all &= r
    # ---------------------------------------------------------------- half-integer lattice, base t (q = t^2)
    P2 = {}
    def ip2(j):
        if j not in P2: P2[j] = invp(j, 2, M)
        return P2[j]
    def theta(k):                              # theta_k = sum_{|n|<=k} t^{-n^2}; theta_{-k-1} = -theta_k
        if k >= 0:
            d = {0: 1}
            for n in range(1, k + 1): d[-n*n] = 2
            return d
        return {e: -v for e, v in theta(-k - 1).items()}
    def Nsum2(I, weight):
        acc = {}
        for j in range(0, 200):
            w = weight(j)
            e0 = 2*j*j + (2*I + 1)*j
            if e0 + min(w) > N and j > abs(I) + 2: break
            addterm(acc, e0, (-1)**j, w, ip2(j), N)
        return clean(acc, N)
    eps = [1, 1, -1, -1]; epsp = [1, -1, -1, 1]
    def closed2(I, sg):                        # t^{-I^2} sum_m sg_{I-m} t^{(I-m)(I-m-1)/2}/(t^2;t^2)_m
        acc = {}
        for m in range(0, 400):
            n = I - m
            e0 = n*(n - 1)//2 - I*I
            if e0 > N and m > I + 1: break
            addterm(acc, e0, sg[n % 4], {0: 1}, ip2(m), N)
        return clean(acc, N)
    Pi = qpoch(1, 2, M, +1)                    # (-t;t^2)_inf
    invPi = polymul(qpoch(1, 2, M), qpoch(2, 2, M, +1), M)      # 1/(-t;t^2) = (t;t^2)(-t^2;t^2)
    phi = polymul(polymul(Pi, Pi, M), qpoch(2, 2, M), M)        # sum t^{n^2}
    chk = polymul(Pi, invPi, M)
    assert chk[0] == 1 and not any(chk[1:N])
    assert phi[0] == 1 and all(phi[n*n] == 2 for n in range(1, 8)) and sum(abs(c) for c in phi[:64]) == 15
    phiPi = polymul(phi, invPi, M)
    res = []
    for I in range(-6, 9):
        nn = Nsum2(I, lambda j: {0: 1})
        th = Nsum2(I, lambda j: theta(j + I))
        r1 = nn == mulprod(closed2(I, epsp), invPi, N)
        r2 = th == mulprod(closed2(I, eps), phiPi, N)
        res.append(r1 and r2)
    print("    half-integer lattice, exact to t^%d, I = -6..8:" % N)
    print("    N(t^{2I+1}) = t^{-I^2}/(-t;t^2) sum_m eps'_{I-m} t^{(I-m)(I-m-1)/2}/(t^2;t^2)_m  and")
    print("    Theta_I = phi t^{-I^2}/(-t;t^2) sum_m eps_{I-m} t^{(I-m)(I-m-1)/2}/(t^2;t^2)_m:", all(res))
    ok_all &= all(res)
    # (P) and (I1) in the form of v59
    A1 = {}; B1 = {}; A0 = {}; B0 = {}
    for m in range(0, 80):
        if m*(m + 1)//2 <= N:
            addterm(A1, m*(m + 1)//2, eps[m % 4], {0: 1}, ip2(m), N); addterm(B1, m*(m + 1)//2, epsp[m % 4], {0: 1}, ip2(m), N)
        if m*(m - 1)//2 <= N:
            addterm(A0, m*(m - 1)//2, epsp[m % 4], {0: 1}, ip2(m), N); addterm(B0, m*(m - 1)//2, eps[m % 4], {0: 1}, ip2(m), N)
    T1 = Nsum2(0, lambda j: theta(j))
    T2 = {e + 1: v for e, v in Nsum2(1, lambda j: theta(j + 1)).items() if e + 1 <= N}
    n0 = Nsum2(0, lambda j: {0: 1}); n1 = Nsum2(1, lambda j: {0: 1})
    rP = (clean(A1, N) == mulprod(n0, Pi, N)) and ({e: v for e, v in clean(A0, N).items() if e < N} ==
          {e + 1: -v for e, v in mulprod(n1, Pi, N).items() if e + 1 < N})
    rI = (T1 == mulprod(clean(B1, N), phiPi, N)) and (T2 == {e: v for e, v in mulprod(clean(B0, N), phiPi, N).items()})
    print("    (P) of v59: A_1 = (-t;t^2) N(t), A_0 = -t (-t;t^2) N(t^3):", rP)
    print("    (I1) of v59 (Theorem 43 of v60): Theta_1 = phi B_1/(-t;t^2), Theta_2 = phi B_0/(-t;t^2):", rI)
    print("    Theta_1 =", [T1.get(e, 0) for e in range(12)])
    ok_all &= rP and rI
    print("    all of (a):", ok_all)

# ----------------------------------------------------------------------------- numerics
def part_b():
    from mpmath import mp, mpf, mpc, qp
    mp.dps = 30
    def j(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
    def B(z, q, R=90): return sum(z**r*q**(r*(r + 1)//2)/(1 - z*q**r) for r in range(-R, R + 1))
    def K(z, t, R=90): return sum(z**r*t**(r*r)*(1 + z*t**(2*r))/(1 - z*t**(2*r)) for r in range(-R, R + 1))
    print("(b) Lemma P45 (30 digits):")
    for t, z in ((mpf('0.55'), mpc('0.6', '0.2')), (mpc('0.3', '0.5'), mpc('-0.5', '0.3')), (mpc('-0.2', '0.6'), mpc('1.7', '-0.4'))):
        q = t*t
        e1 = abs(B(z, q) - qp(q*q, q*q)**2*qp(q*z*z, q*q)*qp(q/z/z, q*q)/(qp(z, q)*qp(q/z, q)))
        CK = qp(q, q)/(qp(-q, q)**2*qp(t, q)**2)
        e2 = abs(K(z, t) - CK*j(-z, q)*j(t*z, q)/j(z, q))
        e3 = abs(B(q/z, q) + z*z/q*B(z, q)) + abs(K(1/z, t) + K(z, t)) + abs(K(q*z, t) - K(z, t)/(t*z))
        mm = -z/j(z, q)*sum((-1)**r*q**(r*(r + 1)//2)*z**r/(1 + z*q**r) for r in range(-90, 91))      # m(-1, q, z) of v64
        e4 = abs(mm + z*qp(q*q, q*q)/qp(q, q*q)*j(q*z*z, q*q)/j(z*z, q*q))
        print("    t = %s, z = %s: B %.2e, K %.2e, the symmetries %.2e, m(-1,q,z) in closed form %.2e" % (mp.nstr(t, 3), mp.nstr(z, 3), e1, e2, e3, e4))
    # generating functions from the definitions
    mp.dps = 120
    t = mpf('0.45'); q = t*t; z = mpc('0.45', '0.2')
    def beta(n):
        if n >= 0: return sum(q**(-mpf(m*(m + 1))/2) for m in range(n + 1))
        if n == -1: return mpf(0)
        return -beta(-n - 2)
    def theta(k):
        if k >= 0: return 1 + 2*sum(t**(-n*n) for n in range(1, k + 1))
        return -theta(-k - 1)
    def Ups(i): return sum((-1)**jj*q**(jj*jj + i*jj)*beta(jj + i - 1)/qp(q, q, jj) for jj in range(0, 60 + abs(i)))
    def Th(I): return sum((-1)**jj*t**(2*jj*jj + (2*I + 1)*jj)*theta(jj + I)/qp(q, q, jj) for jj in range(0, 60 + abs(I)))
    s1 = sum(z**i*q**(mpf(i*(i - 1))/2)*Ups(i) for i in range(-22, 110))
    s2 = sum(z**I*t**(I*I)*Th(I) for I in range(-22, 110))
    mp.dps = 30
    e1 = abs(s1 - z*qp(q/z, q)*B(z, q)); e1b = abs(s1 - qp(q*q, q*q)*z*j(q*z*z, q*q)/qp(z, q))
    e2 = abs(s2 - qp(q/z, q)*K(z, t))
    print("    generating functions at t = 0.45, z = 0.45 + 0.2i (sums over -22 <= i < 110 from the definitions):")
    print("    sum z^i q^{i(i-1)/2} Upsilon_i = z (q/z;q) B(z): %.2e;  = (q^2;q^2) z j(q z^2;q^2)/(z;q): %.2e" % (e1, e1b))
    print("    sum z^I t^{I^2} Theta_I = (t^2/z;t^2) K(z): %.2e" % e2)

def part_c():
    from mpmath import mp, mpf, mpc, qp
    q = mpf('0.1'); z = mpc('0.3', '0.1')
    mp.dps = 700
    def alpha(n):
        if n >= 0: return sum((-1)**m*q**(-mpf(m*(m + 1))/2) for m in range(n + 1))
        if n == -1: return mpf(0)
        return alpha(-n - 2)
    def Psi(i): return sum((-1)**jj*q**(jj*jj + i*jj)*alpha(jj + i - 1)/qp(q, q, jj) for jj in range(0, 40 + abs(i)))
    s = sum(z**i*q**(mpf(i*(i - 1))/2)*Psi(i) for i in range(-34, 40))
    # the recurrence with the source for all i
    L = max(abs(Psi(i) - Psi(i + 1) + q**(i + 1)*Psi(i + 2) + 2*(-1)**i*q**(-mpf(i*(i + 1))/2)*qp(-q, q))*abs(q**(mpf(i*(i + 1))/2)) for i in range(-8, 8))
    mp.dps = 30
    A = sum(z**r*q**(r*(r + 1)//2)/(1 + z*q**r) for r in range(-90, 91))
    print("(c) signed weights (alpha_{-n-2} = alpha_n), q = 0.1, z = 0.3 + 0.1i:")
    print("    sum_{-34 <= i < 40} z^i q^{i(i-1)/2} Psi_i - z (q/z;q) sum_r z^r q^{r(r+1)/2}/(1 + z q^r): %.2e (tails of the sum: about 1e-17)" % abs(s - z*qp(q/z, q)*A))
    print("    L(Psi)_i = -2(-1)^i q^{-i(i+1)/2}(-q;q) for -8 <= i < 8, relative: %.2e" % L)

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.isdigit()]
    nums = [int(a) for a in sys.argv[1:] if a.isdigit()]
    parts = args or ["a", "b", "c"]
    if "a" in parts: part_a(nums[0] if nums else 160)
    if "b" in parts: part_b()
    if "c" in parts: part_c()
