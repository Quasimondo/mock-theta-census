"""Addendum v64: the Appell-Lerch form of s0 - Delta (Theorem 47) and the identity (I4) (Theorem 48).
Base p = -t, Q = p^2, Pi = (p;p^2)_inf, e_k = (p^k;p^k)_inf.
   s0    = - sum_{M>=1} (-1)^M p^(M^2) sigma_M/(Q;Q)_M,          sigma_M = sum_{n<M} (-1)^n p^(-n(n+1)/2)
   Delta = S[theta]/(Pi (Q;Q)_inf),  S[theta] = - sum_j p^(2j^2+3j+1) theta_j/((Q;Q)_j (1 - p^(2j+1))),  theta_j = sum_{|n|<=j} (-1)^n p^(-n^2)
   m(x,q,z) = -z/j(z;q) sum_r (-1)^r q^(r(r+1)/2) z^r/(1 - x z q^r),   j(z;q) = (z;q)(q/z;q)(q;q)
   M(q) := 4 m(1,q,-1) = [1 + 4 sum_{n>=1} q^(n(n+1)/2)/(1+q^n)]/((-q;q)^2 (q;q))
 Part a (exact integer power series, default to p^300):
   Theorem 47:   4 (s0 - Delta) = - Pi M(p) + 2 M(p^2)/Pi^2 - e1^6/e2^5
   Corollary:    M(q) = 2 mu(q) - (q;q)^5/(q^2;q^2)^4 = mu(q) - 4 A(-q)      (uses the Lambert series of mu and Andrews' relation; both checked here)
   classical:    phi(-q)^2 = 1 + 4 sum (-1)^n q^(n(n+1)/2)/(1+q^n);   phi(q)^4 = 1 + 8 sum q^n/(1+(-q)^n)^2
   (I4') of v62 and (I4) of v59 in the base p
 Part b (30 digits; three p, two z):
   (A)  s0 = - Pi m(1,p,z) + [a(z) + a(z/p)]/Pi
   (B)  Delta = - 2 m(1,Q,-1)/Pi^2 + 2 a(-1)/Pi;   m(p,Q,-1) = 1/2;   theta_j = 2 (-1)^j p^(-j^2) m(p^(2j+1),Q,-1)
   (C)  a(-1/p) - a(-1) = - e1^7/(4 e2^6);   a - alpha P - beta (L(zeta) - L(p zeta)) is constant in zeta
   steps: the sum over M with Euler's identity; the closed form of G(y)
   remark: the family T(c) = sum_{N>=1} p^(N(N+1)/2) h_{N-1}(c)/(p;p)_N (h_N the Rogers-Szego polynomials) satisfies T(pc) + c T(c) = h(c)/Pi - 1
Usage: python3 al_proof.py [a b] [order]"""
import sys
args = sys.argv[1:]
NN = int(args[-1]) if args and args[-1].isdigit() else 300
parts = [x for x in args if not x.isdigit()] or ['a', 'b']

def part_a():
    def mul(a, b):
        r = [0]*(NN + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b[:NN + 1 - i]):
                    if y: r[i + j] += x*y
        return r
    def inv(a):
        r = [0]*(NN + 1); r[0] = 1
        for n in range(1, NN + 1): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])
        return r
    one = lambda: [1] + [0]*NN
    def f1(s, j):
        r = one()
        if 1 <= j <= NN: r[j] += s
        return r
    def lin(*terms):
        out = [0]*(NN + 1)
        for cf, a in terms:
            for i, x in enumerate(a): out[i] += cf*x
        return out
    def prod(s, start, step):
        r = one()
        for j in range(start, NN + 1, step): r = mul(r, f1(s, j))
        return r
    def pw(a, n):
        r = one()
        for _ in range(abs(n)): r = mul(r, a)
        return inv(r) if n < 0 else r
    def dil(a, k):
        r = [0]*(NN + 1)
        for i, x in enumerate(a):
            if k*i <= NN: r[k*i] = x
        return r
    sh = lambda a, k=1: ([0]*k + a)[:NN + 1]
    neg = lambda a: [(-1)**i*x for i, x in enumerate(a)]
    sq = lambda a: mul(a, a)
    e = lambda k: prod(-1, k, k)
    def poch(s, start, step, n):
        r = one()
        for i in range(n):
            if start + step*i <= NN: r = mul(r, f1(-s, start + step*i))
        return r
    def qser(term):
        out = [0]*(NN + 1); n = 0
        while True:
            sg, ex, num, den = term(n)
            if ex > NN and n > 3: return out
            if ex <= NN:
                x = mul(num, inv(den))
                for i in range(NN + 1 - ex): out[ex + i] += sg*x[i]
            n += 1
    KM = 2
    while KM*KM <= 2*NN + 8: KM += 1
    iQ = [one()]
    for j in range(1, KM + 4): iQ.append(mul(iQ[-1], inv(f1(-1, 2*j))))
    Pi = prod(-1, 1, 2)
    s0 = [0]*(NN + 1)
    for M in range(1, KM + 3):
        for n in range(M):
            ex = M*M - n*(n + 1)//2
            if ex <= NN:
                sg = -(-1)**(M + n)
                for i in range(NN + 1 - ex): s0[ex + i] += sg*iQ[M][i]
    Sth = [0]*(NN + 1)
    for k in range(KM + 2):
        num = [0]*(NN + 1)
        for n in range(-k, k + 1):
            ex = 2*k*k + 3*k + 1 - n*n
            if 0 <= ex <= NN: num[ex] += (-1)**abs(n)
        if any(num): Sth = lin((1, Sth), (-1, mul(mul(num, iQ[k]), inv(f1(-1, 2*k + 1)))))
    Delta = mul(mul(Sth, inv(Pi)), inv(e(2)))
    # M(q) = 4 m(1,q,-1)
    lam = one(); lam_alt = one(); n = 1
    while n*(n + 1)//2 <= NN:
        x = inv(f1(1, n)); ex = n*(n + 1)//2
        for i in range(NN + 1 - ex):
            lam[ex + i] += 4*x[i]; lam_alt[ex + i] += 4*(-1)**n*x[i]
        n += 1
    Mq = mul(lam, mul(sq(e(1)), mul(pw(e(2), -2), inv(e(1)))))          # /( (e2/e1)^2 e1 )
    print(f"part a, exact power series to p^{NN}:")
    lhs = lin((4, s0), (-4, Delta))
    rhs = lin((-1, mul(Pi, Mq)), (2, mul(dil(Mq, 2), pw(Pi, -2))), (-1, mul(pw(e(1), 6), pw(e(2), -5))))
    print("  Theorem 47:  4(s0 - Delta) = -Pi M(p) + 2 M(p^2)/Pi^2 - e1^6/e2^5:", lhs == rhs)
    mu = qser(lambda n: ((-1)**n, n*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
    A = qser(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
    B = qser(lambda n: (1, n*(n + 1), poch(-1, 2, 2, n), sq(poch(1, 1, 2, n + 1))))
    th5 = mul(pw(e(1), 5), pw(e(2), -4))
    print("  Corollary:   M(q) = 2 mu(q) - (q;q)^5/(q^2;q^2)^4:", Mq == lin((2, mu), (-1, th5)), "   M(q) = mu(q) - 4A(-q):", Mq == lin((1, mu), (-4, neg(A))))
    al = one(); k = 1
    while 2*k*k + k <= NN:
        x = inv(f1(1, 2*k)); ex = 2*k*k + k
        for i in range(NN + 1 - ex): al[ex + i] += 4*x[i]
        k += 1
    print("  Lambert series of mu:  mu(q) (q^2;q^2)/(q;q^2) = 1 + 4 sum q^(2k^2+k)/(1+q^(2k)):", mul(mu, mul(sq(e(2)), inv(e(1)))) == al)
    phim = mul(sq(e(1)), inv(e(2)))                                      # phi(-q)
    print("  classical:   phi(-q)^2 = 1 + 4 sum (-1)^n q^(n(n+1)/2)/(1+q^n):", sq(phim) == lam_alt)
    j4 = one()
    for n in range(1, NN + 1):
        x = sq(inv(f1(1, n)))                                            # 1/(1+p^n)^2
        for i in range(NN + 1 - n): j4[n + i] += 8*(-1)**n*x[i]
    print("  classical:   phi(-p)^4 = 1 + 8 sum (-1)^n p^n/(1+p^n)^2:", sq(sq(phim)) == j4)
    # (I4') in the base p:  s0 - Delta = mu(p^2)/Pi^2 - Pi mu(p)/2 - e2^7/(2 e1^2 e4^4)
    print("  (I4') of v62:", lin((2, s0), (-2, Delta)) == lin((2, mul(dil(mu, 2), pw(Pi, -2))), (-1, mul(Pi, mu)), (-1, mul(pw(e(2), 7), mul(pw(e(1), -2), pw(e(4), -4))))))
    # (I4) of v59:  4 Pi^2 (W - Delta) = mu(t^2) - 4A(-t^2) - 4 t B_odd(t),  W = s0 + Pi (mu(-t)/4 - A(t)),  t = -p
    H = NN//2 - 1
    tBo = [0]*(NN + 1)
    for k in range(H):
        if 2*k + 1 <= NN: tBo[k + 1] = (-1)**(k + 1)*B[2*k + 1]
    lhs = mul(sq(Pi), lin((4, s0), (-4, Delta), (1, mul(Pi, lin((1, mu), (-4, neg(A)))))))
    rhs = lin((1, dil(mu, 2)), (-4, dil(neg(A), 2)), (-4, tBo))
    print(f"  (I4) of v59 (to p^{H}):", lhs[:H + 1] == rhs[:H + 1])

def part_b():
    from mpmath import mp, mpf, mpc, qp, log, e as E_
    mp.dps = 30
    def j(z, q): return qp(z, q)*qp(q/z, q)*qp(q, q)
    def m(x, q, z, R=45):
        return -z*sum((-1)**r*q**(mpf(r*(r + 1))/2)*z**r/(1 - x*z*q**r) for r in range(-R, R + 1))/j(z, q)
    def calA(zeta, p, R=30):
        Q = p*p
        return sum((-1)**r*Q**(mpf(r*(r + 1))/2)*zeta**r/((1 - zeta*Q**r)*qp(zeta*p*Q**r, Q)) for r in range(-R, R + 1))
    def a(zeta, p): return -zeta*calA(zeta, p)/j(zeta, p*p)
    ns = lambda x: mp.nstr(abs(x), 3)
    print("part b, 30 digits, |difference|:")
    for p in (mpf('0.3'), mpc('0.25', '0.2'), mpf('-0.35')):
        Q = p*p; Pi = qp(p, Q); e1 = qp(p, p); e2 = qp(Q, Q)
        sig = lambda M: sum((-1)**n*p**(-mpf(n*(n + 1))/2) for n in range(M))
        theta = lambda jj: sum((-1)**abs(n)*p**(-mpf(n*n)) for n in range(-jj, jj + 1))
        s0 = -sum((-1)**M*p**(M*M)*sig(M)/qp(Q, Q, M) for M in range(1, 45))
        S1 = -sum(p**(2*k*k + 3*k + 1)/(qp(Q, Q, k)*(1 - p**(2*k + 1))) for k in range(35))
        Sth = -sum(p**(2*k*k + 3*k + 1)*theta(k)/(qp(Q, Q, k)*(1 - p**(2*k + 1))) for k in range(35))
        Delta = Sth/(Pi*e2)
        print("  p =", p)
        zs = (mpf(-1), mpc('0.3', '0.7'))
        print("    (A) at z = -1 and z = 0.3+0.7i:", ", ".join(ns(s0 - (-Pi*m(1, p, z) + (a(z, p) + a(z/p, p))/Pi)) for z in zs))
        z = zs[1]
        d1 = sum(p**(mpf(M*(M + 1))/2)*m(p**M, p, z)/qp(Q, Q, M) for M in range(40))
        d2 = -z/j(z, p)*sum((-1)**n*p**(mpf(n*(n + 1))/2)*z**n*qp(p**(1 - n)/z, Q)/(1 - z*p**n) for n in range(-45, 46))
        print("    steps of (A): s0 + Pi m(1,p,z) = sum_M:", ns(s0 + Pi*m(1, p, z) - d1), "  sum_M = sum_n (Euler):", ns(d1 - d2))
        print("    (B):", ns(Delta - (-2*m(1, Q, -1)/Pi**2 + 2*a(-1, p)/Pi)), "  m(p,Q,-1) - 1/2:", ns(m(p, Q, -1) - mpf(1)/2),
              "  theta_j, j = 0..4:", ns(max(abs(theta(jj) - 2*(-1)**jj*p**(-mpf(jj*jj))*m(p**(2*jj + 1), Q, -1)) for jj in range(5))))
        G = lambda y: sum((-1)**jj*p**(jj*jj + 3*jj + 1)/(qp(Q, Q, jj)*(1 - y*p**(2*jj + 1))) for jj in range(40))
        print("    G(y) = (Q)_inf [1/(yp;Q)_inf - 1]/y at y = -Q^(-2), 0.4+0.3i:", ", ".join(ns(G(y) - e2*(1/qp(y*p, Q) - 1)/y) for y in (-Q**(-2), mpc('0.4', '0.3'))))
        print("    (C): a(-1/p) - a(-1) + e1^7/(4 e2^6):", ns(a(-1/p, p) - a(-1, p) + e1**7/(4*e2**6)))
        Pf = lambda zt: -sum(zt*Q**k/(1 - zt*Q**k)**2 for k in range(0, 120)) - sum((Q**k/zt)/(1 - Q**k/zt)**2 for k in range(1, 120))
        Lf = lambda zt: -sum(zt*Q**k/(1 - zt*Q**k) for k in range(0, 120)) + sum((Q**k/zt)/(1 - Q**k/zt) for k in range(1, 120))
        alpha = 1/(Pi*e2**3); beta = S1/(Pi**2*e2**2)
        c = [a(zt, p) - alpha*Pf(zt) - beta*(Lf(zt) - Lf(p*zt)) for zt in (mpc('0.3', '0.7'), mpc('-0.2', '0.5'), mpf('1.7'))]
        print("    a - alpha P - beta (L(zeta) - L(p zeta)), beta = S[1]/(Pi^2 (Q)^2): spread over three zeta:", ns(max(abs(c[0] - c[1]), abs(c[0] - c[2]))),
              "  L(-1) - 1/2:", ns(Lf(mpf(-1)) - mpf(1)/2), "  P(-p) - P(-1) + phi(-p)^4/4:", ns(Pf(-p) - Pf(mpf(-1)) + (e1**2/e2)**4/4))
        Mq = lambda q: (1 + 4*sum(q**(mpf(n*(n + 1))/2)/(1 + q**n) for n in range(1, 60)))/(qp(-q, q)**2*qp(q, q))
        hN = lambda N, c: sum(qp(p, p, N)/(qp(p, p, k)*qp(p, p, N - k))*c**k for k in range(N + 1))
        T = lambda c: sum(p**(mpf(N*(N + 1))/2)*hN(N - 1, c)/qp(p, p, N) for N in range(1, 36))
        hh = lambda c: sum(p**(mpf(k*(k + 1))/2)*c**k/qp(Q, Q, k) for k in range(50))
        print("    remark: T(pc) + c T(c) = h(c)/Pi - 1 at c = 1, -1, 0.7-1.3i:", ", ".join(ns(T(p*c) + c*T(c) - hh(c)/Pi + 1) for c in (mpf(1), mpf(-1), mpc('0.7', '-1.3'))),
              "  T(1) = s0/Pi:", ns(T(mpf(1)) - s0/Pi))
        print("    Theorem 47:", ns(s0 - Delta - (-Pi*Mq(p)/4 + Mq(Q)/(2*Pi**2) - e1**6/(4*e2**5))), "  M(q) = 4 m(1,q,-1) at q = p:", ns(Mq(p) - 4*m(1, p, -1)))

if 'a' in parts: part_a()
if 'b' in parts: part_b()
