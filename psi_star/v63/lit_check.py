"""Addendum v63: formulas found in a literature search, checked.  Part a: exact integer power series (default to q^300).  Part b: Appell-Lerch forms, numerically.
 (K5)  mu(q^4) + 2 q B(q) = (q^2;q^2) (q^4;q^4)^3 (q^8;q^8)/((q;q)^2 (q^16;q^16)^2)          (Gordon-McIntosh; Kang 2017, (2.5), as reported)
 (K7)  (B(q) + B(-q))/2 = (q^4;q^4)^5/(q^2;q^2)^4                                            (Kang 2017, (2.7), as reported)
 (AL)  mu(q) = 2 (q;q^2)/(q^2;q^2) sum_{n in Z} q^(2n^2+n)/(1 + q^(2n))                       (as reported from arXiv:2112.13482)
 (T)   2 E(q) - 4 q (q^4;q^4)^5/(q^2;q^2)^4 = (-q^2;q^4)^8 (q^4;q^4) + (q^4;q^8)^5 (q^8;q^8),  E the right side of (K5)   [theta functions only]
 (K5), (K7), (T) and mu(q) + 4A(-q) = (q;q^2)^5 (q^2;q^2) give the identity (B) of v62:  4 t B_odd(t) = (-t;t^2)^8 (t^2;t^2) - mu(t^2) + 4 A(-t^2).
Further in part a: U_0 - 2U_1 = mu, U_0 + 2U_1 = (q^2;q^2)^8/((q;q)^3 (q^4;q^4)^4), the 2-dissection of B of Garvan-Nath (as read), the identity (B) itself,
the closed form of Omega_0, the formula for mu(1/q) of Kang (as read), and the open identity (I4') of v62 rewritten with U_0: (I4'').
Note: in Kang's paper, as read, the factor (q^8;q^8) of (K5) stands in the denominator; the power series require it in the numerator.
Usage: python3 lit_check.py [a b] [order]"""
import sys
args = sys.argv[1:]
NN = int(args[-1]) if args and args[-1].isdigit() else 300
parts = [x for x in args if not x.isdigit()] or ['a', 'b']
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
def poch(s, start, step, n):
    r = one()
    for i in range(n):
        if start + step*i <= NN: r = mul(r, f1(-s, start + step*i))
    return r
def qser(term):
    out = [0]*(NN + 1); n = 0
    while True:
        sg, e, num, den = term(n)
        if e > NN and n > 3: return out
        if e <= NN:
            x = mul(num, inv(den))
            for i in range(NN + 1 - e): out[e + i] += sg*x[i]
        n += 1
sq = lambda a: mul(a, a)
neg = lambda a: [(-1)**i*x for i, x in enumerate(a)]
def dil(a, k):
    r = [0]*(NN + 1)
    for i, x in enumerate(a):
        if k*i <= NN: r[k*i] = x
    return r
sh = lambda a: ([0] + a)[:NN + 1]
mu = qser(lambda n: ((-1)**n, n*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
B = qser(lambda n: (1, n*(n + 1), poch(-1, 2, 2, n), sq(poch(1, 1, 2, n + 1))))
e = lambda k: prod(-1, k, k)                                     # (q^k;q^k)_inf
E = mul(mul(e(2), pw(e(4), 3)), mul(mul(e(8), pw(e(1), -2)), pw(e(16), -2)))
if "a" in parts:
    print(f"part a, to q^{NN}:")
    print("  (K5) mu(q^4) + 2qB(q) = eta quotient:", lin((1, dil(mu, 4)), (2, sh(B))) == E)
    print("  (K7) (B(q) + B(-q))/2 = (q^4;q^4)^5/(q^2;q^2)^4:", lin((1, B), (1, neg(B))) == lin((2, mul(pw(e(4), 5), pw(e(2), -4)))))
    al = [0]*(NN + 1)
    n = 1
    while 2*n*n + n <= NN:
        x = inv(f1(1, 2*n))
        for i in range(NN + 1 - (2*n*n + n)): al[2*n*n + n + i] += 4*x[i]          # n and -n give the same term
        n += 1
    al[0] += 1                                                                    # 2 * (1/2)
    print("  (AL) mu(q) = 2 (q;q^2)/(q^2;q^2) sum q^(2n^2+n)/(1+q^(2n)):", mu == mul(mul(prod(-1, 1, 2), inv(e(2))), al))
    lhsT = lin((2, E), (-4, sh(mul(pw(e(4), 5), pw(e(2), -4)))))
    rhsT = lin((1, mul(pw(prod(1, 2, 4), 8), e(4))), (1, mul(pw(prod(-1, 4, 8), 5), e(8))))
    print("  (T)  theta identity:", lhsT == rhsT)

    U0 = qser(lambda n: (1, n*n, poch(-1, 1, 2, n), poch(-1, 4, 4, n)))
    U1 = qser(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), poch(-1, 2, 4, n + 1)))
    A = qser(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
    print("  U_0 - 2U_1 = mu:", lin((1, U0), (-2, U1)) == mu)
    print("  U_0 + 2U_1 = (q^2;q^2)^8/((q;q)^3 (q^4;q^4)^4):", lin((1, U0), (2, U1)) == mul(pw(e(2), 8), mul(pw(e(1), -3), pw(e(4), -4))))
    G = mul(mul(pw(e(8), 6), e(16)), mul(pw(e(2), -2), mul(pw(e(4), -2), pw(e(32), -2))))
    print("  Garvan-Nath: qB(q) = -U_0(q^4) + (q^8)^6 (q^16)/((q^2)^2 (q^4)^2 (q^32)^2) + q (q^4)^5/(q^2)^4:",
          sh(B) == lin((-1, dil(U0, 4)), (1, G), (1, sh(mul(pw(e(4), 5), pw(e(2), -4))))))
    print("  Andrews: mu(q) + 4A(-q) = (q;q)^5/(q^2;q^2)^4:", lin((1, mu), (4, neg(A))) == mul(pw(e(1), 5), pw(e(2), -4)))
    # identity (B) of v62 in the variable t:  4 t B_odd(t) = (-t;t^2)^8 (t^2;t^2) - mu(t^2) + 4 A(-t^2)
    Bodd = [B[2*i + 1] if 2*i + 1 <= NN else 0 for i in range(NN + 1)]; H = NN//2 - 1
    Pi = prod(1, 1, 2)
    rhsB = lin((1, mul(pw(Pi, 8), e(2))), (-1, dil(mu, 2)), (4, dil(neg(A), 2)))
    print(f"  (B) of v62 (to t^{H}):", [4*x for x in sh(Bodd)][:H + 1] == rhsB[:H + 1])
    # Omega_0 = [mu(t^2) - 4A(-t^2) - 4tB_odd(t)]/(4 Pi^2) = mu(t^2)/Pi^2 - (t^2;t^4)^5 (t^4;t^4)/(2 Pi^2) - Pi^6 (t^2;t^2)/4, times 4 Pi^2:
    lhsO = lin((1, dil(mu, 2)), (-4, dil(neg(A), 2)), (-4, sh(Bodd)))
    rhsO = lin((4, dil(mu, 2)), (-2, mul(pw(prod(-1, 2, 4), 5), e(4))), (-1, mul(pw(Pi, 8), e(2))))
    print(f"  4 Pi^2 Omega_0 = 4 mu(t^2) - 2 (t^2;t^4)^5 (t^4;t^4) - Pi^8 (t^2;t^2) (to t^{H}):", lhsO[:H + 1] == rhsO[:H + 1])
    # classical theta identities used in the derivation of (B) from (K5)
    phi = [0]*(NN + 1); psi = [0]*(NN + 1); n = 0
    while n*n <= NN: phi[n*n] += 1 if n == 0 else 2; n += 1
    n = 0
    while n*(n + 1)//2 <= NN: psi[n*(n + 1)//2] += 1; n += 1
    print("  phi(q) = phi(q^4) + 2q psi(q^8):", phi == lin((1, dil(phi, 4)), (2, sh(dil(psi, 8)))))
    print("  phi(q)^2 + phi(-q)^2 = 2 phi(q^2)^2:", lin((1, sq(phi)), (1, sq(neg(phi)))) == lin((2, sq(dil(phi, 2)))))
    print("  phi(q) = (q^2)^5/((q)^2 (q^4)^2), psi(q) = (q^2)^2/(q):", phi == mul(pw(e(2), 5), mul(pw(e(1), -2), pw(e(4), -2))), psi == mul(sq(e(2)), inv(e(1))))
    # Kang (4.3), as read: the termwise image of mu at 1/q
    Km = qser(lambda n: (1, 2*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
    S1 = [0]*(NN + 1); S3 = [0]*(NN + 1); n = 0
    while n*(n + 1)//2 <= NN: S1[n*(n + 1)//2] += (-1)**n; n += 1
    n = 0
    while n*(3*n + 2) <= NN:
        S3[n*(3*n + 2)] += 1
        if n*(3*n + 2) + 2*n + 1 <= NN: S3[n*(3*n + 2) + 2*n + 1] -= 1
        n += 1
    print("  Kang: sum q^(2n) (q;q^2)_n/(-q^2;q^2)_n^2 = 2 S_1(q) - (q;q^2)/(-q^2;q^2)^2 S_3(q):",
          Km == lin((2, S1), (-1, mul(mul(prod(-1, 1, 2), pw(prod(1, 2, 2), -2)), S3))))
    # (I4'') of v63: the open identity (I4') of v62 with the eighth-order function U_0 in place of mu
    #   s0 - Delta = 2 U_0(t^2)/Pi^2 - Pi U_0(-t) - (t;t)^2 (t^4;t^4)^10/((t^2;t^2)^7 (t^8;t^8)^4)
    KM = 2
    while KM*KM <= 2*NN + 8: KM += 1
    iden = [one()]
    for jj in range(1, KM + 3): iden.append(mul(iden[-1], inv(f1(-1, 2*jj))))
    EPS = (1, 1, -1, -1)
    s0 = [0]*(NN + 1)
    for n in range(KM + 2):
        for mm in range(n + 1, KM + 3):
            ex = mm*mm - n*(n + 1)//2
            if 0 <= ex <= NN:
                for i in range(NN + 1 - ex): s0[ex + i] -= EPS[n % 4]*iden[mm][i]
    Sth = [0]*(NN + 1)
    for k in range(KM + 2):
        num = [0]*(NN + 1)
        for n in range(-k, k + 1):
            ex = 2*k*k + 3*k + 1 - n*n
            if 0 <= ex <= NN: num[ex] += (-1)**k
        if any(num): Sth = lin((1, Sth), (1, mul(mul(num, iden[k]), inv(f1(1, 2*k + 1)))))
    Delta = mul(mul(Sth, inv(Pi)), inv(e(2)))
    iP2 = inv(sq(Pi))
    th = mul(mul(sq(e(1)), pw(e(4), 10)), mul(pw(e(2), -7), pw(e(8), -4)))
    print("  (I4'') s0 - Delta = 2 U_0(t^2)/Pi^2 - Pi U_0(-t) - (t)^2 (t^4)^10/((t^2)^7 (t^8)^4):",
          lin((1, s0), (-1, Delta)) == lin((2, mul(dil(U0, 2), iP2)), (-1, mul(Pi, neg(U0))), (-1, th)))
    print("  (I4') of v62, for comparison:",
          lin((2, s0), (-2, Delta)) == lin((2, mul(dil(mu, 2), iP2)), (-1, mul(Pi, neg(mu))), (-1, mul(mul(pw(prod(-1, 2, 4), 5), e(4)), iP2))))

def part_b():
    from mpmath import mp, mpf, mpc, qp, nsum, inf
    mp.dps = 30
    def j(z, q): return qp(z, q)*qp(q/z, q)*qp(q, q)
    def m(x, q, z):
        s = mpf(0); r = 0
        while True:
            tp = (-1)**r*q**(r*(r + 1)/2)*z**r/(1 - x*z*q**r)
            tm = (-1)**r*q**(r*(r - 1)/2)*z**(-r)/(1 - x*z*q**(-r)) if r else 0     # index -r
            s += tp + tm
            if r > 5 and abs(tp) + abs(tm) < mpf(10)**(-40): break
            r += 1
        return -z*s/j(z, q)
    def series(term):
        return nsum(term, [0, inf])
    def poc(a, q, n): return qp(a, q, n)
    print("part b: Appell-Lerch forms (Hickerson-Mortenson, as read), |difference|:")
    for q in (mpf('0.3'), mpc('0.2', '0.35'), mpc('-0.4', '0.1')):
        Aq = series(lambda n: q**((n + 1)**2)*poc(-q, q*q, int(n))/poc(q, q*q, int(n) + 1)**2)
        Bq = series(lambda n: q**(n*(n + 1))*poc(-q*q, q*q, int(n))/poc(q, q*q, int(n) + 1)**2)
        muq = series(lambda n: (-1)**int(n)*q**(n*n)*poc(q, q*q, int(n))/poc(-q*q, q*q, int(n))**2)
        U0q = series(lambda n: q**(n*n)*poc(-q, q*q, int(n))/poc(-q**4, q**4, int(n)))
        U1q = series(lambda n: q**((n + 1)**2)*poc(-q, q*q, int(n))/poc(-q*q, q**4, int(n) + 1))
        f = lambda k: qp(q**k, q**k)
        d = [abs(Aq + m(q, q**4, q*q)), abs(Bq + m(1, q**4, q**3)/q), abs(muq - 4*m(-q, q**4, -1) + f(2)**8/(f(1)**3*f(4)**4)),
             abs(U0q - 2*m(-q, q**4, -1)), abs(U1q + m(-q, q**4, -q*q))]
        print("  q =", q, " A, B, mu, U_0, U_1:", ", ".join(mp.nstr(x, 3) for x in d))
if 'b' in parts: part_b()
