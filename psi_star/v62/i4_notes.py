"""Addendum v62: the identity (I4) of v59: reformulations and checks (no proof).
 (a) exact integer power series in t (default to t^400; items with B_odd or dilations to half the order):
   (B)   4 t B_odd(t) = (-t;t^2)_inf^8 (t^2;t^2)_inf - mu(t^2) + 4 A(-t^2)
   (I4') s0 - Delta = mu(t^2)/Pi^2 - (1/2) Pi mu(-t) - (1/2) (t^2;t^4)_inf^5 (t^4;t^4)_inf/Pi^2,      Pi = (-t;t^2)_inf,  Delta = S[theta]/(Pi (t^2;t^2)_inf)
   (s0)  in the base p = -t:  s0 = (p;p^2)_inf sum_N p^((N+1)(N+2)/2) H_N/((p;p)_N (1 - p^(N+1))),  H_N = sum_m [N;m]_p
 (b) numerics (22 digits, three tau):  the solution of Theorem 46 in the form  G* = q0(R)/(-R;R^2)_inf + (1/2) Omega0(R) V+(R):
       against (t/2) V- + (W*/2) V+,  and the law G* = N + M G*'
Usage: python3 i4_notes.py [a b] [order]"""
import sys, os
args = sys.argv[1:]
NN = int([a for a in args if a.isdigit()][0]) if any(a.isdigit() for a in args) else 400
parts = [a for a in args if a in ("a", "b")] or ["a", "b"]

def exact_part():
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
    sq = lambda a: mul(a, a)
    neg = lambda a: [(-1)**i*x for i, x in enumerate(a)]
    def dil2(a):
        r = [0]*(NN + 1)
        for i, x in enumerate(a):
            if 2*i <= NN: r[2*i] = x
        return r
    def prod(s, start, step):
        r = one()
        for j in range(start, NN + 1, step): r = mul(r, f1(s, j))
        return r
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
    KM = 2
    while KM*KM <= 2*NN + 8: KM += 1
    iden = [one()]
    for j in range(1, KM + 3): iden.append(mul(iden[-1], inv(f1(-1, 2*j))))
    def ssum(gen):
        out = [0]*(NN + 1)
        for (e, j, sg) in gen:
            if 0 <= e <= NN:
                for i in range(NN + 1 - e): out[e + i] += sg*iden[j][i]
        return out
    rng = range(KM + 2)
    EPS = (1, 1, -1, -1)
    mu = qser(lambda n: ((-1)**n, n*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
    A = qser(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
    B = qser(lambda n: (1, n*(n + 1), poch(-1, 2, 2, n), sq(poch(1, 1, 2, n + 1))))
    Pi = prod(1, 1, 2); ev = prod(-1, 2, 2); iPi = inv(Pi)
    half = (NN - 1)//2
    Bo = [B[2*i + 1] for i in range(half + 1)]
    lhsB = [4*x for x in ([0] + Bo)]
    rhsB = lin((1, mul(sq(sq(sq(Pi))), ev)), (-1, dil2(mu)), (4, dil2(neg(A))))
    print(f"(a) exact power series:  (B) to t^{half}: {lhsB[:half + 1] == rhsB[:half + 1]}")
    s0 = ssum((mm*mm - n*(n + 1)//2, mm, -EPS[n % 4]) for n in rng for mm in range(n + 1, KM + 3))
    Sth = [0]*(NN + 1)
    for k in rng:
        num = [0]*(NN + 1)
        for n in range(-k, k + 1):
            e = 2*k*k + 3*k + 1 - n*n
            if 0 <= e <= NN: num[e] += (-1)**k
        if any(num): Sth = lin((1, Sth), (1, mul(mul(num, iden[k]), inv(f1(1, 2*k + 1)))))
    Delta = mul(mul(Sth, iPi), inv(ev))
    th1 = mul(mul(sq(sq(prod(-1, 2, 4))), prod(-1, 2, 4)), prod(-1, 4, 4))
    lhs = lin((2, s0), (-2, Delta)); iP2 = sq(iPi)
    rhs = lin((2, mul(dil2(mu), iP2)), (-1, mul(Pi, neg(mu))), (-1, mul(th1, iP2)))
    print(f"    (I4') to t^{NN}: {lhs == rhs}")
    # s0 in the base p: coefficients of s0(t) at t = -p
    s0p = neg(s0); podd = prod(-1, 1, 2)
    ip = [one()]
    for j in range(1, KM + 4): ip.append(mul(ip[-1], inv(f1(-1, j))))
    acc = [0]*(NN + 1); N = 0
    while (N + 1)*(N + 2)//2 <= NN:
        e = (N + 1)*(N + 2)//2
        c = lin(*[(1, mul(ip[a], ip[N - a])) for a in range(N + 1)])
        x = mul(c, inv(f1(-1, N + 1)))
        for i in range(NN + 1 - e): acc[e + i] += x[i]
        N += 1
    print(f"    (s0) to p^{NN}: {s0p == mul(podd, acc)}")

def num_part():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    from mpmath import mp, mpf, mpc, exp, pi, nstr, qp, matrix
    import w1_twist as W
    from w1_twist import I, Pt, tails, Vp, Vm
    mp.dps = 22
    def ser(term):
        s = mpc(0); n = 0
        while True:
            x = term(n); s += x
            if n > 5 and abs(x) < mpf(10)**(-mp.dps - 6): return s
            n += 1
    mu2 = lambda q: ser(lambda n: (-1)**n*q**(n*n)*qp(q, q*q, n)/qp(-q*q, q*q, n)**2)
    A2 = lambda q: ser(lambda n: q**((n + 1)**2)*qp(-q, q*q, n)/qp(q, q*q, n + 1)**2)
    B2 = lambda q: ser(lambda n: q**(n*(n + 1))*qp(-q*q, q*q, n)/qp(q, q*q, n + 1)**2)
    KK = 40
    th = lambda t, j: sum(t**(-n*n) for n in range(-j, j + 1))
    psi = lambda t, j: sum((-1)**n*t**(-n*(n + 1)) for n in range(0, j + 1))
    Sth = lambda t: sum((-1)**k*t**(2*k*k + 3*k + 1)*th(t, k)/(qp(t*t, t*t, k)*(1 + t**(2*k + 1))) for k in range(KK))
    def Om0(t, rt):
        Bo = (B2(rt) - B2(-rt))/(2*rt)
        return (mu2(t*t) - 4*A2(-t*t) - 4*t*Bo)/(4*qp(-t, t*t)**2)
    def q0(t): return matrix([-sum((-1)**j*t**(2*j*j + j)*psi(t, j - 1)/qp(t*t, t*t, j) for j in range(KK)), t*t*sum((-1)**j*t**(2*j*j + 3*j)*psi(t, j)/qp(t*t, t*t, j) for j in range(KK))])
    print(f"(b) numerics, {mp.dps} digits")
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau)
        G = lambda t, rt: q0(t)/qp(-t, t*t) + Om0(t, rt)/2*Vp(t)
        GR = G(R, exp(-pi*I*tau/2)); GP = G(P, exp(pi*I/(2*tau)))
        Wst = Om0(R, exp(-pi*I*tau/2)) + Sth(R)/(qp(-R, R*R)*qp(R*R, R*R))
        old = tails(R, W.EPSP)/2*Vm(R) + Wst/2*Vp(R)
        Q = Pt(tau)
        print(f"   tau = {nstr(tau, 3)}:  |G* - ((t/2) V- + (W*/2) V+)| = {W.mx(GR - old)};  |G* - N - M G*'| = {W.mx(GR - Q.N - Q.M*GP)}", flush=True)

if __name__ == "__main__":
    if "a" in parts: exact_part()
    if "b" in parts: num_part()
