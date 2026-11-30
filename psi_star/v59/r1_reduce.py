"""Addendum v59: Observations S1, S2 of v57 reduced to power-series identities in one variable.
   Im tau < 0;  R = e^(-pi i tau),  P = e^(pi i/tau) (the R-tilde of v57);  c = e^(pi i/4) tau^(-1/2);  nu b = i R^(-1/24) P^(1/24).
   Signs eps = (+,+,-,-), eps' = (+,-,-,+);  A1, B1 = sum eps_m, eps'_m t^(m(m+1)/2)/(t^2;t^2)_m;  A0, B0 = sum eps'_m, eps_m t^(m(m-1)/2)/(t^2;t^2)_m;
   V+ = (A1, t A0), V- = (B1, -t B0);  N3(v) = sum_j (-1)^j t^(2j^2) v^j/(t^2;t^2)_j at v = t, t^3 (the N_Q(-R), N_Q(-R^3) of v57).
   Partial sums:  theta_j = sum_{|n|<=j} t^(-n^2),   psi_j = sum_{n=0}^{j} (-1)^n t^(-n(n+1))  (psi_{-1} = 0).
   rho-sums:      S[g] = sum_k (-1)^k t^(2k^2+3k+1) g_k/((t^2;t^2)_k (1 + t^(2k+1)))      (= (t^2;t^2)_inf sum_k rho_k t^(k^2) g_k with the rho_k(-1) of v56)
   tails:         t(t) = - sum_n eps'_n t^(-n(n+1)/2) sum_{m>n} t^(m^2)/(t^2;t^2)_m,   s0 the same with eps.
 (a) exact power series (default to t^600):
   (P)   A1 = (-t;t^2)_inf N3(t),  A0 = -t (-t;t^2)_inf N3(t^3),  A1 B0 + A0 B1 = 2
   (I1)  sum_j (-1)^j t^(2j^2+j) theta_j/(t^2;t^2)_j = phi B1/(-t;t^2)_inf,     sum_j (-1)^j t^(2j^2+3j+1) theta_(j+1)/(t^2;t^2)_j = phi B0/(-t;t^2)_inf     (phi = sum t^(n^2))
   (I2)  the vector q0 = ( - sum_j (-1)^j t^(2j^2+j) psi_(j-1)/(t^2;t^2)_j ,  t^2 sum_j (-1)^j t^(2j^2+3j) psi_j/(t^2;t^2)_j )  equals
         (1/2) [S[theta]/(t^2;t^2)_inf] V+  +  (1/2) t(t) (-t;t^2)_inf V-
   (I3)  S[1] = - t(t)/(-t;t^2)_inf
   (I4)  4 (-t;t^2)_inf^2 Omega = mu(t^2) - 4 A(-t^2) - 4 t B_odd(t),   Omega = s0 + (-t;t^2)_inf (mu(-t)/4 - A(t)) - S[theta]/((-t;t^2)_inf (t^2;t^2)_inf)
         (mu, A, B McIntosh's second-order functions; B(x) = B_even(x^2) + x B_odd(x^2))
 (b) numerics (22 digits, three tau):
   Lemma P12:   mu((j + 1/2) tau) = (1/2) R^((j+1/2)^2) [ (i tau)^(-1/2) + i theta_j(R) ],  j = 0, 1, 2
   Theorem 40:  N = nu b { Lam n(R) - i q0(R)/(-P;P^2)_inf + C(P) i R^(1/4) q1(R) }  against N of Theorem 38  (v57: NM_formula)
   (M):         mu(1/2; tau) = H0(tau) - i c H0(-1/tau),   H0 = R^(-1/4) [mu(R^2) - 4 A(-R^2) - 4 R B_odd(R)]/8
   the closed forms  n- = [t(R) - rho- t(P)]/2,  n+ = [W(R) - rho+ W(P)]/2,  W = s0 + (-t;t^2)_inf (mu(-t)/4 - A(t))
Usage: python3 r1_reduce.py [a b] [order]"""
import sys, os
args = sys.argv[1:]
NN = int([a for a in args if a.isdigit()][0]) if any(a.isdigit() for a in args) else 600
parts = [a for a in args if a in ("a", "b")] or ["a", "b"]
EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)

# ---------- exact power series ----------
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
def one(): return [1] + [0]*NN
def f1(s, j):
    r = one()
    if 1 <= j <= NN: r[j] += s
    return r
def shift(a, k): return ([0]*k + a)[:NN + 1]
def lin(*terms):
    out = [0]*(NN + 1)
    for cf, a in terms:
        for i, x in enumerate(a): out[i] += cf*x
    return out
def series_part():
    KM = 2
    while KM*KM <= 2*NN + 8: KM += 1
    iden = [one()]                                           # 1/(t^2;t^2)_j
    for j in range(1, KM + 3): iden.append(mul(iden[-1], inv(f1(-1, 2*j))))
    def ssum(gen):                                           # sum of  sg t^e/(t^2;t^2)_j
        out = [0]*(NN + 1)
        for (e, j, sg) in gen:
            if 0 <= e <= NN:
                for i in range(NN + 1 - e): out[e + i] += sg*iden[j][i]
        return out
    rng = range(KM + 2)
    A1 = ssum((m*(m + 1)//2, m, EPS[m % 4]) for m in rng); A0 = ssum((m*(m - 1)//2, m, EPSP[m % 4]) for m in rng)
    B1 = ssum((m*(m + 1)//2, m, EPSP[m % 4]) for m in rng); B0 = ssum((m*(m - 1)//2, m, EPS[m % 4]) for m in rng)
    N1 = ssum((2*j*j + j, j, (-1)**j) for j in rng); N3 = ssum((2*j*j + 3*j, j, (-1)**j) for j in rng)
    odd = one(); even = one()
    for j in range(1, NN + 1, 2): odd = mul(odd, f1(1, j))
    for j in range(2, NN + 1, 2): even = mul(even, f1(-1, j))
    iodd = inv(odd)
    phi = [0]*(NN + 1)
    for n in range(-KM, KM + 1):
        if n*n <= NN: phi[n*n] += 1
    ok = lambda x, y: x == y
    print(f"(a) exact power series to t^{NN}")
    print(f"   (P)  A1 = (-t;t^2) N3(t): {ok(A1, mul(odd, N1))};  A0 = -t (-t;t^2) N3(t^3): {ok(A0, [-x for x in shift(mul(odd, N3), 1)])};  A1 B0 + A0 B1 = 2: {ok(lin((1, mul(A1, B0)), (1, mul(A0, B1))), lin((2, one())))}")
    # (I1)
    L1 = ssum((2*j*j + j - n*n, j, (-1)**j) for j in rng for n in range(-j, j + 1))
    L2 = ssum((2*j*j + 3*j + 1 - n*n, j, (-1)**j) for j in rng for n in range(-j - 1, j + 2))
    print(f"   (I1) sum (-1)^j t^(2j^2+j) theta_j/(t^2;t^2)_j = phi B1/(-t;t^2): {ok(L1, mul(mul(phi, B1), iodd))};  sum (-1)^j t^(2j^2+3j+1) theta_(j+1)/(t^2;t^2)_j = phi B0/(-t;t^2): {ok(L2, mul(mul(phi, B0), iodd))}")
    # tails
    tt = ssum((mm*mm - n*(n + 1)//2, mm, -EPSP[n % 4]) for n in rng for mm in range(n + 1, KM + 3))
    s0 = ssum((mm*mm - n*(n + 1)//2, mm, -EPS[n % 4]) for n in rng for mm in range(n + 1, KM + 3))
    # rho-sums
    def S(weight):                                           # weight(k) -> list of exponents e (terms t^(-e))
        out = [0]*(NN + 1)
        for k in rng:
            num = [0]*(NN + 1)
            for e in weight(k):
                x = 2*k*k + 3*k + 1 - e
                if 0 <= x <= NN: num[x] += (-1)**k
            if any(num): out = lin((1, out), (1, mul(mul(num, iden[k]), inv(f1(1, 2*k + 1)))))
        return out
    S1 = S(lambda k: [0]); Sth = S(lambda k: [n*n for n in range(-k, k + 1)])
    print(f"   (I3) S[1] = -t/(-t;t^2): {ok(S1, [-x for x in mul(tt, iodd)])}        t = {tt[:16]} ...")
    # (I2)
    q01 = ssum((2*j*j + j - n*(n + 1), j, -(-1)**(j + n)) for j in rng for n in range(0, j))
    q02 = ssum((2*j*j + 3*j + 2 - n*(n + 1), j, (-1)**(j + n)) for j in rng for n in range(0, j + 1))
    ieven = inv(even); al = mul(Sth, ieven); be = mul(tt, odd)
    r1 = lin((1, mul(al, A1)), (1, mul(be, B1))); r2 = lin((1, shift(mul(al, A0), 1)), (-1, shift(mul(be, B0), 1)))
    print(f"   (I2) q0 = (1/2)[S[theta]/(t^2;t^2)] V+ + (1/2) t (-t;t^2) V-:  first component {ok(lin((2, q01)), r1)}, second {ok(lin((2, q02)), r2)}")
    # (I4)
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
                p = mul(num, inv(den))
                for i in range(NN + 1 - e): out[e + i] += sg*p[i]
            n += 1
    sq = lambda a: mul(a, a)
    neg = lambda a: [(-1)**i*x for i, x in enumerate(a)]
    def dil2(a):
        r = [0]*(NN + 1)
        for i, x in enumerate(a):
            if 2*i <= NN: r[2*i] = x
        return r
    smu = qser(lambda n: ((-1)**n, n*n, poch(1, 1, 2, n), sq(poch(-1, 2, 2, n))))
    sA = qser(lambda n: (1, (n + 1)**2, poch(-1, 1, 2, n), sq(poch(1, 1, 2, n + 1))))
    sB = qser(lambda n: (1, n*(n + 1), poch(-1, 2, 2, n), sq(poch(1, 1, 2, n + 1))))
    # B_odd to order NN needs B to order 2NN+1: recompute B at double order through the odd part of B(x) built at order NN in x^2 is not available; use B to NN and compare to NN//2
    W4 = lin((4, s0), (1, mul(odd, lin((1, neg(smu)), (-4, sA)))))
    Om4 = lin((1, W4), (-4, mul(mul(Sth, ieven), iodd)))
    lhs = mul(sq(odd), Om4)
    Bo = [sB[2*i + 1] for i in range((NN - 1)//2 + 1)]; half = len(Bo) - 1
    rhs = lin((1, dil2(smu)), (-4, dil2(neg(sA))), (-4, shift(Bo + [0]*(NN + 1 - len(Bo)), 1)))
    print(f"   (I4) 4 (-t;t^2)^2 Omega = mu(t^2) - 4A(-t^2) - 4 t B_odd(t)  (to t^{half}): {lhs[:half + 1] == rhs[:half + 1]}        left side = {lhs[:10]} ...")

# ---------- numerics ----------
def numeric_part():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp
    import w1_twist as W
    from w1_twist import BelowY, H, I, Pt, tails, Vp, Vm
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
    def NQ(t, v): return sum((-1)**j*t**(2*j*j)*v**j/qp(t*t, t*t, j) for j in range(KK))
    def th(t, j): return sum(t**(-n*n) for n in range(-j, j + 1))
    def psi(t, j): return sum((-1)**n*t**(-n*(n + 1)) for n in range(0, j + 1))
    def Srho(t, g): return sum((-1)**k*t**(2*k*k + 3*k + 1)*g(k)/(qp(t*t, t*t, k)*(1 + t**(2*k + 1))) for k in range(KK))
    print(f"(b) numerics, {mp.dps} digits")
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau); c = exp(I*pi/4)/sqrt(tau)
        Rp = lambda a: exp(-pi*I*tau*a); Pp = lambda a: exp(pi*I*a/tau)
        B = BelowY(tau, -tau/2)
        d12 = max(abs(B.mu((j + H)*tau) - Rp((j + H)**2)*(1/sqrt(I*tau) + I*th(R, j))/2) for j in range(3))
        # Theorem 40
        oddP = qp(-P, P*P); evP = qp(P*P, P*P)
        S1P = Srho(P, lambda k: 1)/evP; SthP = Srho(P, lambda k: th(P, k))/evP          # sum_k rho_k P^(k^2) g_k
        CP = -I*Pp(-mpf(1)/4)*S1P
        Lam = -I*Rp(mpf(1)/4)*B.mu(H)/oddP - c*Rp(mpf(1)/4)*Pp(-mpf(1)/4)*SthP/2 + Rp(mpf(1)/4)*Pp(-mpf(1)/4)*S1P/2
        n = matrix([NQ(R, R), -R*R*NQ(R, R**3)])
        q0 = matrix([-sum((-1)**j*R**(2*j*j + j)*psi(R, j - 1)/qp(R*R, R*R, j) for j in range(KK)), R*R*sum((-1)**j*R**(2*j*j + 3*j)*psi(R, j)/qp(R*R, R*R, j) for j in range(KK))])
        q1 = matrix([sum((-1)**j*R**(2*j*j + j)*(th(R, j) - 1)/qp(R*R, R*R, j) for j in range(KK)), -R*R*sum((-1)**j*R**(2*j*j + 3*j)*(th(R, j + 1) - 1)/qp(R*R, R*R, j) for j in range(KK))])/2
        nub = I*Rp(-mpf(1)/24)*Pp(mpf(1)/24)
        N40 = nub*(Lam*n - I*q0/oddP + CP*I*Rp(mpf(1)/4)*q1)
        Q = Pt(tau); d40 = max(abs(N40[0] - Q.N[0]), abs(N40[1] - Q.N[1]))
        # (M)
        def H0(t):
            r = exp(-pi*I*t); x = exp(-pi*I*t/2)
            Bo = (B2(x) - B2(-x))/(2*x)
            return exp(pi*I*t/4)*(mu2(r*r) - 4*A2(-r*r) - 4*r*Bo)/8
        dM = abs(B.mu(H) - H0(tau) + I*c*H0(-1/tau))
        # closed forms
        y = lambda t: mu2(-t)/4 - A2(t)
        Wf = lambda t: tails(t, W.EPS) + qp(-t, t*t)*y(t)
        nn = Q.comp(Q.N)
        dm = abs(nn[1] - (tails(R, W.EPSP) - Q.rm*tails(P, W.EPSP))/2); dp = abs(nn[0] - (Wf(R) - Q.rp*Wf(P))/2)
        print(f"   tau = {nstr(tau, 3)}:  Lemma P12 {nstr(d12, 3)};  Theorem 40 {nstr(d40, 3)};  (M) {nstr(dM, 3)};  n- {nstr(dm, 3)};  n+ {nstr(dp, 3)}", flush=True)

if __name__ == "__main__":
    if "a" in parts: series_part()
    if "b" in parts: numeric_part()
