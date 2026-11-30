"""Addendum v60: proofs of three of the five identities of v59.
   Base p = -t.  h(z) = sum_m z^m p^(m(m+1)/2)/(p^2;p^2)_m;  A1(t) = h(-1), B1(t) = h(1), A0(t) = h(-1/p), B0(t) = h(1/p).
   n_i = sum_j p^(2j^2+(2i+1)j)/(p^2;p^2)_j  (n_0 = N(t), n_1 = N(t^3) of v59).
 (a) exact (integer power series to p^600, polynomials in p for the finite identities):
   signs:      eps_m (-1)^(m(m+1)/2) = (-1)^m,  eps'_m (-1)^(m(m+1)/2) = 1,  eps'_m (-1)^(m(m-1)/2) = (-1)^m,  eps_m (-1)^(m(m-1)/2) = 1
   Lemma P14:  (-p;p)_inf sum_m c_m p^(m(m+1)/2)/(p^2;p^2)_m = sum_N p^(N(N+1)/2) G_N/(p;p)_N,  G_N = sum_m [N;m]_p c_m     (for c_m = 1, (-1)^m, (-1)^(m-1) w_m)
   Gauss:      sum_m [N;m]_p (-1)^m = (p;p^2)_(N/2) for even N, 0 for odd N;   sum_m [N;m]_p (-1)^m p^(-m) (-1)^N p^N ... see (P0) in the text
   (F3):       w_m = p^(m(m-1)/2) sum_{n<m} p^(-n(n+1)/2);  w_(m+1) = 1 + p^m w_m;  sum_m [N;m]_p (-1)^(m-1) w_m = (p;p^2)_j for N = 2j+1, 0 for even N     (N <= 40)
   (I3) in base p:  sum_k p^(2k^2+3k+1)/((p^2;p^2)_k (1 - p^(2k+1))) = t-tails/(p;p^2)_inf
   (I2-):      n_0 sum_j p^(2j^2+3j) psi_j/(p^2;p^2)_j - n_1 sum_j p^(2j^2+j) psi_(j-1)/(p^2;p^2)_j = t-tails/p,   psi_j = sum_{n<=j} (-1)^n p^(-n(n+1))   (open; what S1 still needs)
 (b) numerics (22 digits, three tau):  the entries M12, M11 of v39 in the two forms used in the proof of (I1):
   Theorem 37 with Lemma P12:  I(a1/b) = (b/2) R^(1/4) P^(-1/4) [n0(P) Th1(R) - c n0(R) Th1(P)]/(P^2;P^2),   I((a1-1)/b) = (b/2) R^(1/4) P^(3/4) [c n0(R) Th2(P) - n1(P) Th1(R)]/(P^2;P^2)
   Theorem 20 (Proposition T): M12 = K [A1(P) B1(R) - i A1(R) B1(P)],  M11 = -i K P [A1(R) B0(P) - i B1(R) A0(P)],  K = -(c/2) R^(1/6) P^(-7/6)
Usage: python3 p1_proofs.py [a b] [order]"""
import sys, os
args = sys.argv[1:]
NN = int([a for a in args if a.isdigit()][0]) if any(a.isdigit() for a in args) else 600
parts = [a for a in args if a in ("a", "b")] or ["a", "b"]
EPS = (1, 1, -1, -1); EPSP = (1, -1, -1, 1)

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
def lin(*terms):
    out = [0]*(NN + 1)
    for cf, a in terms:
        for i, x in enumerate(a): out[i] += cf*x
    return out
# polynomials in p as dicts {exponent: coefficient} (exponents may be negative)
def pmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items(): r[i + j] = r.get(i + j, 0) + x*y
    return {k: v for k, v in r.items() if v}
def padd(a, b, s=1):
    r = dict(a)
    for k, v in b.items(): r[k] = r.get(k, 0) + s*v
    return {k: v for k, v in r.items() if v}
def qbin_table(Nmax):                       # [N;m]_p by the q-Pascal rule [N+1;m] = [N;m-1] + p^m [N;m]
    T = [[{0: 1}]]
    for N in range(Nmax):
        row = []
        for m in range(N + 2):
            x = {}
            if m >= 1: x = padd(x, T[N][m - 1])
            if m <= N: x = padd(x, pmul({m: 1}, T[N][m]))
            row.append(x)
        T.append(row)
    return T

def exact_part():
    print(f"(a) exact")
    s1 = all(EPS[m % 4]*(-1)**(m*(m + 1)//2) == (-1)**m and EPSP[m % 4]*(-1)**(m*(m + 1)//2) == 1 and EPSP[m % 4]*(-1)**(m*(m - 1)//2) == (-1)**m and EPS[m % 4]*(-1)**(m*(m - 1)//2) == 1 for m in range(40))
    print(f"   signs (m < 40): {s1}")
    Nmax = 40; T = qbin_table(Nmax)
    w = [{}]
    for m in range(Nmax + 1): w.append(padd({0: 1}, pmul({m: 1}, w[m])))          # w_(m+1) = 1 + p^m w_m
    wdef = lambda m: {k: v for k, v in {m*(m - 1)//2 - n*(n + 1)//2: 1 for n in range(m)}.items()}
    okw = all(w[m] == wdef(m) for m in range(Nmax + 1))
    def odd_poch(j):
        r = {0: 1}
        for i in range(j): r = pmul(r, {0: 1, 2*i + 1: -1})
        return r
    okg = True; okf = True
    for N in range(Nmax + 1):
        g = {}; f = {}
        for m in range(N + 1):
            g = padd(g, T[N][m], (-1)**m); f = padd(f, pmul(T[N][m], w[m]), -(-1)**m)
        okg &= (g == (odd_poch(N//2) if N % 2 == 0 else {})); okf &= (f == (odd_poch((N - 1)//2) if N % 2 == 1 else {}))
    print(f"   w_m from the recurrence = its definition (m <= {Nmax}): {okw};  Gauss (N <= {Nmax}): {okg};  (F3) (N <= {Nmax}): {okf}")
    # power series in p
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
    podd = one(); pall = one()                                # (p;p^2)_inf, (-p;p)_inf
    for j in range(1, NN + 1, 2): podd = mul(podd, f1(-1, j))
    for j in range(1, NN + 1): pall = mul(pall, f1(1, j))
    print(f"   power series to p^{NN}:  (p;p^2)_inf (-p;p)_inf = 1: {mul(podd, pall) == one()}")
    hm = ssum((m*(m + 1)//2, m, (-1)**m) for m in rng); hmp = ssum((m*(m - 1)//2, m, (-1)**m) for m in rng)
    n0 = ssum((2*j*j + j, j, 1) for j in rng); n1 = ssum((2*j*j + 3*j, j, 1) for j in rng)
    print(f"   (P) in base p:  h(-1) = (p;p^2) n_0: {hm == mul(podd, n0)};  h(-1/p) = p (p;p^2) n_1: {hmp == ([0] + mul(podd, n1))[:NN + 1]}")
    tt = ssum((mm*mm - n*(n + 1)//2, mm, -(-1)**mm) for n in rng for mm in range(n + 1, KM + 3))        # the tail series t(t) at t = -p
    tw = ssum((m*(m + 1)//2 + l*m - l*(l + 1)//2, m, -(-1)**m) for m in range(1, KM + 3) for l in range(m))
    L3 = [0]*(NN + 1)
    for k in rng:
        e = 2*k*k + 3*k + 1
        if e <= NN:
            x = mul(iden[k], inv(f1(-1, 2*k + 1)))
            for i in range(NN + 1 - e): L3[e + i] += x[i]
    print(f"   t-tails = - sum (-1)^m p^(m(m+1)/2) w_m/(p^2;p^2)_m: {tt == tw};  (I3): sum p^(2k^2+3k+1)/((p^2;p^2)_k (1 - p^(2k+1))) = t-tails/(p;p^2): {L3 == mul(tt, pall)}        t-tails = {tt[:12]} ...")
    X1 = ssum((2*j*j + j - n*(n + 1), j, (-1)**n) for j in rng for n in range(0, j))                    # sum p^(2j^2+j) psi_(j-1)/(p^2;p^2)_j
    X2 = ssum((2*j*j + 3*j - n*(n + 1), j, (-1)**n) for j in rng for n in range(0, j + 1))              # sum p^(2j^2+3j) psi_j/(p^2;p^2)_j
    lhs = lin((1, mul(n0, X2)), (-1, mul(n1, X1)))
    print(f"   (I2-): n_0 sum p^(2j^2+3j) psi_j/(p^2;p^2)_j - n_1 sum p^(2j^2+j) psi_(j-1)/(p^2;p^2)_j = t-tails/p: {lhs[:NN] == tt[1:]}   (not proved)")

def numeric_part():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp
    import w1_twist as W
    from w1_twist import BelowY, H, I, Pt
    import twist
    mp.dps = 22
    KK = 40
    print(f"(b) numerics, {mp.dps} digits: |I(a1/b) - form|, |I((a1-1)/b) - form| (relative), |M12 - form|, |M11 - form|")
    def n0(t): return sum((-1)**j*t**(2*j*j + j)/qp(t*t, t*t, j) for j in range(KK))
    def n1(t): return sum((-1)**j*t**(2*j*j + 3*j)/qp(t*t, t*t, j) for j in range(KK))
    def th(t, j): return sum(t**(-n*n) for n in range(-j, j + 1))
    def Th1(t): return sum((-1)**j*t**(2*j*j + j)*th(t, j)/qp(t*t, t*t, j) for j in range(KK))
    def Th2(t): return sum((-1)**j*t**(2*j*j + 3*j)*th(t, j + 1)/qp(t*t, t*t, j) for j in range(KK))
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau); c = exp(I*pi/4)/sqrt(tau)
        Rp = lambda a: exp(-pi*I*tau*a); Pp = lambda a: exp(pi*I*a/tau)
        B = BelowY(tau, -tau/2); b = B.b; a1 = (1 + tau)/2; ev = qp(P*P, P*P)
        I1 = B.I_formula(a1); I0 = B.I_formula(a1 - 1)
        f1_ = b/2*Rp(mpf(1)/4)*Pp(-mpf(1)/4)*(n0(P)*Th1(R) - c*n0(R)*Th1(P))/ev
        f0_ = b/2*Rp(mpf(1)/4)*Pp(mpf(3)/4)*(c*n0(R)*Th2(P) - n1(P)*Th1(R))/ev
        Q = Pt(tau); K = -(c/2)*Rp(mpf(1)/6)*Pp(-mpf(7)/6)
        A1 = lambda t: twist.nahm(t, W.EPS, 1); B1 = lambda t: twist.nahm(t, W.EPSP, 1); A0 = lambda t: twist.nahm(t, W.EPSP, -1); B0 = lambda t: twist.nahm(t, W.EPS, -1)
        m12 = K*(A1(P)*B1(R) - I*A1(R)*B1(P)); m11 = -I*K*P*(A1(R)*B0(P) - I*B1(R)*A0(P))
        print(f"   tau = {nstr(tau, 3)}: {nstr(abs(I1 - f1_)/abs(I1), 3)}, {nstr(abs(I0 - f0_)/abs(I0), 3)}, {nstr(abs(Q.M[0, 1] - m12), 3)}, {nstr(abs(Q.M[0, 0] - m11), 3)}", flush=True)

if __name__ == "__main__":
    if "a" in parts: exact_part()
    if "b" in parts: numeric_part()
