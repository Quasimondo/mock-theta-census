"""Addendum v61: proof of the identity (I2) of v59 by a Wronskian with sources; consequences for S1.
   Base p = -t, Q = p^2.  n_i = sum_j p^(2j^2+(2i+1)j)/(Q;Q)_j;  for weights g:  N_i[g] = sum_j p^(2j^2+(2i+1)j) g_j/(Q;Q)_j.
   theta_j = sum_{|n|<=j} (-1)^n p^(-n^2),   psi_j = sum_{n=0}^{j} (-1)^n p^(-n(n+1))  (psi_(-1) = 0),   Pi = (p;p^2)_inf.
   Ups_i = N_i[theta_j],   Psi_i = N_i[psi_(j+i-1)],   L(Y)_i = Y_i - Y_(i+1) - p^(2i+3) Y_(i+2).
   Lemma P15:  L(n) = 0,   L(Ups)_i = tau_i = -2 p^(2i+2) (Q;Q)_inf/(Q;Q)_(i+1),   L(Psi)_i = sigma_i = -(-1)^i p^(-i(i+1)) Pi.
   Lemma P16:  for W_i = Y_i Psi_(i+1) - Y_(i+1) Psi_i with L(Y) = rho:   W_0 = sum_{i<I} (-1)^i p^(i^2+2i) [rho_i Psi_(i+1) - sigma_i Y_(i+1)] + (-1)^I p^(I^2+2I) W_I.
   (Z):        sum_k (-1)^k p^(k^2+2k) Psi_k/(Q;Q)_k = 0.
   Theorem 44: (I2-)  n_0 Psi_1 - n_1 Psi_0 = Pi sum_k p^(2k^2+3k)/((Q;Q)_k (1 - p^(2k+1)))  [= t-tails/p by Theorem 42]
               (I2+)  N_0[theta_j] Psi_1 - N_1[theta_(j+1)] Psi_0 = Pi sum_k p^(2k^2+3k) theta_k/((Q;Q)_k (1 - p^(2k+1)))
 (a) exact integer power series (default to p^600):  (I2-), p times (I2+), and (Z) in the grouped form
 (b) numerics (30 digits) at three p:  Lemma P15 for i = 0..5,  Lemma P16 for Y = n and Y = Ups with I = 7,  (Z)
 (c) numerics (22 digits) at three tau:  n+ + rho+ n+' = 0;  N = G*(R) - M G*(P) with G* = (t/2) V- + (W*/2) V+,
       W* = [mu(t^2) - 4A(-t^2) - 4t B_odd(t)]/(4 (-t;t^2)_inf^2) + S[theta]/((-t;t^2)_inf (t^2;t^2)_inf);   W* - W (the identity (I4), open)
Usage: python3 w1_wronskian.py [a b c] [order]"""
import sys, os
args = sys.argv[1:]
NN = int([a for a in args if a.isdigit()][0]) if any(a.isdigit() for a in args) else 600
parts = [a for a in args if a in ("a", "b", "c")] or ["a", "b", "c"]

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
    KM = 2
    while KM*KM <= 2*NN + 8: KM += 1
    iden = [one()]
    for j in range(1, KM + 3): iden.append(mul(iden[-1], inv(f1(-1, 2*j))))
    def ssum(gen):
        out = [0]*(NN + 1)
        for (e, j, sg) in gen:
            assert e >= 0
            if e <= NN:
                for i in range(NN + 1 - e): out[e + i] += sg*iden[j][i]
        return out
    rng = range(KM + 2)
    Pi = one()
    for j in range(1, NN + 1, 2): Pi = mul(Pi, f1(-1, j))
    n0 = ssum((2*j*j + j, j, 1) for j in rng); n1 = ssum((2*j*j + 3*j, j, 1) for j in rng)
    Psi0 = ssum((2*j*j + j - n*(n + 1), j, (-1)**n) for j in rng for n in range(0, j))
    Psi1 = ssum((2*j*j + 3*j - n*(n + 1), j, (-1)**n) for j in rng for n in range(0, j + 1))
    Th0 = ssum((2*j*j + j - n*n, j, (-1)**n) for j in rng for n in range(-j, j + 1))
    pTh1 = ssum((2*j*j + 3*j + 1 - n*n, j, (-1)**n) for j in rng for n in range(-j - 1, j + 2))          # p N_1[theta_(j+1)]
    def rhs(weight):
        out = [0]*(NN + 1)
        for k in rng:
            num = [0]*(NN + 1)
            for e, sg in weight(k):
                x = 2*k*k + 3*k - e
                if 0 <= x <= NN: num[x] += sg
            if any(num):
                y = mul(mul(num, iden[k]), inv(f1(-1, 2*k + 1)))
                out = [a + b for a, b in zip(out, y)]
        return mul(out, Pi)
    Rm = rhs(lambda k: [(0, 1)]); Rp = rhs(lambda k: [(n*n, (-1)**n) for n in range(-k, k + 1)])
    lm = [a - b for a, b in zip(mul(n0, Psi1), mul(n1, Psi0))]
    lp = [a - b for a, b in zip(([0] + mul(Th0, Psi1))[:NN + 1], mul(pTh1, Psi0))]                          # p (I2+)
    print(f"(a) exact power series to p^{NN}:  (I2-): {lm == Rm};  p (I2+): {lp == ([0] + Rp)[:NN + 1]}")
    # (Z) grouped by s = j + k: the inner sum over j of [s;j]_Q (-1)^j Q^(j(j-1)/2) must vanish for s >= 1 (polynomials in p)
    def pm(a, b):
        r = {}
        for i, x in a.items():
            for j, y in b.items(): r[i + j] = r.get(i + j, 0) + x*y
        return {k: v for k, v in r.items() if v}
    def pa(a, b, s=1):
        r = dict(a)
        for k, v in b.items(): r[k] = r.get(k, 0) + s*v
        return {k: v for k, v in r.items() if v}
    T = [[{0: 1}]]
    for N in range(30):
        T.append([pa(pm({2*m: 1}, T[N][m]) if m <= N else {}, T[N][m - 1] if m >= 1 else {}) for m in range(N + 2)])
    okz = True
    for s in range(1, 31):
        tot = {}
        for j in range(s + 1): tot = pa(tot, pm(T[s][j], {j*(j - 1): 1}), (-1)**j)
        okz &= (tot == {})
    print(f"    (Z): sum_j [s;j]_Q (-1)^j Q^(j(j-1)/2) = 0 for 1 <= s <= 30: {okz}")

def num_b():
    from mpmath import mp, mpf, mpc, qp, nstr
    mp.dps = 30
    KK = 60
    print(f"(b) numerics, {mp.dps} digits")
    for p in [mpf("0.3"), mpc("-0.2", "0.35"), mpc("0.45", "-0.3")]:
        Q = p*p; Pi = qp(p, Q); Qi = qp(Q, Q)
        th = lambda j: sum((-1)**n*p**(-n*n) for n in range(-j, j + 1))
        ps = lambda j: sum((-1)**n*p**(-n*(n + 1)) for n in range(0, j + 1))
        N_ = lambda i, g: sum(p**(2*j*j + (2*i + 1)*j)*g(j)/qp(Q, Q, j) for j in range(KK))
        n = lambda i: N_(i, lambda j: 1); Ups = lambda i: N_(i, th); Psi = lambda i: N_(i, lambda j: ps(j + i - 1))
        L = lambda Y, i: Y(i) - Y(i + 1) - p**(2*i + 3)*Y(i + 2)
        tau = lambda i: -2*p**(2*i + 2)*Qi/qp(Q, Q, i + 1); sig = lambda i: -(-1)**i*p**(-i*(i + 1))*Pi
        d15 = max(max(abs(L(n, i)), abs(L(Ups, i) - tau(i))/abs(tau(i)), abs(L(Psi, i) - sig(i))/abs(sig(i))) for i in range(6))
        I7 = 7
        def w16(Y, rho):
            W = lambda i: Y(i)*Psi(i + 1) - Y(i + 1)*Psi(i)
            return abs(W(0) - sum((-1)**i*p**(i*i + 2*i)*(rho(i)*Psi(i + 1) - sig(i)*Y(i + 1)) for i in range(I7)) - (-1)**I7*p**(I7*I7 + 2*I7)*W(I7)), abs(p**(I7*I7 + 2*I7)*W(I7))
        a1, b1 = w16(n, lambda i: 0); a2, b2 = w16(Ups, tau)
        Z = sum((-1)**k*p**(k*k + 2*k)*Psi(k)/qp(Q, Q, k) for k in range(25))
        print(f"   p = {nstr(p, 3)}: Lemma P15 (relative, i <= 5) {nstr(d15, 3)};  Lemma P16 with I = 7: Y = n {nstr(a1, 3)} (boundary term {nstr(b1, 3)}), Y = Ups {nstr(a2, 3)} (boundary term {nstr(b2, 3)});  (Z) {nstr(abs(Z), 3)}", flush=True)

def num_c():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "v57"))
    from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp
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
    Sth = lambda t: sum((-1)**k*t**(2*k*k + 3*k + 1)*th(t, k)/(qp(t*t, t*t, k)*(1 + t**(2*k + 1))) for k in range(KK))
    def Wstar(t, rt):                      # rt = t^(1/2) on the branch of the caller
        Bo = (B2(rt) - B2(-rt))/(2*rt)
        return (mu2(t*t) - 4*A2(-t*t) - 4*t*Bo)/(4*qp(-t, t*t)**2) + Sth(t)/(qp(-t, t*t)*qp(t*t, t*t))
    Wv57 = lambda t: tails(t, W.EPS) + qp(-t, t*t)*(mu2(-t)/4 - A2(t))
    print(f"(c) numerics, {mp.dps} digits")
    for tau in [mpc("0.3", "-0.6"), mpc("-0.2", "-0.5"), mpc("0.7", "-0.9")]:
        R = exp(-pi*I*tau); P = exp(pi*I/tau)
        Q = Pt(tau); nn = Q.comp(Q.N); nnp = lu = None
        from mpmath import lu_solve, matrix
        Ap = matrix([[Vp(P)[0], Vm(P)[0]], [Vp(P)[1], Vm(P)[1]]]); npr = lu_solve(Ap, Q.Np)
        rpp = Q.rp                                                   # rho+ at tau
        dT = abs(nn[0] + rpp*npr[0])
        ws = lambda t, rt: Wstar(t, rt)
        WR = ws(R, exp(-pi*I*tau/2)); WP = ws(P, exp(pi*I/(2*tau)))
        G = lambda t, w: tails(t, W.EPSP)/2*Vm(t) + w/2*Vp(t)
        d = G(R, WR) - Q.N - Q.M*G(P, WP)
        print(f"   tau = {nstr(tau, 3)}:  |n+ + rho+ n+'| = {nstr(dT, 3)};  |G* - N - M G*'| = {W.mx(d)};  |W* - W| at R, P: {nstr(abs(WR - Wv57(R)), 3)}, {nstr(abs(WP - Wv57(P)), 3)}", flush=True)

if __name__ == "__main__":
    if "a" in parts: exact_part()
    if "b" in parts: num_b()
    if "c" in parts: num_c()
