"""Addendum v73: proofs of Observations E and S3 of v72 (the sign twist at the cusp 1), and of Proposition L.
   Notation of v72 (psi_star/v72/cusp1.py):  Im x < 0, b = sqrt x, Q = e^(-2 pi i x), P = e^(pi i/x);  J, I continued (Theorem 37 of v55);
   Pf = 2^(-1/2) b^(-1) Q^(1/6) P^(1/24);  N = (c_a J(a/b))_a,  M = rows (-c_a I((a-1)/b), c_a P^(-1) I(a/b)),  a = 1/2, 1/2 + x,  c_a = i Pf e^(-pi i a);
   U+ = (h_e, -Q^(3/4) h'_o), U- = (Q^(1/4) h_o, Q h'_e);  V+-(R), t, s0, W, m: the pair of v57-v67 at R = -P.
   New here (series in Q):
     N_i[g] = sum_j (-1)^j Q^(j^2 + i j) g_j/(Q;Q)_j,   nu_i = N_i[1],
     alpha_n = sum_{m=0..n} (-1)^m Q^(-m(m+1)/2),  beta_n = sum_{m=0..n} Q^(-m(m+1)/2),   Psi_i = N_i[alpha_{j+i-1}],  Ups_i = N_i[beta_{j+i-1}],
     Lam = sum_{j>=1} (-1)^j Q^(j^2+j)/((Q;Q)_j (1 + Q^j)),   S = sum_{j>=1} (-1)^j Q^(j^2+j) beta_{j-1}/((Q;Q)_j (1 + Q^j)).
   (a) exact power series in Q (integers or rationals), order ORD:
       Lemma P37: nu_0 = (Q;Q^2) h_e,  nu_1 = (Q;Q^2) Q^(-1/4) h'_o
       Lemma P38: the recurrences of nu, Ups, Psi;  nu_0 Ups_1 - nu_1 Ups_0 = (Q;Q),  nu_0 Psi_1 - nu_1 Psi_0 = (-Q;Q)(1 + 2 Lam),  Ups_0 Psi_1 - Ups_1 Psi_0 = 2 (-Q;Q) S
       Lemma P39: kk = -(-Q;Q) Lam   (kk, ss the tail series of v72);  the finite identities behind it
       Proposition U: Ups_0 = -(Q^2;Q^2) Q^(1/4) h_o,  Ups_1 = (Q^2;Q^2) h'_e
       Theorem 66: X = S/(Q^2;Q^2) + (1/2)(Q;Q^2)^2 [ m(Q) - phi_ev/(4 (Q;Q)^3) ],  X = ss + (-Q;Q) MM
       classical: phi(u)^4 - phi(-u)^4 = 16 u psi(u^2)^4;  phi_ev = 1 + 8 sum q^k/(1+q^k)^2 + 16 sum_{n odd} q^n/(1-q^n)^2
   (b) the Appell-Lerch steps of Theorem 66, numerically (30 digits): Lemma P40, Steps A, B, the cancellation
   (c) Theorem 64 (Observation E): the steps of the proof (Theorem 20 of v30 at the modulus 1/x)
   (d) Lemma P41: Theorem 37 at a = 1/2, 1/2 + x:  N = Pf b { A n + r0 v0 + C v1 },  the column of I;  the P-side values
   (e) Theorems 65, 67:  n- = Y - (kappa-/2) t(-P),  n+ = X - (kappa+/2) W(-P),  with the Mordell law (Theorem 49 of v65), and Psi = X U+ + Y U-
Usage: python3 proofs.py [a b c d e] [ORD]"""
import sys, os
from fractions import Fraction
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72"))
args = [t for t in sys.argv[1:] if not t.isdigit()]; parts = args or ["a", "b", "c", "d", "e"]
ORD = int([t for t in sys.argv[1:] if t.isdigit()][0]) if [t for t in sys.argv[1:] if t.isdigit()] else 240

# ---------------------------------------------------------------- (a) exact series
def tools(N):
    def mul(a, b):
        r = [0]*(N + 1)
        for i, u in enumerate(a):
            if u:
                for j in range(N + 1 - i):
                    if b[j]: r[i + j] += u*b[j]
        return r
    def inv(a):
        r = [0]*(N + 1); r[0] = Fraction(1, a[0]) if a[0] != 1 else 1
        for n in range(1, N + 1): r[n] = -r[0]*sum(a[k]*r[n - k] for k in range(1, n + 1) if a[k])
        return r
    one = [1] + [0]*N
    def mono(e, c=1):
        r = [0]*(N + 1)
        if 0 <= e <= N: r[e] = c
        return r
    def sh(a, e, c=1):                       # c Q^e a  (e >= 0)
        assert e >= 0
        r = [0]*(N + 1)
        for i in range(N + 1 - e):
            if a[i]: r[i + e] = c*a[i]
        return r
    add = lambda *v: [sum(t) for t in zip(*v)]
    sub = lambda a, b: [u - w for u, w in zip(a, b)]
    sc = lambda c, a: [c*u for u in a]
    def poch(base_e, step, sign=-1):         # prod_{k>=0} (1 + sign Q^(base_e + k step))
        r = one[:]; e = base_e
        while e <= N:
            f = one[:]; f[e] += sign; r = mul(r, f); e += step
        return r
    return mul, inv, one, sh, add, sub, sc, poch

def part_a(N):
    mul, inv, one, sh, add, sub, sc, poch = tools(N)
    JM = 0
    while JM*(JM + 1)//2 <= N + 20: JM += 1          # the weighted sums start at Q^(j(j+1)/2 - const)
    JM += 2
    ip = [one[:]]                            # 1/(Q;Q)_j
    for j in range(1, 2*JM + 4):
        f = one[:]
        if j <= N: f[j] -= 1
        ip.append(mul(ip[-1], inv(f)) if j <= N else ip[-1])
    alpha = lambda n: {-(m*(m + 1)//2): (-1)**m for m in range(n + 1)}
    beta = lambda n: {-(m*(m + 1)//2): 1 for m in range(n + 1)}
    def NN(i, g, s=0):                       # Q^s N_i[g_j], g_j a dict exponent -> coefficient
        r = [0]*(N + 1)
        for j in range(JM + 1):
            for e, c in g(j).items():
                E = j*j + i*j + e + s
                assert E >= 0
                if E <= N: r = add(r, sh(ip[j], E, c*(-1)**j))
        return r
    nu = [NN(i, lambda j: {0: 1}) for i in range(6)]
    Psi = [NN(i, lambda j, i=i: alpha(j + i - 1), i*(i - 1)//2) for i in range(6)]        # Q^(i(i-1)/2) Psi_i  (power series; equal to Psi_i for i = 0, 1)
    Ups = [NN(i, lambda j, i=i: beta(j + i - 1), i*(i - 1)//2) for i in range(6)]         # Q^(i(i-1)/2) Ups_i
    he = add(*[sh(ip[2*k], k*k + k, (-1)**k) for k in range(JM)]); ho4 = add(*[sh(ip[2*k + 1], k*k + 2*k + 1, (-1)**k) for k in range(JM)])
    hpe = add(*[sh(ip[2*k], k*k, (-1)**k) for k in range(JM)]); hpo4 = add(*[sh(ip[2*k + 1], k*k + k, (-1)**k) for k in range(JM)])
    qq2 = poch(1, 2); mqq = poch(1, 1, +1); qq = poch(1, 1); q2q2 = poch(2, 2)
    print(f"(a) exact power series in Q to order {N}")
    print("   Lemma W at Q: h_e h'_e + h_o h'_o = 1:", add(mul(he, hpe), mul(ho4, hpo4)) == one)
    print("   Lemma P37: nu_0 = (Q;Q^2) h_e:", nu[0] == mul(qq2, he), ";  nu_1 = (Q;Q^2) Q^(-1/4) h'_o:", nu[1] == mul(qq2, hpo4))
    L = lambda Y, i: add(sub(Y[i], Y[i + 1]), sh(Y[i + 2], i + 1))
    Ls = lambda Y, i: add(sub(sh(Y[i], i), Y[i + 1]), Y[i + 2])            # Q^(i(i+1)/2) L(Y)_i in terms of the shifted sequence Q^(i(i-1)/2) Y_i
    okn = all(L(nu, i) == [0]*(N + 1) for i in range(4)); oku = all(Ls(Ups, i) == [0]*(N + 1) for i in range(4))
    print("   Lemma P38: L(nu)_i = 0, L(Ups)_i = 0 for i < 4:", okn, oku)
    okp = all(Ls(Psi, i) == sc(-2*(-1)**i, mqq) for i in range(4))
    print("              Q^(i(i+1)/2) L(Psi)_i = -2 (-1)^i (-Q;Q) for i < 4:", okp)
    Lam = [0]*(N + 1); S = [0]*(N + 1)
    for j in range(1, JM + 1):
        f = one[:]
        if j <= N: f[j] += 1
        base = mul(ip[j], inv(f))
        if j*j + j <= N: Lam = add(Lam, sh(base, j*j + j, (-1)**j))
        for e, c in beta(j - 1).items():
            if j*j + j + e <= N: S = add(S, sh(base, j*j + j + e, c*(-1)**j))
    w1 = sub(mul(nu[0], Ups[1]), mul(nu[1], Ups[0])); w2 = sub(mul(nu[0], Psi[1]), mul(nu[1], Psi[0])); w3 = sub(mul(Ups[0], Psi[1]), mul(Ups[1], Psi[0]))
    print("              nu_0 Ups_1 - nu_1 Ups_0 = (Q;Q):", w1 == qq, ";  nu_0 Psi_1 - nu_1 Psi_0 = (-Q;Q)(1 + 2 Lam):", w2 == mul(mqq, add(one, sc(2, Lam))),
          ";  Ups_0 Psi_1 - Ups_1 Psi_0 = 2 (-Q;Q) S:", w3 == sc(2, mul(mqq, S)))
    # the vanishing sum of Lemma P38 (iii)
    print("              sum_i Q^(i(i+1)/2) Psi_i/(Q;Q)_i = 0 (to order %d; the terms decay like Q^i):" % min(N, 90), zsum(min(N, 90)))
    # tails
    KM = JM
    def tail(n): return add(*[sh(ip[m], m*(m + 1)//2) for m in range(n + 1, 2*JM + 3)])
    ss = [0]*(N + 1); kk = [0]*(N + 1)
    for k in range(KM):
        for m in range(2*k + 1, 2*JM + 3):
            E = m*(m + 1)//2 - k*(k + 1)
            if E <= N: ss = add(ss, sh(ip[m], E, -(-1)**k))
        for m in range(2*k + 2, 2*JM + 3):
            E = m*(m + 1)//2 - (k + 1)**2
            if E <= N: kk = add(kk, sh(ip[m], E, (-1)**k))
    print("   Lemma P39: kk = -(-Q;Q) Lam:", kk == sc(-1, mul(mqq, Lam)), ";  hence nu_0 Psi_1 - nu_1 Psi_0 = 2Y = (-Q;Q) - 2 kk:", w2 == sub(mqq, sc(2, kk)))
    print("   Proposition U: Ups_0 = -(Q^2;Q^2) Q^(1/4) h_o:", Ups[0] == sc(-1, mul(q2q2, ho4)), ";  Ups_1 = (Q^2;Q^2) h'_e:", Ups[1] == mul(q2q2, hpe))
    # Theorem 66
    th4 = [0]*(N + 1); n = 0
    while n*n <= N:
        th4[n*n] += (1 if n == 0 else 2)*(-1)**n; n += 1
    lam = [0]*(N + 1); n = 0
    while (n + 1)**2 <= N:
        f = one[:]; f[2*n + 1] -= 1 if 2*n + 1 <= N else 0
        lam = add(lam, sh(inv(f), (n + 1)**2, (-1)**n)); n += 1
    MM = sc(-2, mul(lam, inv(th4)))
    X = add(ss, mul(mqq, MM))
    lam2 = one[:]; n = 1
    while n*(n + 1)//2 <= N:
        f = one[:]; f[n] += 1
        lam2 = add(lam2, sh(inv(f), n*(n + 1)//2, 4)); n += 1
    m4 = mul(lam2, inv(mul(mul(mqq, mqq), qq)))            # 4 m(Q)
    # phi(u)^4 to order 2N in u: even part
    M2 = 2*N + 1
    ph = [0]*(M2 + 1); n = 0
    while n*n <= M2:
        ph[n*n] += 1 if n == 0 else 2; n += 1
    def mulu(a, b):
        r = [0]*(M2 + 1)
        for i, u in enumerate(a):
            if u:
                for j in range(M2 + 1 - i):
                    if b[j]: r[i + j] += u*b[j]
        return r
    ph4 = mulu(mulu(ph, ph), mulu(ph, ph))
    pev = [ph4[2*k] for k in range(N + 1)]; pod = [ph4[2*k + 1] for k in range(N + 1)]
    iq3 = inv(mul(mul(qq, qq), qq))
    rhs8 = add(sc(8, mul(S, inv(q2q2))), mul(mul(qq2, qq2), sub(m4, mul(pev, iq3))))
    print("   Theorem 66: 8X = 8 S/(Q^2;Q^2) + (Q;Q^2)^2 [4 m(Q) - phi_ev/(Q;Q)^3]:", sc(8, X) == rhs8)
    print("       X =", [int(t) for t in X[:8]], "...,  8 S/(Q^2;Q^2) =", [int(8*t) for t in mul(S, inv(q2q2))[:6]], "...")
    psi = [0]*(N + 1); n = 0
    while n*(n + 1)//2 <= N:
        psi[n*(n + 1)//2] += 1; n += 1
    p4 = mul(mul(psi, psi), mul(psi, psi))
    print("   classical: odd part of phi(u)^4 = 8 u psi(u^2)^4:", pod == sc(8, p4), ";  psi(Q) = (Q;Q)(-Q;Q)^2:", psi == mul(qq, mul(mqq, mqq)))
    d1 = [0]*(N + 1); d2 = [0]*(N + 1)
    for k in range(1, N + 1):
        f = one[:]; f[k] += 1; g = inv(mul(f, f)); d1 = add(d1, sh(g, k))
        if k % 2:
            f = one[:]; f[k] -= 1; g = inv(mul(f, f)); d2 = add(d2, sh(g, k))
    print("       phi_ev = 1 + 8 sum_k Q^k/(1+Q^k)^2 + 16 sum_{n odd} Q^n/(1-Q^n)^2:", pev == add(one, sc(8, d1), sc(16, d2)))
    # finite identities: Rogers-Szego value and the identity behind Lemma P39, as polynomials
    def pmul(a, b):
        r = {}
        for e1, c1 in a.items():
            for e2, c2 in b.items(): r[e1 + e2] = r.get(e1 + e2, 0) + c1*c2
        return {e: c for e, c in r.items() if c}
    def padd(a, b):
        r = dict(a)
        for e, c in b.items(): r[e] = r.get(e, 0) + c
        return {e: c for e, c in r.items() if c}
    NB = 22
    binom = [[{0: 1}]]                       # Gaussian binomials in base Q^2, by the Pascal rule
    for n in range(1, NB + 1):
        row = []
        for k in range(n + 1):
            t = {}
            if k <= n - 1: t = padd(t, pmul({2*k: 1}, binom[n - 1][k]))
            if k >= 1: t = padd(t, binom[n - 1][k - 1])
            row.append(t)
        binom.append(row)
    om = [{}]
    for k in range(NB): om.append(padd({0: 1}, pmul({2*k + 1: -1}, om[k])))        # omega_{k+1} = 1 - Q^(2k+1) omega_k
    om_def = lambda k: {2*k*l - l*l: (-1)**l for l in range(k)}
    okdef = all(om[k] == om_def(k) for k in range(NB + 1))
    mq = [{0: 1}]
    for n in range(1, NB + 1): mq.append(pmul(mq[-1], {0: 1, n: 1}))
    ok1 = ok2 = True
    for n in range(NB + 1):
        s1 = {}; s2 = {}
        for k in range(n + 1):
            s1 = padd(s1, pmul(binom[n][k], {k: 1})); s2 = padd(s2, pmul(pmul(binom[n][k], {n - k: 1}), om[k]))
        ok1 &= s1 == mq[n]; ok2 &= s2 == (mq[n - 1] if n >= 1 else {})
    print(f"   finite identities (polynomials, n <= {NB}): sum_k [n;k]_(Q^2) Q^k = (-Q;Q)_n:", ok1, ";  omega_k = sum_(l<k) (-1)^l Q^(2kl - l^2):", okdef,
          ";  sum_k [n;k]_(Q^2) Q^(n-k) omega_k = (-Q;Q)_(n-1):", ok2)

def zsum(N):                                 # sum_{i>=0} Q^(i(i+1)/2) Psi_i/(Q;Q)_i to order N, Psi_i = N_i[alpha_{j+i-1}]
    mul, inv, one, sh, add, sub, sc, poch = tools(N)
    ip = [one[:]]
    for j in range(1, N + 2):
        f = one[:]
        if j <= N: f[j] -= 1
        ip.append(mul(ip[-1], inv(f)) if j <= N else ip[-1])
    Z = [0]*(N + 1)
    for i in range(N + 1):
        r = [0]*(N + 1); j = 0
        while j*(j + 1)//2 + i <= N:                     # Q^(i(i+1)/2) Q^(j^2 + i j) alpha_{j+i-1}: lowest exponent j(j+1)/2 + i
            for m in range(j + i):
                E = i*(i + 1)//2 + j*j + i*j - m*(m + 1)//2
                if E <= N: r = add(r, sh(ip[j], E, (-1)**(j + m)))
            j += 1
        Z = add(Z, mul(r, ip[i]))
    return Z == [0]*(N + 1)

# ---------------------------------------------------------------- numerics
def numerics():
    global mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, quad, cosh, I, H, Pt, Below, Vp, Vm, tails, frakm, MMf, mx
    import cusp1
    from cusp1 import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp, quad, cosh, I, H, Pt, Below, Vp, Vm, tails, frakm, mx
    MMf = cusp1.MM

def part_b():
    mp.dps = 30
    print("(b) the Appell-Lerch steps of Theorem 66 (30 digits)")
    K = 70
    for q, z in ((mpf("0.2"), mpc("0.6", "0.5")), (mpc("0.1", "0.25"), mpc("-0.3", "1.1")), (mpc("-0.35", "0.2"), mpc("1.7", "-0.4"))):
        j = lambda z_, q_: qp(z_, q_)*qp(q_/z_, q_)*qp(q_, q_)
        def m(x, q_, z_): return -z_/j(z_, q_)*sum((-1)**r*q_**(mpf(r*(r + 1))/2)*z_**r/(1 - x*z_*q_**r) for r in range(-K, K + 1))
        def Am(zeta): return sum((-1)**r*q**(mpf(r*(r + 1))/2)*zeta**r/((1 - zeta*q**r)*qp(-zeta*q**r, q)) for r in range(-K, K + 1))
        am = lambda zeta: -zeta*Am(zeta)/j(zeta, q)
        def Pw(zeta, q_): return -sum(zeta*q_**k/(1 - zeta*q_**k)**2 for k in range(0, 200)) - sum((q_**k/zeta)/(1 - q_**k/zeta)**2 for k in range(1, 200))
        ip = [1/qp(q, q, n) for n in range(K)]
        tau = [sum(q**(n*(n + 1)//2)*ip[n] for n in range(k + 1, K)) for k in range(K - 1)]
        ss = -sum((-1)**k*q**(-k*(k + 1))*tau[2*k] for k in range(14)); kk = sum((-1)**k*q**(-(k + 1)**2)*tau[2*k + 1] for k in range(14))
        MM = m(1, q*q, q); pr = qp(-q, q); X = ss + pr*MM; Y = -kk + pr/2
        beta = lambda n: sum(q**(-mm*(mm + 1)//2) for mm in range(n + 1))
        alph = lambda n: sum((-1)**mm*q**(-mm*(mm + 1)) for mm in range(n + 1))
        S = sum((-1)**jj*q**(jj*jj + jj)*beta(jj - 1)*ip[jj]/(1 + q**jj) for jj in range(1, 40))
        Lam = sum((-1)**jj*q**(jj*jj + jj)*ip[jj]/(1 + q**jj) for jj in range(1, 40))
        w = sqrt(z); e = []
        e.append(abs(MM - MMf(q)))                                                                  # MM = m(1, q^2, q)
        e.append(max(abs(m(q**(2*k), q*q, z) - (-1)**k*q**(k*(k - 1))*(m(1, q*q, z) - alph(k - 1))) for k in range(4)))          # Lemma P17.1 in the base q^2
        e.append(max(abs(m(-q**k, q, z) - q**(mpf(k*(k - 1))/2)*(m(-1, q, z) + beta(k - 1))) for k in range(4)))                   # the unsigned partial sums
        e.append(abs(m(-1, q, z) + m(-1, q, -z)))                                                   # Lemma P40
        e.append(abs(X - (qp(q, q*q)/2*(am(w) + am(-w)) + pr*(MM - m(1, q*q, z)))))                 # Step A
        e.append(abs(S - (qp(q, q)*am(z) - qp(q, q)*qp(q, q*q)/2*m(1, q, z) - m(-1, q, z)*(mpf(1)/2 + Lam))))    # Step B
        e.append(abs(mpf(1)/2 + Lam - Y/pr))
        e.append(abs(m(1, q, z) - (m(1, q, -1) + (Pw(z, q) - Pw(-1, q))/qp(q, q)**3)))              # Lemma P22 of v65
        e.append(abs(Pw(z, q) + Pw(-z, q) - 4*Pw(z*z, q*q)))
        phi = lambda u: sum(u**(n*n) for n in range(-90, 91))
        u = sqrt(q); pev = (phi(u)**4 + phi(-u)**4)/2
        e.append(abs(Pw(q, q*q) - Pw(-1, q)/2 + pev/8))
        e.append(abs(X - S/qp(q*q, q*q) - qp(q, q*q)**2/2*(m(1, q, -1) - pev/(4*qp(q, q)**3))))     # Theorem 66
        e.append(abs(X - sum((-1)**k*q**(k*k)*m(q**(2*k), q*q, q)*ip[2*k] for k in range(25))))     # the second formula
        names = ["MM = m(1,q^2,q)", "P17.1 (base q^2)", "unsigned sums", "Lemma P40", "Step A", "Step B", "1/2 + Lam = Y/(-q;q)", "Lemma P22", "P(z)+P(-z) = 4P(z^2;q^2)", "constant", "Theorem 66", "X = sum_k (-1)^k q^(k^2) m(q^(2k),q^2,q)/(q;q)_(2k)"]
        print(f"   q = {nstr(q, 3)}, z = {nstr(z, 3)}: " + "; ".join(f"{nm} {nstr(t, 2)}" for nm, t in zip(names, e)))

def frames(p):
    P = p.P; Q = p.Q
    g = lambda s: sum((-s)**m*P**(m*(m - 1)//2)/qp(P*P, P*P, m) for m in range(60))               # g_+- = H(+-zeta; P^2), zeta = -P^(-1/2)
    h = lambda s: sum((-s)**m*P**(m*(m + 1)//2)/qp(P*P, P*P, m) for m in range(60))
    return g(1), g(-1), h(1), h(-1)

def part_c():
    mp.dps = 22
    print("(c) Theorem 64 (Observation E): the steps of the proof")
    for x in (mpc("0.3", "-0.6"), mpc("-0.4", "-0.7"), mpc("1.3", "-0.9")):
        p = Pt(x); B = Below(x); b = B.b; P = B.P; Q = B.Q; Qp = p.Qp; Pp = p.Pp
        P0 = Qp(mpf(1)/6)*Pp(mpf(1)/24)/(sqrt(2)*b)
        xs = 1/x; bs = 1/b; al = -xs/2
        Ps = qp(-P*P, P*P)/(bs*Pp(mpf(1)/4)*qp(sqrt(Q), Q))                      # the prefactor of Theorem Z at the modulus 1/x (nomes P^2, Q^(1/2))
        cs = exp(-I*pi/4)/sqrt(2)*Pp(-mpf(1)/12)*Qp(mpf(1)/24)
        delta = lambda a: I*Ps*cs*exp(-pi*I*a - pi*I*a*a/(2*xs))
        # I(a'/b; x) = I((a' x*)/b*; x*): the arguments at the modulus x* are hat a = a'/x
        Ib = lambda ah: B.I_formula(ah*x)                                        # I(hat a / b*) through Theorem 37 at the modulus x
        i0 = lambda a: I*Ps*exp(-pi*I*a)*Ib(a); i1 = lambda a: I*Ps*exp(-pi*I*a)*Ib(a - 1)
        Bm = matrix([[i0(al + 1), i0(al + 1 + xs)], [i1(al + 1), i1(al + 1 + xs)]])
        Pi = matrix([[0, 1], [1, 0]]); sg = matrix([[1, 0], [0, -1]]); D = matrix([[P0, 0], [0, P0*Qp(H)]])
        e1 = mx(p.M - Pp(-H)/(I*Ps)*D*Pi*Bm*sg)
        gp, gm, hp, hm = frames(p)
        hh = matrix([[gp, -hp/P], [gm, hm/P]])
        he, ho4 = p.Up[0], p.Um[0]; hpo, hpe = -p.Up[1]/Qp(mpf(3)/4), p.Um[1]/Q
        ho = ho4/Qp(mpf(1)/4)
        Mt = matrix([[hpe, I*hpo], [Qp(-mpf(1)/4)*ho, -I*Qp(-mpf(1)/4)*he]])
        e2 = mx(Bm - delta(al + 1)*Mt*hh)                                        # Theorem 20 at the modulus 1/x, a = 1 - 1/(2x)
        Vpl, Vmi = Vp(-P), Vm(-P)
        e3 = max(abs(Vpl[0] - hp), abs(Vpl[1] + P*gp), abs(Vmi[0] - hm), abs(Vmi[1] - P*gm), abs(gp*hm + gm*hp - 2))
        K = Pp(-H)*delta(al + 1)/(I*Ps)
        e4 = abs(K + I*cs*Qp(mpf(1)/4)*Pp(-mpf(1)/8)); e5 = abs(-2*I*Qp(-mpf(1)/4)*P0*K - p.kp) + abs(2*Qp(-H)*P0*K - p.km)
        e6 = max(float(mx(p.M*Vpl - p.kp*p.Up)), float(mx(p.M*Vmi - p.km*p.Um)))
        print(f"   x = {nstr(x, 3)}: M = (P^(-1/2)/(i P*)) D Pi B sigma {e1}; B = delta Mt h {e2}; V+-(-P) and g+h- + g-h+ = 2 {nstr(e3, 2)}; K {nstr(e4, 2)}; kappa+- {nstr(e5, 2)}; M V+- = kappa+- U+- {nstr(e6, 2)}", flush=True)

def pieces(x):
    p = Pt(x); B = Below(x); b = B.b; P = B.P; Q = B.Q; Qp = p.Qp; Pp = p.Pp
    P0 = Qp(mpf(1)/6)*Pp(mpf(1)/24)/(sqrt(2)*b)
    KJ = 40; ip = [1/qp(Q, Q, n) for n in range(KJ)]
    al = lambda n: sum((-1)**m*Q**(-(m*(m + 1)//2)) for m in range(n + 1)); be = lambda n: sum(Q**(-(m*(m + 1)//2)) for m in range(n + 1))
    NN = lambda i, g: sum((-1)**j*Q**(j*j + i*j)*g(j)*ip[j] for j in range(KJ))
    nu0, nu1 = NN(0, lambda j: 1), NN(1, lambda j: 1)
    Ps0, Ps1 = NN(0, lambda j: al(j - 1)), NN(1, lambda j: al(j)); Up0, Up1 = NN(0, lambda j: be(j - 1)), NN(1, lambda j: be(j))
    nvec = matrix([nu0, -Q*nu1]); v0 = Qp(-mpf(1)/8)*matrix([-Ps0, Q*Ps1]); v1 = I*Qp(-mpf(1)/8)*matrix([Up0, -Q*Up1])
    S = sum((-1)**j*Q**(j*j + j)*be(j - 1)*ip[j]/(1 + Q**j) for j in range(1, KJ))
    return p, B, P0, nvec, v0, v1, S

def part_d():
    mp.dps = 22
    print("(d) Lemma P41: Theorem 37 at a = 1/2, 1/2 + x")
    for x in (mpc("0.3", "-0.6"), mpc("-0.4", "-0.7"), mpc("1.3", "-0.9")):
        p, B, P0, nvec, v0, v1, S = pieces(x); b = B.b; P = B.P; Q = B.Q; Qp = p.Qp; Pp = p.Pp; r0 = B.r0
        e = []
        q0a, q1a = B.Q01(H); q0b, q1b = B.Q01(H + x)
        e.append(mx(matrix([q0a, Qp(H)*q0b + Qp(mpf(7)/8)*B.NQ(-Q)]) - v0)); e.append(mx(matrix([q1a, -Qp(H)*q1b - I*Qp(mpf(7)/8)*B.NQ(-Q)]) - v1))
        C = B.C(B.rho, H); C2 = B.C(B.rho2, H); E = B.E(B.rho, H); E2 = B.E(B.rho2, H)
        e.append(nstr(abs(B.C(B.rho, H + x) + C) + abs(B.C(B.rho2, H + x) + C2) + abs(B.E(B.rho, H + x) + Qp(H)*E) + abs(B.E(B.rho2, H + x) + Qp(H)*E2), 3))
        e.append(nstr(abs(B.mu(H + x) - (-Qp(H)*B.mu(H) + Qp(mpf(3)/8))) + abs(B.mu(x) - (Qp(H)*B.gam(0)/2 + I*Qp(mpf(3)/8))) + abs(B.mu(0) - B.gam(0)/2), 3))
        A = r0*B.mu(H) + C*B.gam(0)/2 + E
        e.append(mx(p.N - P0*b*(A*nvec + r0*v0 + C*v1)))
        A2 = C2*B.gam(0)/2 + E2
        icol = matrix([P0*B.I_formula(H), P0*Qp(H)*B.I_formula(H + x)])
        e.append(mx(icol - P0*b*(A2*nvec + C2*v1))); e.append(mx(icol - P*matrix([p.M[0, 1], p.M[1, 1]])))
        # P-side values
        th = lambda k: sum((-1)**n*P**(-n*n) for n in range(-k, k + 1))
        St = -P*sum(P**(2*k*k + 3*k)*th(k)/(qp(P*P, P*P, k)*(1 - P**(2*k + 1))) for k in range(40))        # S[theta] at t = -P
        Pi_ = qp(P, P*P); Dl = St/(Pi_*qp(P*P, P*P))
        N0th = sum(P**(2*k*k + k)*th(k)/qp(P*P, P*P, k) for k in range(40))
        gp, gm, hp, hm = frames(p)
        e.append(nstr(abs(r0 - Pp(-mpf(1)/24)*Qp(-mpf(1)/24)/(sqrt(2)*qp(-Q, Q))) + abs(qp(P*P, P*P) - sqrt(I*x)*Pp(-mpf(1)/12)*Qp(mpf(1)/24)*qp(Q, Q)), 3))
        e.append(nstr(abs(C + Pp(-mpf(1)/4)*p.t/qp(P, P)) + abs(C2 - Pp(-mpf(1)/4)*hp/qp(P, P)), 3))
        e.append(nstr(abs(C*B.gam(0)/2 + E - Pp(-mpf(1)/4)*Pi_*Dl/(2*sqrt(I*x))) + abs(A2 - Pp(-mpf(1)/4)*N0th/(2*sqrt(I*x)*qp(P*P, P*P))) + abs(N0th - qp(P*P, P*P)*Pi_*hm), 3))
        e.append(nstr(abs(p.W - (Dl + 2*frakm(P*P)/Pi_**2 - Pi_**6*qp(P*P, P*P)/4)), 3))
        names = ["v0", "v1", "C, E at 1/2+x", "mu rules", "N = Pf b (A n + r0 v0 + C v1)", "I-column = Pf b (A'' n + C'' v1)", "= P M_(.,2)", "eta laws", "C(1/2) = -P^(-1/4) t/(P;P), C''(1/2) = P^(-1/4) A1/(P;P)", "brackets: Delta, N0[theta], (I1)", "W = Delta + 2m(P^2)/Pi^2 - Pi^6 (P^2;P^2)/4"]
        print(f"   x = {nstr(x, 3)}: " + "; ".join(f"{nm} {t}" for nm, t in zip(names, e)), flush=True)

def part_e():
    mp.dps = 22
    print("(e) Theorems 65 and 67")
    for x in (mpc("0.3", "-0.6"), mpc("-0.4", "-0.7"), mpc("1.3", "-0.9")):
        p, B, P0, nvec, v0, v1, S = pieces(x); b = B.b; P = B.P; Q = B.Q; Qp = p.Qp; Pp = p.Pp; r0 = B.r0
        e = []
        e.append(mx(nvec - qp(Q, Q*Q)*p.Up)); e.append(mx(v1 + I*Qp(-mpf(1)/8)*qp(Q*Q, Q*Q)*p.Um))
        c0p, c0m = p.comp(v0)
        e.append(nstr(abs(c0m - 2*Qp(-mpf(1)/8)*qp(-Q, Q)*p.Y), 3)); e.append(nstr(abs(c0p - 2*Qp(-mpf(1)/8)*qp(-Q, Q)*S/qp(Q*Q, Q*Q)), 3))
        np_, nm_ = p.comp(p.N)
        e.append(nstr(abs(nm_ - (p.Y - p.km*p.t/2)), 3))
        th = lambda k: sum((-1)**n*P**(-n*n) for n in range(-k, k + 1))
        St = -P*sum(P**(2*k*k + 3*k)*th(k)/(qp(P*P, P*P, k)*(1 - P**(2*k + 1))) for k in range(40)); Pi_ = qp(P, P*P); Dl = St/(Pi_*qp(P*P, P*P))
        muh = quad(lambda s: exp(-pi*I*x*s*s)/cosh(pi*s), [0, 0.5, 1, 2, 4, 8, 14])
        e.append(nstr(abs(muh - B.mu(H)), 3))
        e.append(nstr(abs(np_ - (Qp(mpf(1)/8)*qp(Q, Q*Q)**2*muh/2 - p.kp*Dl/2 + S/qp(Q*Q, Q*Q))), 3))
        phi = lambda u: sum(u**(n*n) for n in range(-90, 91)); u = Qp(H)
        mQ = frakm(Q)
        e.append(nstr(abs(muh - (Qp(-mpf(1)/8)*mQ + (I*x)**(-H)*Pp(-mpf(1)/4)*MMf(P))), 3))                         # Theorem 49 of v65, first form = Proposition L
        e.append(nstr(abs(muh - (Qp(-mpf(1)/8)*(mQ - phi(u)**4/(4*qp(Q, Q)**3)) + (I*x)**(-H)*Pp(-mpf(1)/4)*frakm(P*P))), 3))   # third form
        e.append(nstr(abs(-p.kp*Pi_**6*qp(P*P, P*P)/8 - u*qp(-Q, Q)**6*qp(Q, Q)), 3))
        pev = (phi(u)**4 + phi(-u)**4)/2
        Xt = S/qp(Q*Q, Q*Q) + qp(Q, Q*Q)**2/2*(mQ - pev/(4*qp(Q, Q)**3))
        e.append(nstr(abs(np_ - (Xt - p.kp*p.W/2)), 3)); e.append(nstr(abs(Xt - p.X), 3)); e.append(mx(p.Psi - (p.X*p.Up + p.Y*p.Um)))
        names = ["n = (Q;Q^2) U+", "v1 = -i Q^(-1/8)(Q^2;Q^2) U-", "(v0)- = 2 Q^(-1/8)(-Q;Q) Y", "(v0)+ = 2 Q^(-1/8)(-Q;Q) S/(Q^2;Q^2)", "n- = Y - kappa- t/2",
                 "mu(1/2) by two quadratures", "n+ = Q^(1/8)(Q;Q^2)^2 mu(1/2)/2 - kappa+ Delta/2 + S/(Q^2;Q^2)", "Mordell law, first form", "third form", "eta law of Pi^6 (P^2;P^2)",
                 "n+ = Xt - kappa+ W/2", "Xt = X", "Psi = X U+ + Y U-"]
        print(f"   x = {nstr(x, 3)}: " + "; ".join(f"{nm} {t}" for nm, t in zip(names, e)), flush=True)

if __name__ == "__main__":
    if "a" in parts: part_a(ORD)
    if set(parts) & set("bcde"): numerics()
    if "b" in parts: part_b()
    if "c" in parts: part_c()
    if "d" in parts: part_d()
    if "e" in parts: part_e()
