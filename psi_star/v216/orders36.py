#!/usr/bin/env python3
"""
Addendum v216: the odd-even partitions at the roots of unity of the orders 3 and 6.   O(q) = sum_m q^(m(m+1)/2)/(q^2; q^2)_m,  Q = e^(-2 tau).
  G^xi_c(tau) = sum_m c^m e^(-tau m(m+1)/2)/(xi Q; xi Q)_m      (xi a root of unity; xi = 1: g_c of v189, xi = -1: G_c of v215)
  order 3:  O(w e^(-tau))  = sum_{c^3 = 1} a_c G^(w^2)_c,                       w = e^(2 pi i/3),  a_1 = a_w = (2 + w)/3, a_(w^2) = (1 + 2 w^2)/3
  order 6:  O(z6 e^(-tau)) = sum_{s = i, -i} (1 + s)/2 sum_{c^3 = 1} a'_c G^(w)_(s c),   z6 = e^(i pi/3),  a'_1 = a'_(w^2) = (2 + w^2)/3, a'_w = (1 + 2 w)/3

Part A  Lemma P261: the two decompositions (direct sums) and the conjugation rule
Part B  Lemma P260: the product 1/(w; xi Q)_inf against its expansion, K = 1, 2, 3
Part C  the recipe (R_N) in general form: it reproduces alpha_j, beta_j (N' = 1) and the b_j of v215 (N' = 2)
Part D  order 6: Lemma P263 (a) in the sector, (b) the bound; Theorem 229 and Corollary 79 on the radius; the closed forms of v48
Part E  order 3: Lemma P264 (a), (b); Theorem 228 and Corollary 78; the closed forms of v48
Usage: python3 orders36.py        (about 1 minute; mpmath)
"""
import sys, time
from math import factorial, comb
from mpmath import mp, mpf, mpc, pi, sqrt, exp, log, polylog, clsin, nstr, bernoulli
mp.dps = 50
T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()
I = mpc(0, 1); om = exp(2*pi*I/3); z6 = exp(I*pi/3); V = clsin(2, pi/3); lam = sqrt(15); phi = (1 + sqrt(5))/2; L = log(phi)

def G(c, xi, tau):
    Q = exp(-2*tau); tot = mpc(0); poch = mpc(1); m = 0; tol = mpf(10)**(-mp.dps + 5)
    while True:
        term = c**m*exp(-tau*m*(m + 1)/2)/poch; tot += term
        if m > 10 and abs(term) < tol*max(abs(tot), 1): break
        m += 1; poch *= 1 - (xi*Q)**m
    return tot
def O(q):
    tot = mpc(0); poch = mpc(1); m = 0
    while True:
        term = q**(m*(m + 1)//2)/poch; tot += term
        if m > 10 and abs(term) < mpf(10)**(-mp.dps + 5)*max(abs(tot), 1): break
        m += 1; poch *= 1 - q**(2*m)
    return tot
a3 = {1: (2 + om)/3, om: (2 + om)/3, om**2: (1 + 2*om**2)/3}
a6 = {1: (2 + om**2)/3, om: (1 + 2*om)/3, om**2: (2 + om**2)/3}
def O3(tau): return sum(a*G(c, om**2, tau) for c, a in a3.items())
def O6(tau): return sum((1 + s)/2*a*G(s*c, om, tau) for s in (I, -I) for c, a in a6.items())

print("A. Lemma P261")
ok = all(abs(om**(m*(m + 1)//2) - sum(a*c**m for c, a in a3.items())) < mpf(10)**(-40) for m in range(12))
ok &= all(abs(z6**(m*(m + 1)//2) - sum((1 + s)/2*a*(s*c)**m for s in (I, -I) for c, a in a6.items())) < mpf(10)**(-40) for m in range(24))
report("w^(m(m+1)/2) and z6^(m(m+1)/2) as sums of characters (m < 12, m < 24)", ok)
worst = 0
for tau in (mpc('0.3', '0.2'), mpc('0.06', '-0.1'), mpf('0.08')):
    worst = max(worst, abs(O(om*exp(-tau)) - O3(tau))/abs(O3(tau)), abs(O(z6*exp(-tau)) - O6(tau))/abs(O6(tau)))
    worst = max(worst, abs(G(I*om, om, tau) - G(-I*om**2, om**2, tau.conjugate()).conjugate())/abs(G(I*om, om, tau)))
report("the decompositions of O(w e^(-tau)), O(z6 e^(-tau)) and G^xi_c(tau) = conj G^(conj xi)_(conj c)(conj tau) at three tau", worst < mpf(10)**(-40), "largest relative difference %s" % nstr(worst, 3))

def Lineg(n, w):
    y = w/(1 - w); p = [mpf(0), mpf(1)]
    for _ in range(n):
        dp = [k*p[k] for k in range(1, len(p))]; out = [mpf(0)]*(len(dp) + 2)
        for k, cf in enumerate(dp): out[k + 1] += cf; out[k + 2] += cf
        p = out
    return sum(cf*y**k for k, cf in enumerate(p))
def Li(n, w): return polylog(n, w) if n >= 1 else Lineg(-n, w)

print("B. Lemma P260")
mp.dps = 25
def logprod(w, xi, tau):
    Q = exp(-2*tau); tot = mpc(0); f = mpc(1)
    while abs(f) > mpf(10)**(-mp.dps - 3):
        tot -= log(1 - w*f); f *= xi*Q
    return tot
okB = True; rows = []
for xi, Np in ((om, 3), (om**2, 3)):
    for w in (exp(I*pi/9), mpf('0.85')*exp(2j)):
        for sg in (0, 1, -2, 3.8):
            if sg == 3.8 and abs(abs(w) - 1) < mpf(10)**(-10): continue       # on the unit circle a term beyond all orders is visible at these t (see v190, v215)
            for t in (mpf('0.002'), mpf('0.001')):
                tau = t*(1 + I*sg); Q = exp(-2*tau); lp = logprod(w, xi, tau); row = []
                zr = [w*xi**r*Q**r for r in range(Np)]
                term = lambda k: sum(bernoulli(2*k)/factorial(2*k)*(2*Np*tau)**(2*k - 1)*Lineg(2*k - 2, z) for z in zr)
                base = sum(polylog(2, z)/(2*Np*tau) - log(1 - z)/2 for z in zr)
                for K in (1, 2, 3):
                    RK = lp - base - sum(term(k) for k in range(1, K))
                    row.append(abs(RK/term(K) - 1)/abs(tau))
                rows.append(max(row)); okB &= max(row) < 8
report("the remainder after K - 1 Bernoulli terms divided by the K-th is 1 + O(|tau|) (K = 1, 2, 3; xi = w, w^2; two points; sigma = 0, 1, -2, and 3.8 inside the disc; t = 0.002, 0.001)", okB, "largest deviation/|tau| = %s   [%.0f s]" % (nstr(max(rows), 3), time.time() - T0))
mp.dps = 50

def padd(a, b):
    n = max(len(a), len(b)); return [(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)]
def pmul(a, b):
    out = [mpc(0)]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0: continue
        for j, y in enumerate(b): out[i + j] += x*y
    return out
def recipe(Np, xi, w0, u0, NJ):
    """the recipe (R_N): returns E (saddle value), the constant, [b_0 = 1, b_1, ..., b_NJ], and the residual of the saddle equation"""
    M = 2*NJ; T = {}
    def add(a, b, v):
        if a + 2*b <= M: T[(a, b)] = T.get((a, b), mpc(0)) + v
    add(0, 1, mpf(1)/8); add(0, 0, I*u0/2); add(1, 0, mpf(1)/2)
    add(0, -1, -u0*u0/2); add(1, -1, I*u0); add(2, -1, mpf(1)/2)
    for r in range(Np):
        wr = w0*xi**r
        src = [(-1, 2, mpf(1)/(2*Np)), (0, 1, mpf(1)/2)]
        k = 1
        while 2*(2*k - 1) <= M:
            src.append((2*k - 1, 2 - 2*k, bernoulli(2*k)*(2*Np)**(2*k - 1)/factorial(2*k))); k += 1
        for p, n, cf in src:
            m = 0
            while True:
                if m + 2*p > M and 2*(p + m) > M: break
                lv = None
                for j in range(m + 1):
                    a, b = m - j, p + j
                    if a + 2*b > M: continue
                    if lv is None: lv = Li(n - m, wr)
                    add(a, b, cf*lv*comb(m, j)*(-2*r)**j/factorial(m))
                m += 1
    E = T.pop((0, -1)); const = T.pop((0, 0)); lin = T.pop((1, -1)); P2 = -2*T.pop((2, -1))
    P = [[mpc(0)] for _ in range(M + 1)]
    for (a, b), v in T.items():
        n = a + 2*b
        assert 1 <= n <= M
        P[n] = padd(P[n], [mpc(0)]*a + [v])
    Es = [[mpc(1)]]
    for n in range(1, M + 1):
        acc = [mpc(0)]
        for k in range(1, n + 1): acc = padd(acc, [k*x for x in pmul(P[k], Es[n - k])])
        Es.append([x/n for x in acc])
    out = []
    for j in range(NJ + 1):
        e = Es[2*j]; tot = mpc(0); df = 1
        for m in range(0, (len(e) - 1)//2 + 1):
            if m > 0: df *= 2*m - 1
            tot += e[2*m]*df/P2**m
        out.append(tot)
    return E, exp(const)/sqrt(-P2), out, abs(lin)

print("C. the recipe (R_N) in general form")
E1, c1, b1, l1 = recipe(1, mpc(1), 1/phi, I*L, 3)
Ei, ci, bi, li = recipe(1, mpc(1), exp(I*pi/3), -pi/6, 3)
okC = abs(E1 - pi**2/20) < mpf(10)**(-40) and abs(c1 - sqrt(2/sqrt(5))) < mpf(10)**(-40) and abs(b1[1] + sqrt(5)/40) < mpf(10)**(-40) and abs(b1[2] - mpf('0.0215625')) < mpf(10)**(-40)
okC &= abs(Ei - I*V/2) < mpf(10)**(-40) and abs(ci - sqrt(2/sqrt(3))) < mpf(10)**(-40) and abs(bi[1] + 17*sqrt(3)*I/216) < mpf(10)**(-40) and l1 < mpf(10)**(-40) and li < mpf(10)**(-40)
report("N' = 1: exponent, constant and the first coefficients at q = 1 and q = -1 (alpha_1 = -sqrt5/40, alpha_2 = 0.0215625, beta_1 = -17 sqrt3 i/216)", okC)
okC2 = True
for sgn, ref1, ref2 in ((1, mpc('0.122008467928146', '-0.495435569955204'), mpc('-2.24280751478683', '-0.632996240357204')), (-1, mpc('-0.45534180126148', '-0.16210223662187'), mpc('-0.513429625130867', '2.36237413001317'))):
    E4, c4, b4, l4 = recipe(2, mpc(-1), sgn*exp(I*pi/6), -pi/12, 3)
    okC2 &= abs(E4 - I*V/8) < mpf(10)**(-40) and abs(b4[1] - ref1) < mpf(10)**(-13) and abs(b4[2] - ref2) < mpf(10)**(-13) and l4 < mpf(10)**(-40)
    okC2 &= abs(c4 - sqrt(2/sqrt(3))*exp(-I*pi/8)/sqrt(1 - sgn*exp(I*pi/6))) < mpf(10)**(-40)
report("N' = 2: the exponent iV/8, the constants and b_1, b_2 of v215 for c = z, -z", okC2)

NJ = 6
print("D. order 6")
rec6 = {}; par6 = {}
for e in (1, 2):
    for k in range(3):
        c = -I*om**k; u0 = -pi/18; w0 = c*exp(I*u0)
        rec6[(e, k)] = recipe(3, om**e, w0, u0, NJ); par6[(e, k)] = (om**e, c)
okD = all(abs(v[0] - I*V/18) < mpf(10)**(-40) and v[3] < mpf(10)**(-40) for v in rec6.values())
report("the six saddles: value iV/18, the saddle equation", okD)
okD = True; worst = 0
for key, (E, cst, b, _) in rec6.items():
    xi, c = par6[key]
    for sg in (0, 0.5, 1, 2, 3.8):
        for t in (mpf('0.02'), mpf('0.01')):
            tau = t*(1 + I*sg); val = G(c, xi, tau)*exp(-E/tau)/cst
            for J in range(1, 5):
                r = (val - sum(b[j]*tau**j for j in range(J)))/(b[J]*tau**J) - 1
                worst = max(worst, abs(r)/abs(tau)); okD &= abs(r) < 150*abs(tau)
report("Lemma P263 (a): (G e^(-iV/(18 tau))/const - sum_(j<J) b_j tau^j)/(b_J tau^J) = 1 + O(|tau|), J = 1..4, six (xi, c), sigma = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01", okD, "largest deviation/|tau| = %s   [%.0f s]" % (nstr(worst, 3), time.time() - T0))
mx = mpf(-100)
for key in rec6:
    xi, c = par6[key]
    for sg in (-0.3, -1, -2, -3.8):
        for t in (mpf('0.02'), mpf('0.01')): mx = max(mx, log(abs(G(c, xi, t*(1 + I*sg))))*t)
report("Lemma P263 (b): t log|G| <= V/72 + 3 t log(1/t) for sigma = -0.3, -1, -2, -3.8", mx < V/72 + mpf('0.02')*log(50)*3, "largest t log|G| = %s, V/72 = %s" % (nstr(mx, 4), nstr(V/72, 4)))
# Theorem 229: O(z6 e^(-tau)) = e^(iV/(18 tau)) sum d+_j tau^j + e^(-iV/(18 tau)) sum d-_j tau^j
ap6 = [(2 + om**2)/3, (1 + 2*om)/3, (2 + om**2)/3]                # a'_(w^k)
dp6 = [sum((1 - I)/2*ap6[k]*rec6[(1, k)][1]*rec6[(1, k)][2][j] for k in range(3)) for j in range(NJ + 1)]
dm6 = [sum((1 + I)/2*ap6[k]*(rec6[(2, (-k) % 3)][1]*rec6[(2, (-k) % 3)][2][j]).conjugate() for k in range(3)) for j in range(NJ + 1)]
print("     d+_0, d+_1 = %s, %s" % (nstr(dp6[0], 15), nstr(dp6[1], 15)))
print("     d-_0, d-_1 = %s, %s" % (nstr(dm6[0], 15), nstr(dm6[1], 15)))
okc = abs(dp6[0]) < mpf(10)**(-40) and abs(dp6[1] - exp(I*pi/4)*3**(mpf(1)/12)) < mpf(10)**(-40) and abs(dm6[0] - exp(I*pi/4)*3**(-mpf(1)/12)) < mpf(10)**(-40)
report("order 6: d+_0 = 0, d+_1 = e^(i pi/4) 3^(1/12), d-_0 = e^(i pi/4) 3^(-1/12) (the closed forms of v48)", okc)
aa, bb, cc_ = 2*mp.sin(pi/18), 2*mp.sin(5*pi/18), 2*mp.sin(7*pi/18)
report("the identity behind d+_0 = 0: a^(1/3) c^(2/3) + a^(2/3) b^(1/3) = b^(2/3) c^(1/3), a b c = 1, 1 + a b = b for a, b, c = 2 sin(10, 50, 70 degrees)",
       abs(aa**(mpf(1)/3)*cc_**(mpf(2)/3) + aa**(mpf(2)/3)*bb**(mpf(1)/3) - bb**(mpf(2)/3)*cc_**(mpf(1)/3)) < mpf(10)**(-40) and abs(aa*bb*cc_ - 1) < mpf(10)**(-40) and abs(1 + aa*bb - bb) < mpf(10)**(-40))
okF = True; rows = []
for t in (mpf('0.04'), mpf('0.02'), mpf('0.01')):
    val = O(z6*exp(-t)); row = []
    for J in range(1, 5):
        ap = exp(I*V/(18*t))*sum(dp6[j]*t**j for j in range(J)) + exp(-I*V/(18*t))*sum(dm6[j]*t**j for j in range(J))
        size = (abs(dp6[J]) + abs(dm6[J]))*t**J; row.append(abs(val - ap)/size); okF &= abs(val - ap) < 2*size
    rows.append("t = %s: %s" % (t, " ".join(nstr(x, 3) for x in row)))
report("Corollary 79: |O(z6 e^(-t)) - the two exponentials with J terms| <= 2 (|d+_J| + |d-_J|) t^J, J = 1..4", okF, ";  ".join(rows))

print("E. order 3")
rec3 = {}; par3 = {}
for e in (2, 1):
    for k in range(3):
        u0 = I*L/3; rec3[(e, k)] = recipe(3, om**e, om**k*exp(I*u0), u0, NJ); par3[(e, k)] = (om**e, om**k)
okE = all(abs(v[0] - pi**2/180) < mpf(10)**(-40) and v[3] < mpf(10)**(-40) for v in rec3.values())
report("the six saddles: value pi^2/180, the saddle equation", okE)
okE = True; worst = 0
for key, (E, cst, b, _) in rec3.items():
    xi, c = par3[key]
    for sg in (0, 0.5, -0.5, 1, -1):
        for t in (mpf('0.02'), mpf('0.01')):
            tau = t*(1 + I*sg); val = G(c, xi, tau)*exp(-E/tau)/cst
            for J in range(1, 5):
                r = (val - sum(b[j]*tau**j for j in range(J)))/(b[J]*tau**J) - 1
                worst = max(worst, abs(r)/abs(tau)); okE &= abs(r) < 150*abs(tau)
report("Lemma P264 (a): (G e^(-pi^2/(180 tau))/const - sum_(j<J) b_j tau^j)/(b_J tau^J) = 1 + O(|tau|), J = 1..4, six (xi, c), sigma = 0, +-0.5, +-1, t = 0.02, 0.01", okE, "largest deviation/|tau| = %s   [%.0f s]" % (nstr(worst, 3), time.time() - T0))
mx = mpf(-100)
for key in rec3:
    xi, c = par3[key]
    for sg in (1, 1.5, -2, 3, -3.8):
        for t in (mpf('0.02'), mpf('0.01')): mx = max(mx, log(abs(G(c, xi, t*(1 + I*sg))))*t)
report("Lemma P264 (b): t log|G| <= 0.483/9 + 3 t log(1/t) for |sigma| = 1, 1.5, 2, 3, 3.8", mx < mpf('0.483')/9 + mpf('0.02')*log(50)*3, "largest t log|G| = %s, 0.483/9 = %s, pi^2/360 = %s" % (nstr(mx, 4), nstr(mpf('0.483')/9, 4), nstr(pi**2/360, 4)))
a3l = [(2 + om)/3, (2 + om)/3, (1 + 2*om**2)/3]                    # a_(w^k)
d3 = [sum(a3l[k]*rec3[(2, k)][1]*rec3[(2, k)][2][j] for k in range(3)) for j in range(NJ + 1)]
s5 = sqrt(5); s3 = sqrt(3); s15 = sqrt(15)
print("     d_0 = %s,  d_0^2 = %s" % (nstr(d3[0], 15), nstr(d3[0]**2, 15)))
okG = abs(d3[0]**2 - (mpf(3)/2 - s5/10 + I*(s3/2 + s15/10))) < mpf(10)**(-40)
okG &= abs(d3[1]/d3[0] - (-11*s5/40 - I*s3/20)) < mpf(10)**(-40) and abs(d3[2]/d3[0] - (mpf(4089)/3200 + 17*I*s15/160)) < mpf(10)**(-40)
report("order 3: d_0^2 = 3/2 - sqrt5/10 + i (sqrt3/2 + sqrt15/10), d_1/d_0 = -11 sqrt5/40 - i sqrt3/20, d_2/d_0 = 4089/3200 + 17 i sqrt15/160 (the closed forms of v48)", okG)
okH = True; rows = []
for t in (mpf('0.04'), mpf('0.02'), mpf('0.01')):
    val = O(om*exp(-t))*exp(-pi**2/(180*t)); row = []
    for J in range(1, 5):
        r = (val - sum(d3[j]*t**j for j in range(J)))/(d3[J]*t**J); row.append(abs(r)); okH &= abs(r - 1) < 150*t
    rows.append("t = %s: %s" % (t, " ".join(nstr(x, 4) for x in row)))
report("Corollary 78: (O(w e^(-t)) e^(-pi^2/(180 t)) - sum_(j<J) d_j t^j)/(d_J t^J) -> 1, J = 1..4", okH, ";  ".join(rows))
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
