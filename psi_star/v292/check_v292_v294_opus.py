#!/usr/bin/env python3
"""Independent check of addenda v292, v293, v294 (Claude Opus 5.5, 29 Dec 2026).

Written without importing or reading the authors' scripts.  What it does:

 A  exact power series (integer arithmetic):
    A1  v292 Theorem 342            L(q) = (1/2)[H(q^2)A(q) + G(q^2)B(q)]
    A2  v292 Lemma P418             Q^{1/2}H S0 + G H + Q^{1/2} G S1 = (Q;Q)_oo
    A3  v292 Corollary 161          -Q^{1/2}H T0 + G H + Q^{1/2} G T1 = (-Q;Q)_oo [G A(Q^2) - Q H B(Q^2)]
    A4  v293 Theorem 343            N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + u N(uQ)s(u)] = (Q;Q)_oo, coefficients of u^0..u^7
    A5  v293 Theorem 344 (iii)      (-Q;Q)(Q^{1/2};Q)[GH + Q^{1/2}G U1 - H U0] = (1/2)[H A(-h) + G B(-h)] = L(-h)
    A6  v294 Theorem 345 (i), (ii) and Lemma P421 as series
 B  v294 exact pieces:
    B1  (B3) Slater pair, exact rationals, several q, n <= 12
    B2  Lemma P420 (a), symbolic (sympy) for the reduced linear identity, and exact at rational q
    B3  Lemma P420 (b) exact at rational q, n <= 12
    B4  the finite comparison of section 4 of v294, redone from my own definitions of c_L, c_R,
        including the periods and the bijection (N,J) <-> (M,b)
 C  numerics (mpmath) at two points x with Im x < 0:
    C1  the rule mu(c+x) = Q^{1/2}e^{-2 pi i c}mu(c) + i Q^{3/8}e^{-pi i c}, by quadrature (v292 §2, v293 §3)
    C2  v293 Lemma P419 (a), (b), (c) with quadrature
    C3  v292 §3: Rogers-Ramanujan S-transformation, Proposition M below the axis -> P417 (b) with
        B = Q^{3/8}(Q;Q)_oo (constants and exponents of §3)
    C4  v292 §4: K_a + K_b (from Lemma P6 / Part III Lemma 8.2) = r0 A + C(1) B, and the four pieces
        K_a = r0 A, K_b = C(1) B separately with the closed forms claimed (exponent 3/8, det S = -1)
    C5  the eta identities used in v292 §3, §4 and v293 §4
    C6  v293 Theorem 344 (ii): K_b = C_{-1}(1) B, K_a = r0hat A, with the stated constants
"""
import sys, time
from fractions import Fraction as Fr
t0 = time.time()
ok_all = True
def rep(name, ok, extra=''):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {extra}")

# ---------------------------------------------------------------- series helpers (dict-free lists)
def smul(a, b, N):
    c = [0]*(N+1)
    for i, x in enumerate(a[:N+1]):
        if x:
            for j, y in enumerate(b[:N+1-i]):
                if y: c[i+j] += x*y
    return c
def sinv(a, N):  # a[0] = +-1
    b = [0]*(N+1); b[0] = 1//a[0]
    for n in range(1, N+1):
        s = sum(a[k]*b[n-k] for k in range(1, n+1) if a[k])
        b[n] = -s*b[0]
    return b
def poch(step, start, N, sign=-1, count=None):
    """prod_{k>=0} (1 + sign*x^{start+step*k}) truncated (count factors if given)"""
    r = [0]*(N+1); r[0] = 1; k = 0
    while start+step*k <= N and (count is None or k < count):
        e = start+step*k; nr = r[:]
        for i in range(N+1-e): nr[i+e] += sign*r[i]
        r = nr; k += 1
    return r
def chiA(n):
    n %= 60
    return 1 if n in (1,11,19,29) else -1 if n in (31,41,49,59) else 0
def chiB(n):
    n %= 60
    return 1 if n in (7,13,17,23) else -1 if n in (37,43,47,53) else 0
def falseA(N, scale=1, sgn=1):
    """A(sgn*x^scale) as series in x"""
    r = [0]*(N+1); n = 1
    while (n*n-1)//120*scale <= N:
        if chiA(n):
            e = (n*n-1)//120; r[e*scale] += chiA(n)*(sgn**e)
        n += 1
    return r
def falseB(N, scale=1, sgn=1):
    r = [0]*(N+1); n = 1
    while n*n < 49 or (n*n-49)//120*scale <= N:
        if chiB(n) and n*n >= 49:
            e = (n*n-49)//120; r[e*scale] += chiB(n)*(sgn**e)
        n += 1
    return r
def RR(N, shift, scale):
    """sum_k x^{scale(k^2+shift k)}/(x^scale;x^scale)_k"""
    r = [0]*(N+1); k = 0
    while scale*(k*k+shift*k) <= N:
        d = sinv(poch(scale, scale, N, -1, k), N)
        e = scale*(k*k+shift*k)
        for i in range(N+1-e): r[i+e] += d[i]
        k += 1
    return r

# ---------------------------------------------------------------- A1
N = 300
L = [0]*(N+1); k = 0
while 2*k*k+2*k <= N:
    d = smul(sinv(poch(2, 2, N, -1, k), N), sinv(poch(1, 2*k+1, N, -1, 1), N), N)
    e = 2*k*k+2*k
    for i in range(N+1-e): L[i+e] += d[i]
    k += 1
G2, H2 = RR(N, 0, 2), RR(N, 1, 2)
rhs = [x+y for x, y in zip(smul(H2, falseA(N), N), smul(G2, falseB(N), N))]
rep("A1 v292 Thm 342 to q^300", all(2*L[i] == rhs[i] for i in range(N+1)), f"(L starts {L[:8]})")

# ---------------------------------------------------------------- cone sums in h = Q^{1/2}
NH = 260   # in powers of h
def cone(sign, extra_m, lin_j=1, lin_m=-1):
    """sum_{j>m>=0} sign^{j+m} h^{j^2+2jm-m^2+lin_j*j+lin_m*m-1 + 2*extra_m*m}/(h^2;h^2)_j as series in h"""
    r = [0]*(NH+1); j = 1
    while j*j+lin_j*j-1 <= NH + 4*j:
        d = sinv(poch(2, 2, NH, -1, j), NH)
        hit = False
        for m in range(j):
            e = j*j+2*j*m-m*m+lin_j*j+lin_m*m-1+2*extra_m*m
            if 0 <= e <= NH:
                hit = True; s = sign**(j+m)
                for i in range(NH+1-e): r[i+e] += s*d[i]
            elif e < 0: raise ValueError
        if not hit and j*j+lin_j*j-1 > NH: break
        j += 1
    return r
# h-series of G(Q), H(Q): Q = h^2
Gh, Hh = RR(NH, 0, 2), RR(NH, 1, 2)
S0, S1 = cone(-1, 0), cone(-1, 1)
T0, T1 = cone(1, 0), cone(1, 1)
def hshift(a, s):  # multiply by h^s
    return [0]*s + a[:len(a)-s]
lhs = [x+y+z for x, y, z in zip(hshift(smul(Hh, S0, NH), 1), smul(Gh, Hh, NH), hshift(smul(Gh, S1, NH), 1))]
QQ = poch(2, 2, NH, -1)
rep("A2 v292 Lemma P418 to Q^130", lhs == QQ)
lhs = [-x+y+z for x, y, z in zip(hshift(smul(Hh, T0, NH), 1), smul(Gh, Hh, NH), hshift(smul(Gh, T1, NH), 1))]
mQ = poch(2, 2, NH, +1)
r1 = smul(Gh, falseA(NH, 4), NH); r2 = hshift(smul(Hh, falseB(NH, 4), NH), 2)
rhs = smul(mQ, [x-y for x, y in zip(r1, r2)], NH)
rep("A3 v292 Cor 161 to Q^130", lhs == rhs, f"(lhs h-series starts {lhs[:8]})")

# ---------------------------------------------------------------- A4 Theorem 343 bivariate
NH4, U = 160, 7
def Nu(qscale_u):  # N(u Q^t): coefficient list over u^k of h-series: h^{2k^2+2tk}/(h^2;h^2)_k
    out = []
    for kk in range(U+1):
        e = 2*kk*kk+2*qscale_u*kk
        d = sinv(poch(2, 2, NH4, -1, kk), NH4)
        out.append(hshift(d, e) if e <= NH4 else [0]*(NH4+1))
    return out
def su(t):  # s(u Q^t): u^m coefficient: sum_{j>m} (-1)^{j+m} h^{j^2+2jm-m^2+j-m-1+2tm}/(h^2;h^2)_j
    out = [[0]*(NH4+1) for _ in range(U+1)]
    for m in range(U+1):
        j = m+1
        while True:
            e = j*j+2*j*m-m*m+j-m-1+2*t*m
            if e > NH4: break
            d = sinv(poch(2, 2, NH4, -1, j), NH4); s = (-1)**(j+m)
            for i in range(NH4+1-e): out[m][i+e] += s*d[i]
            j += 1
    return out
def bimul(A, B):
    C = [[0]*(NH4+1) for _ in range(U+1)]
    for i in range(U+1):
        for j in range(U+1-i):
            p = smul(A[i], B[j], NH4)
            C[i+j] = [x+y for x, y in zip(C[i+j], p)]
    return C
N0, N1, s0, s1 = Nu(0), Nu(1), su(0), su(1)
W = bimul(N0, N1)
t1 = bimul(N0, s1)
t2 = bimul(N1, s0); t2 = [[0]*(NH4+1)] + t2[:U]   # times u
for kk in range(U+1):
    W[kk] = [a+b+c for a, b, c in zip(W[kk], hshift(t1[kk], 1), hshift(t2[kk], 1))]
QQ4 = poch(2, 2, NH4, -1)
okA4 = W[0] == QQ4 and all(all(v == 0 for v in W[kk]) for kk in range(1, U+1))
rep("A4 v293 Thm 343, u^0..u^7, to Q^80", okA4)

# ---------------------------------------------------------------- A5 Theorem 344 (iii)
U0 = cone(1, 0, 2, -2)    # exponent j^2+2jm-m^2+2j-2m-1
U1 = cone(1, 0, 2, 0)     # exponent j^2+2jm-m^2+2j-1
br = [x+y-z for x, y, z in zip(smul(Gh, Hh, NH), hshift(smul(Gh, U1, NH), 1), smul(Hh, U0, NH))]
pre = smul(poch(2, 2, NH, +1), poch(2, 1, NH, -1), NH)
lhs = smul(pre, br, NH)
rhs = [x+y for x, y in zip(smul(Hh, falseA(NH, 1, -1), NH), smul(Gh, falseB(NH, 1, -1), NH))]
Lm = [L[i]*(-1)**i for i in range(N+1)]
rep("A5 v293 Thm 344 (iii) to Q^130", [2*v for v in lhs] == rhs and lhs[:N+1] == Lm[:NH+1],
    f"(L(-h) starts {lhs[:8]})")

# ---------------------------------------------------------------- A6 v294 series
N6 = 400
lhs = smul(poch(2, 2, N6, -1), (L+[0]*(N6+1))[:N6+1], N6) if N6 <= N else None
# recompute L to N6
L6 = [0]*(N6+1); k = 0
while 2*k*k+2*k <= N6:
    d = smul(sinv(poch(2, 2, N6, -1, k), N6), sinv(poch(1, 2*k+1, N6, -1, 1), N6), N6)
    e = 2*k*k+2*k
    for i in range(N6+1-e): L6[i+e] += d[i]
    k += 1
lhs = smul(poch(2, 2, N6, -1), L6, N6)
ds = [0]*(N6+1); n = 0
while 3*n*n+2*n <= N6:
    Sn = [0]*(N6+1)
    for j in range(2*n+1):
        if j*(j+1)//2 <= N6: Sn[j*(j+1)//2] += 1
    f = [0]*(N6+1); f[0] = 1
    if 2*n+1 <= N6: f[2*n+1] += 1
    t = hshift(smul(f, Sn, N6), 3*n*n+2*n)
    ds = [a+(-1)**n*b for a, b in zip(ds, t)]
    n += 1
ok1 = lhs == ds
# (ii): (1/2) sum sg(2N-3J)(-1)^{(N-2)/6} q^{(2N^2+3J^2-11)/24}, N = 2 mod 6, J odd
tw = [0]*(N6+1)
for Nn in range(-200, 201):
    if Nn % 6 != 2: continue
    for J in range(-201, 202, 2):
        e = 2*Nn*Nn+3*J*J-11
        assert e % 24 == 0
        e //= 24
        if 0 <= e <= N6:
            sg = 1 if 2*Nn-3*J > 0 else -1
            tw[e] += sg*(-1)**((Nn-2)//6)
ok2 = [2*v for v in ds] == tw
# P421: theta_H(q^2)A(q) + theta_G(q^2)B(q)
thG = [0]*(N6+1); thH = [0]*(N6+1)
for a in range(-40, 41):
    e = 5*a*a+a                      # theta_G(q^2): exponent 2*(5a^2+a)/2
    if 0 <= e <= N6: thG[e] += (-1)**a
    e = 5*a*a+3*a
    if 0 <= e <= N6: thH[e] += (-1)**a
r = [x+y for x, y in zip(smul(thH, falseA(N6), N6), smul(thG, falseB(N6), N6))]
ok3 = [2*v for v in ds] == r
if not ok3: print('P421 diff at', [(i,2*ds[i],r[i]) for i in range(N6+1) if 2*ds[i]!=r[i]][:6])
# triple-product forms of theta_G, theta_H (classical, but check)
qq = poch(1, 1, N6, -1)
okth = [0]*(N6+1)
gth = [0]*(N6+1); hth = [0]*(N6+1)
for a in range(-40, 41):
    e = (5*a*a+a)//2
    if 0 <= e <= N6: gth[e] += (-1)**a
    e = (5*a*a+3*a)//2
    if 0 <= e <= N6: hth[e] += (-1)**a
ok5 = smul(qq, RR(N6, 0, 1), N6) == gth and smul(qq, RR(N6, 1, 1), N6) == hth
rep("A6 v294 Thm 345 (i), (ii), Lemma P421, theta_G/H to q^400", ok1 and ok2 and ok3 and ok5,
    f"(i){ok1} (ii){ok2} P421 {ok3} triple {ok5}; starts {ds[:12]}")

# ---------------------------------------------------------------- B v294 exact
def qp(a, q, n):
    r = Fr(1)
    for k in range(n): r *= (1 - a*q**k)
    return r
def Uf(n, r, q):
    Qb = q*q
    if r > n or r < 0: return Fr(0)
    return 1/(qp(Qb, Qb, n-r)*qp(Qb*Qb, Qb, n+r))
okB1 = okB2 = okB3 = True
for q in (Fr(1, 3), Fr(2, 5), Fr(-3, 7), Fr(5, 11)):
    Qb = q*q
    a0 = lambda r: (-1)**r*Qb**(r*(3*r+1)//2)*(1-Qb**(2*r+1))/(1-Qb)
    def Sn(n): return sum(q**(j*(j+1)//2) for j in range(2*n+1))
    al = lambda r: (-1)**r*q**(r*r)*(1+q**(2*r+1))*Sn(r)/(1-q*q)
    for n in range(13):
        okB1 &= sum(a0(r)*Uf(n, r, q) for r in range(n+1)) == 1/qp(Qb, Qb, n)
        okB3 &= sum(al(r)*Uf(n, r, q) for r in range(n+1)) == 1/(qp(Qb, Qb, n)*(1-q**(2*n+1)))
        for r in range(n+2):
            lh = (1-q**(2*n+1))*(Uf(n, r, q) - Qb**(2*r+2)*Uf(n, r+1, q))
            rh = (1-q**(2*r+1))*Uf(n, r, q) + q**(2*r+1)*(1-q**(2*r+3))*Uf(n, r+1, q)
            okB2 &= lh == rh
import sympy as sp
qs, Xs, Rs = sp.symbols('q X R')
Qs = qs**2
lin = (1-qs*Xs)*(1-Rs**2*Qs**2) - ((1-qs*Rs)*(1-Xs*Rs*Qs**2) + qs*Rs*(1-qs*Rs*Qs)*(1-Xs/Rs))   # R = Q^r
okB2s = sp.simplify(sp.expand(lin)) == 0
rep("B1 (B3) exact, 4 rational q, n<=12", okB1)
rep("B2 Lemma P420 (a): reduced identity symbolic + full identity exact", okB2 and okB2s, f"(symbolic {okB2s})")
rep("B3 Lemma P420 (b) Bailey pair exact, n<=12", okB3)

# B4: finite comparison, my own coding
def c0L(M, b):
    if (3*M+b) % 5: return 0
    Nn, J = (3*M+b)//5, (2*M-b)//5
    if Nn % 6 != 2 or J % 2 == 0: return 0
    return (-1)**((Nn-2)//6)
def cL(M, b): return c0L(M, b) - c0L(M, -b)
def cR(M, b):
    if M % 10 == 3: return (-1)**((M-3)//10)*chiA(b)
    if M % 10 == 1: return (-1)**((M-1)//10)*chiB(b)
    return 0
# bijection: (N,J) -> (M,b) = (N+J, 2N-3J), inverse integral exactly on the c0L support
bij = all(((3*(Nn+J)+(2*Nn-3*J)) == 5*Nn and (2*(Nn+J)-(2*Nn-3*J)) == 5*J) for Nn in range(-30, 31) for J in range(-30, 31))
# periods 60 in M and b for c0L (also negative representatives), 20/60 for cR
per = all(c0L(M, b) == c0L(M+60, b) == c0L(M, b+60) == c0L(M-60, b-120) for M in range(-60, 60) for b in range(-60, 60))
perR = all(cR(M, b) == cR(M+20, b) == cR(M, b+60) for M in range(-60, 60) for b in range(1, 120))
mism = 0; nz = 0
for M in range(60):
    for b in range(60):
        bb = b if b > 0 else 60
        l = cL(M, bb) + cL(-M, bb); r = cR(M, bb) + cR(-M, bb)
        mism += l != r; nz += r != 0
# exponent identity 6M^2+b^2 = 10N^2+15J^2
exid = all(6*(Nn+J)**2+(2*Nn-3*J)**2 == 10*Nn*Nn+15*J*J for Nn in range(-20, 21) for J in range(-20, 21))
# brute-force cross-check of the reduction: coefficients from the (M,b) lattice sums agree with the series to q^400
lat = [0]*(N6+1)
for M in range(-100, 101):
    for b in range(1, 240):
        e = 6*M*M+b*b-55
        if e % 120 == 0 and 0 <= e//120 <= N6: lat[e//120] += cL(M, b)
rep("B4 v294 §4 finite comparison (own coding)", mism == 0 and bij and per and perR and exid and lat == tw,
    f"(mismatches {mism}/3600, nonzero symmetrised classes {nz}, periods {per},{perR})")

# ---------------------------------------------------------------- C numerics
import mpmath as mp
mp.mp.dps = 40
I = mp.mpc(0, 1); pi = mp.pi
def mu(c, x):
    f = lambda s: mp.exp(-pi*I*x*s*s+2*pi*c*s)/(1+mp.exp(2*pi*s))
    return mp.quad(f, [-mp.inf, -3, -1, 0, 1, 3, mp.inf])
def run(x):
    Qp = lambda a: mp.exp(-2*pi*I*x*a)
    Pp = lambda a: mp.exp(pi*I*a/x)
    Q, P = Qp(1), Pp(1)
    def pinf(a, q, K=400):
        r = mp.mpc(1)
        for k in range(K):
            t = a*q**k; r *= 1-t
            if abs(t) < mp.mpf(10)**(-45): break
        return r
    def pfin(a, q, n):
        r = mp.mpc(1)
        for k in range(n): r *= 1-a*q**k
        return r
    def Nf(u, q):  # sum q^{j^2}u^j/(q;q)_j
        s = mp.mpc(0); j = 0
        while True:
            t = q**(j*j)*u**j/pfin(q, q, j); s += t; j += 1
            if abs(t) < mp.mpf(10)**(-45) and j > 3: return s
    G = lambda q: Nf(1, q); H = lambda q: Nf(q, q)
    def falseAB(chi, sh, q):  # sum chi(n) q^{(n^2-sh)/120}
        s = mp.mpc(0); n = 1
        while True:
            if chi(n) and n*n >= sh:
                t = chi(n)*q**((n*n-sh)//120); s += t
                if abs(t) < mp.mpf(10)**(-45): return s
            n += 1
            if n > 4000: return s
    A = lambda q: falseAB(chiA, 1, q); B = lambda q: falseAB(chiB, 49, q)
    def Lf(q):
        s = mp.mpc(0); k = 0
        while True:
            t = q**(2*k*k+2*k)/(pfin(q*q, q*q, k)*(1-q**(2*k+1))); s += t; k += 1
            if abs(t) < mp.mpf(10)**(-45): return s
    def conesum(sgn, ex, q):   # sum_{j>m} sgn^{j+m} q^{e(j,m)+ex*m}/(q;q)_j  with half-integer e via Q^{1/2}
        s = mp.mpc(0)
        for j in range(1, 60):
            for m in range(j):
                e = mp.mpf(j*j+2*j*m-m*m+j-m-1)/2 + ex*m
                s += sgn**(j+m)*Qp(e)/pfin(Q, Q, j)
        return s
    errs = {}
    # C1 mu rule
    e1 = 0
    for c in (mp.mpf(1), mp.mpf('0.5'), mp.mpc('0.3', '0.2')):
        lhs = mu(c+x, x); rhs = Qp(0.5)*mp.exp(-2*pi*I*c)*mu(c, x) + I*Qp(mp.mpf(3)/8)*mp.exp(-pi*I*c)
        e1 = max(e1, abs(lhs-rhs))
    errs['C1'] = e1
    # C2 P419
    def s_u(u):
        s = mp.mpc(0)
        for j in range(1, 50):
            for m in range(j):
                s += (-1)**(j+m)*u**m*Qp(mp.mpf(j*j+2*j*m-m*m+j-m-1)/2)/pfin(Q, Q, j)
        return s
    def Msum(c, J=14):
        return sum((-1)**j*Qp(mp.mpf(j*j)/2)/pfin(Q, Q, j)*mu(c+j*x, x) for j in range(J))
    c = mp.mpc('0.27', '-0.11'); u = -mp.exp(-2*pi*I*c)
    Ma = Msum(c)
    ea = abs(Ma - (Nf(u, Q)*mu(c, x) + I*Qp(mp.mpf(3)/8)*mp.exp(-pi*I*c)*s_u(u)))
    sig = -I/(2*x)
    f = lambda t: sig*mp.exp(-pi*I*x*(sig*t)**2+2*pi*c*sig*t)*pinf(Qp(0.5)*mp.exp(2*pi*x*sig*t), Q, 200)/(1+mp.exp(2*pi*sig*t))
    Mb = mp.quad(f, [-mp.inf, -2, 0, 2, mp.inf])
    eb = abs(Ma-Mb)
    ec = abs(Msum(c+2*x) - Qp(0.5)*Msum(c+x) - Q*u*Ma)
    errs['C2'] = max(ea, eb, ec)
    # C3 RR transformation and P417(b) via Prop M
    s1, s2 = mp.sin(pi/5), mp.sin(2*pi/5)
    Smat = mp.matrix([[s2, s1], [s1, -s2]])*2/mp.sqrt(5)
    etaG = lambda q, qa: qa(-mp.mpf(1)/60)*G(q)
    etaH = lambda q, qa: qa(mp.mpf(11)/60)*H(q)
    P2a = lambda a: Pp(2*a)
    vQ = mp.matrix([etaG(Q, Qp), etaH(Q, Qp)]); vP = mp.matrix([etaG(P**2, P2a), etaH(P**2, P2a)])
    eRR = mp.norm(vQ - Smat*vP)
    b = mp.sqrt(x)
    I1b = mp.exp(-pi*I/4)*2/mp.sqrt(5)*s1*mp.exp(-pi*I*(x+19/x)/30)
    Ibb = -mp.exp(-pi*I/4)*2/mp.sqrt(5)*s2*mp.exp(-19*pi*I*(x+1/x)/30)
    Cpp1 = Pp(-mp.mpf(3)/4)*G(P**2)/pinf(P**2, P**2)
    Bq = Qp(mp.mpf(3)/8)*pinf(Q, Q)
    e417b = abs(Qp(0.5)*H(Q)*I1b - G(Q)*Ibb - b*Cpp1*Bq)
    # B as series (definition) equals Q^{3/8}(Q;Q)
    S0n, S1n, T0n, T1n = conesum(-1, 0, Q), conesum(-1, 1, Q), conesum(1, 0, Q), conesum(1, 1, Q)
    Bdef = Qp(mp.mpf(3)/8)*(Qp(0.5)*H(Q)*S0n + G(Q)*H(Q) + Qp(0.5)*G(Q)*S1n)
    errs['C3'] = max(eRR, e417b, abs(Bdef-Bq))
    # C4 v292 §4
    c0 = mp.exp(pi*I/4)*(2*x)**(-0.5)
    ThA4, ThB4 = Qp(mp.mpf(1)/60)*A(Q**2), Qp(mp.mpf(49)/60)*B(Q**2)
    ThAm, ThBm = Pp(mp.mpf(1)/120)*A(P), Pp(mp.mpf(49)/120)*B(P)
    Mv = mp.matrix([ThB4, ThA4]) + c0*Smat*mp.matrix([ThAm, -ThBm])
    M1, M0 = Mv[0], Mv[1]
    PIb = Qp(mp.mpf(1)/6)*Pp(mp.mpf(1)/24)/mp.sqrt(2)      # P_I * b
    q = 1/Q
    qa = lambda a: Qp(-a)                                   # q^a, q = e^{2 pi i x}
    J1 = M1/(2*I*qa(mp.mpf(11)/60)*PIb)                     # J(1/b)/b
    J2 = M0/(2*I*qa(mp.mpf(29)/60)*PIb)                     # J(b+1/b)/b
    LHS = Qp(0.5)*H(Q)*J1 - G(Q)*J2
    r0 = 1/pinf(P, P**2)
    C1v = -Pp(mp.mpf(1)/4)*Lf(P)/pinf(P**2, P**2)
    Adef = I*Qp(mp.mpf(3)/8)*(-Qp(0.5)*H(Q)*T0n + G(Q)*H(Q) + Qp(0.5)*G(Q)*T1n)
    RHS = r0*Adef + C1v*Bq
    Ka = mp.sqrt(2)/(2*I)*Pp(-mp.mpf(1)/24)*Qp(-mp.mpf(1)/6)*(Qp(mp.mpf(41)/60)*H(Q)*ThB4 - Qp(mp.mpf(29)/60)*G(Q)*ThA4)
    SAB = Smat*mp.matrix([ThAm, -ThBm])
    Kb = mp.sqrt(2)/(2*I)*Pp(-mp.mpf(1)/24)*Qp(-mp.mpf(1)/6)*c0*(Qp(mp.mpf(41)/60)*H(Q)*SAB[0] - Qp(mp.mpf(29)/60)*G(Q)*SAB[1])
    Kb_closed = -0.5*mp.exp(-pi*I/4)*x**(-0.5)*Pp(mp.mpf(3)/8)*(G(P**2)*B(P)+H(P**2)*A(P))
    CB_closed = -mp.exp(-pi*I/4)*x**(-0.5)*Pp(mp.mpf(3)/8)*Lf(P)
    sc = Qp(-mp.mpf(1)/3)*Pp(mp.mpf(1)/24)
    errs['C4'] = max(abs(LHS-(Ka+Kb)), abs(LHS-RHS), abs(Ka-r0*Adef), abs(Kb-C1v*Bq),
                     abs(sc*Kb-Kb_closed), abs(sc*C1v*Bq-CB_closed))
    errs['C4 |LHS|'] = abs(LHS)
    # C5 eta identities
    e5 = max(abs(pinf(P, P**2) - mp.sqrt(2)*Pp(mp.mpf(1)/24)*Qp(mp.mpf(1)/24)*pinf(-Q, Q)),
             abs(Qp(mp.mpf(1)/24)*pinf(Q, Q) - (I*x)**(-0.5)*Pp(mp.mpf(1)/12)*pinf(P**2, P**2)),
             abs(pinf(-P, P**2) - Pp(mp.mpf(1)/24)*Qp(-mp.mpf(1)/48)/(pinf(-Q, Q)*pinf(Qp(0.5), Q))))
    errs['C5'] = e5
    # C6 v293 Theorem 344 (ii)
    cx = mp.exp(pi*I/4)*x**(-0.5)
    R1 = Qp(0.5)
    Thx = mp.matrix([Qp(mp.mpf(1)/240)*A(-R1), -Qp(mp.mpf(49)/240)*B(-R1)])
    Thm = mp.matrix([Pp(mp.mpf(1)/120)*A(-P), -Pp(mp.mpf(49)/120)*B(-P)])
    Nb = -0.5*cx*Smat*Thm; Na = 0.5*Thx
    pref = -I*Pp(-mp.mpf(1)/24)*Qp(mp.mpf(1)/3)
    Ka6 = pref*(etaH(Q, Qp)*Na[0] - etaG(Q, Qp)*Na[1])
    Kb6 = pref*(etaH(Q, Qp)*Nb[0] - etaG(Q, Qp)*Nb[1])
    Cm1 = Pp(mp.mpf(1)/4)*Lf(-P)/pinf(P**2, P**2)
    U0n = sum(Qp(mp.mpf(j*j+2*j*m-m*m+2*j-2*m-1)/2)/pfin(Q, Q, j) for j in range(1, 50) for m in range(j))
    U1n = sum(Qp(mp.mpf(j*j+2*j*m-m*m+2*j-1)/2)/pfin(Q, Q, j) for j in range(1, 50) for m in range(j))
    r0m = 1/pinf(-P, P**2)
    rA = r0m*I*Qp(0.5)*(H(Q)*U0n - G(Q)*H(Q) - Qp(0.5)*G(Q)*U1n)
    lam = lambda tau: mp.exp(-3*pi*I*tau/8)*Lf(-mp.exp(-pi*I*tau))
    errs['C6'] = max(abs(Kb6 - Cm1*Bq), abs(Ka6 - rA),
                     abs((Ka6+Kb6) - (-I*Pp(-mp.mpf(1)/24)*Qp(mp.mpf(1)/3)*(lam(x)+cx*lam(-1/x)))),
                     abs(Ka6 - (-(I/2)*Pp(-mp.mpf(1)/24)*Qp(mp.mpf(1)/3)*Qp(mp.mpf(3)/16)*(H(Q)*A(-R1)+G(Q)*B(-R1)))))
    errs['C6 |Kb|'] = abs(Kb6)
    return errs
for x in (mp.mpc('0.3', '-0.8'), mp.mpc('-0.45', '-0.7')):
    e = run(x)
    for kname, v in e.items():
        if '|' in kname: print(f"       {kname} at x={mp.nstr(x,3)}: {mp.nstr(v,5)} (nonzero, so the equalities are not 0 = 0)"); continue
        rep(f"{kname} at x={mp.nstr(x,3)}", v < mp.mpf(10)**(-20), f"(max err {mp.nstr(v,3)})")
print(f"time {time.time()-t0:.0f} s; ALL {'PASS' if ok_all else 'FAIL'}")
