"""Independent spot check of addendum v73 (Claude Opus, 1 Dec 2026). Own code from the text (series helpers as in
psi_star/v72/check_v72.py, which are also own code); nothing from proofs.py or v55-v65.
Exact, as series in u = Q^(1/4) with rational coefficients: Lemma P37, the recursion and three Casoratians of Lemma P38,
Lemma P39, Proposition U, Theorem 66 (closed form of X), the closed form of Y. Numeric: M(X) = m(1, X^2, X) (Prop. L),
Lemma P40 m(-1,q,-z) = -m(-1,q,z), and the second form X = sum_k (-1)^k Q^{k^2} m(Q^{2k}, Q^2, Q)/(Q;Q)_{2k}.
Not checked: Theorem 64, Lemma P41, Theorems 65, 67 (they need the state integrals), the proofs not read."""
from fractions import Fraction as Fr
NQ = 44
L = 4*NQ + 1
def z(): return [Fr(0)]*L
def mul(a, b):
    c = z()
    for i, x in enumerate(a):
        if x:
            for j in range(L - i): c[i + j] += x*b[j]
    return c
def add(*xs): return [sum(t) for t in zip(*xs)]
def sc(k, a): return [k*x for x in a]
def sh(a, k): return [Fr(0)]*k + a[:L - k] if k >= 0 else a[-k:] + [Fr(0)]*(-k)
def inv(a):
    b = z(); b[0] = 1/a[0]
    for n in range(1, L): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))/a[0]
    return b
def poch_inv(m):
    a = z(); a[0] = Fr(1)
    for j in range(1, m + 1):
        for k in range(4*j, L): a[k] += a[k - 4*j]
    return a
def mono(e4, c=1): a = z(); a[e4] = Fr(c); return a
def prod(start4, step4, sg, power=1):     # prod_{j>=0} (1 + sg u^{start4 + j step4})^power
    a = mono(0)
    for _ in range(power):
        e = start4
        while e < L:
            a = add(a, sc(sg, sh(a, e))); e += step4
    return a
def H_parts(shift):
    ev, od = z(), z(); m = 0
    while m*m + 2*shift*m < L:
        t = sh(poch_inv(m), m*m + 2*shift*m)
        if m % 2 == 0: ev = add(ev, sc((-1)**(m//2), t))
        else: od = add(od, sc((-1)**((m - 1)//2), t))
        m += 1
    return ev, od
he, ho = H_parts(1); hpe, hpo = H_parts(0)
mQ = prod(4, 4, 1)                 # (-Q;Q)
QQ2 = prod(4, 8, -1)               # (Q;Q^2)
Q2Q2 = prod(8, 8, -1)              # (Q^2;Q^2)
QQ = prod(4, 4, -1)                # (Q;Q)
def laurent_N(i, g, extra=0):               # N_i[g] = sum_j (-1)^j Q^{j^2+ij} g_j/(Q;Q)_j ; g_j given as dict {Q-exponent: coeff} (may be negative)
    s = z(); j = 0
    while True:
        gj = g(j); base = j*j + i*j + extra
        if base + min(gj) > NQ + 2: break
        for e, c in gj.items():
            ex = base + e
            if 0 <= ex <= NQ: s = add(s, sc((-1)**j*c, sh(poch_inv(j), 4*ex)))
            elif ex < 0: raise ValueError('negative exponent')
        j += 1
    return s
def alpha(n): return {-(m*(m + 1))//2: (-1)**m for m in range(n + 1)} or {0: 0}
def beta(n): return {-(m*(m + 1))//2: 1 for m in range(n + 1)} or {0: 0}
nu = [laurent_N(i, lambda j: {0: 1}) for i in range(2)]
Psi = [laurent_N(i, lambda j, i=i: alpha(j + i - 1)) for i in range(2)]
Ups = [laurent_N(i, lambda j, i=i: beta(j + i - 1)) for i in range(2)]
Qnu2 = laurent_N(2, lambda j: {0: 1}, 1); QUps2 = laurent_N(2, lambda j: beta(j + 1), 1); QPsi2 = laurent_N(2, lambda j: alpha(j + 1), 1)   # Q*Y_2
def lam_sum(gfun):                 # sum_{j>=1} (-1)^j Q^{j^2+j} g_j/((Q;Q)_j (1+Q^j))
    s = z(); j = 1
    while j*j + j + min(gfun(j)) <= NQ:
        d = inv(add(mono(0), mono(4*j)))
        for e, c in gfun(j).items():
            ex = j*j + j + e
            if ex <= NQ: s = add(s, sc((-1)**j*c, sh(mul(poch_inv(j), d), 4*ex)))
        j += 1
    return s
Lam = lam_sum(lambda j: {0: 1}); Scal = lam_sum(lambda j: beta(j - 1))
V = 4*(NQ - 4) + 1                 # compare to Q^(NQ-4)
eq = lambda a, b: a[:V] == b[:V]
print(f'exact to Q^{NQ - 4}:')
print(' P37  (nu0, -Q nu1) = (Q;Q^2) U+ :', eq(nu[0], mul(QQ2, he)), eq(sc(-1, sh(nu[1], 4)), mul(QQ2, sc(-1, sh(hpo, 3)))))
rec = lambda Y, QY2: add(Y[0], sc(-1, Y[1]), QY2)
print(' P38  Y_0 = Y_1 - Q Y_2 for nu, Upsilon:', eq(rec(nu, Qnu2), z()), eq(rec(Ups, QUps2), z()), '; for Psi the source Y_0 - Y_1 + Q Y_2 =', [int(x) for x in rec(Psi, QPsi2)[:24:4]])
cas = lambda A, B: add(mul(A[0], B[1]), sc(-1, mul(A[1], B[0])))
print(' P38  nu0 Ups1 - nu1 Ups0 = (Q;Q)          :', eq(cas(nu, Ups), QQ))
print(' P38  nu0 Psi1 - nu1 Psi0 = (-Q;Q)(1 + 2 Lam):', eq(cas(nu, Psi), mul(mQ, add(mono(0), sc(2, Lam)))))
print(' P38  Ups0 Psi1 - Ups1 Psi0 = 2 (-Q;Q) S     :', eq(cas(Ups, Psi), sc(2, mul(mQ, Scal))))
# v72 objects: tails, frak k, frak s, M, X, Y (exact to Q^19 with NQ = 40 there; here recompute with window)
def tau(n):
    s = z(); m = n + 1
    while 2*m*(m + 1) < L: s = add(s, sh(poch_inv(m), 2*m*(m + 1))); m += 1
    return s
taus = [tau(n) for n in range(32)]
frs = sc(-1, add(*[sc((-1)**k, sh(taus[2*k], -4*k*(k + 1))) for k in range(15)]))
frk = add(*[sc((-1)**k, sh(taus[2*k + 1], -4*(k + 1)**2)) for k in range(15)])
VW = 4*20 + 1                      # these are exact only to about Q^(NQ/2)
eqw = lambda a, b: a[:VW] == b[:VW]
print(' P39  k = -(-Q;Q) Lam  (to Q^20):', eqw(frk, sc(-1, mul(mQ, Lam))))
print(' U    Ups0 = -(Q^2;Q^2) Q^(1/4) ho, Ups1 = (Q^2;Q^2) h\'e :', eq(Ups[0], sc(-1, mul(Q2Q2, sh(ho, 1)))), eq(Ups[1], mul(Q2Q2, hpe)))
th4 = z(); n = 0
while 4*n*n < L: th4[4*n*n] += 1 if n == 0 else 2*(-1)**n; n += 1
lam = z()
for n in range(NQ):
    if 4*(n + 1)**2 >= L: break
    g = z(); k = 0
    while 4*(2*n + 1)*k < L: g[4*(2*n + 1)*k] = Fr(1); k += 1
    lam = add(lam, sc((-1)**n, sh(g, 4*(n + 1)**2)))
M = sc(-2, mul(lam, inv(th4)))
X = add(frs, mul(mQ, M)); Y = add(sc(-1, frk), sc(Fr(1, 2), mQ))
print(' Y = (-Q;Q)(1/2 + Lam)  (to Q^20):', eqw(Y, mul(mQ, add(mono(0, Fr(1, 2)), Lam))))
# Theorem 66: X = S/(Q^2;Q^2) + 1/2 (Q;Q^2)^2 [m(Q) - phi_ev/(4 (Q;Q)^3)]
lamb = mono(0)
n = 1
while 2*n*(n + 1) < L:
    d = inv(add(mono(0), mono(4*n)))
    lamb = add(lamb, sc(4, sh(d, 2*n*(n + 1)))); n += 1
frakm = mul(lamb, inv(sc(4, mul(mul(mQ, mQ), QQ))))
def phi_half(sg):                  # phi(sg Q^(1/2)) = sum_n sg^n Q^{n^2/2}
    a = z(); n = 0
    while 2*n*n < L: a[2*n*n] += 1 if n == 0 else 2*sg**n; n += 1
    return a
def pw(a, k):
    r = mono(0)
    for _ in range(k): r = mul(r, a)
    return r
phev = sc(Fr(1, 2), add(pw(phi_half(1), 4), pw(phi_half(-1), 4)))
print(' phi_ev =', [int(phev[4*k]) for k in range(5)], ' (claimed 1, 24, 24, 96, ...)')
rhs66 = add(mul(Scal, inv(Q2Q2)), sc(Fr(1, 2), mul(mul(QQ2, QQ2), add(frakm, sc(-1, mul(phev, inv(sc(4, pw(QQ, 3)))))))))
print(' Thm 66  X = S/(Q^2;Q^2) + (Q;Q^2)^2/2 [m(Q) - phi_ev/(4(Q;Q)^3)]  (to Q^20):', eqw(X, rhs66), '  X =', [int(X[4*k]) for k in range(8)])
# numerics
from mpmath import mp, mpc, mpf, exp, pi, fsum, nstr
mp.dps = 30
def qp(a, q):
    r = mpc(1); x = mpc(a)
    while abs(x) > mpf(10)**-35: r *= 1 - x; x *= q
    return r
def jj(zz, q): return qp(zz, q)*qp(q/zz, q)*qp(q, q)
def m(x, q, zz, R=80): return -zz/jj(zz, q)*fsum((-1)**r*q**(r*(r + 1)//2)*zz**r/(1 - x*zz*q**r) for r in range(-R, R + 1))
def frakM(Xv): 
    l = fsum((-1)**n*Xv**((n + 1)**2)/(1 - Xv**(2*n + 1)) for n in range(200))
    return -2*l/(1 + 2*fsum((-1)**n*Xv**(n*n) for n in range(1, 200)))
for Xv in (mpc(0.3, 0.2), mpc(-0.25, 0.4)):
    print(f' Prop L / item 3: |M(X) - m(1, X^2, X)| at X = {complex(Xv)}:', nstr(abs(frakM(Xv) - m(1, Xv**2, Xv)), 3))
for q, zz in ((mpc(0.2, 0.1), mpc(0.6, 0.5)), (mpc(-0.3, 0.25), mpc(1.4, -0.3))):
    print(f' P40  |m(-1,q,-z) + m(-1,q,z)| at q = {complex(q)}:', nstr(abs(m(-1, q, -zz) + m(-1, q, zz)), 3))
Qv = mpc(0.15, 0.1)
Xser = fsum(complex(rhs66[4*k])*Qv**k for k in range(NQ - 3))   # Theorem 66's right side, exact to Q^(NQ-4)
def poch(a, q, n):
    r = mpc(1)
    for i in range(n): r *= 1 - a*q**i
    return r
X2 = fsum((-1)**k*Qv**(k*k)*m(Qv**(2*k), Qv**2, Qv)/poch(Qv, Qv, 2*k) for k in range(12))
print(f' second form of X at Q = {complex(Qv)}: |sum_k ... - X| =', nstr(abs(X2 - Xser), 3), '(X from the series of Theorem 66 to Q^40)')
