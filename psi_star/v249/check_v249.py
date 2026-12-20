"""Independent check of addendum v249 (Claude Opus, 20 Dec 2026). Own code; nothing from roots.py.
Laurent polynomials in q as dicts {exponent: integer}.

A. Theorem 273 (a), (b) exactly in Z[q, 1/q] for 0 <= M <= 22 (v249: M <= 14), both sides built from their
   definitions ((q)_n, Rogers-Szego H_m(x) = sum [m; i] x^i at x = q^{-j}).
B. The recursion (*) H_m(x) = H_{m-1}(x) + x q^{m-1} H_{m-1}(x/q) as an identity in Z[q, 1/q][x], m <= 15.
C. Corollary 113 at every primitive root of unity of order N <= 40 (all of them), in 60-digit arithmetic:
   F_1(1/zeta) = -2 P_1(zeta), F_3(1/zeta) = 2 P_3(zeta) with F_1, F_3 summed from their definitions
   (terminating at zeta^{-1}) and P_1, P_3 from theirs.
D. Remark 2: P_1(Q) at Q = 0.9, 0.99, -0.9, -0.99, -0.999 as printed; F_1(1) = 1, F_1(-1) = 3.
"""
import math
import mpmath as mp
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

def lmul(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i + j] = c.get(i + j, 0) + x*y
    return {k: v for k, v in c.items() if v}
def ladd(a, b, s=1):
    c = dict(a)
    for k, v in b.items(): c[k] = c.get(k, 0) + s*v
    return {k: v for k, v in c.items() if v}
def mono(e, c=1): return {e: c}
ONE = {0: 1}
def poch(n):          # (q)_n
    r = ONE
    for k in range(1, n + 1): r = lmul(r, {0: 1, k: -1})
    return r
def qbin(m, i):       # [m; i]_q by Pascal
    if i < 0 or i > m: return {}
    row = [ONE]
    for mm in range(1, m + 1):
        new = []
        for ii in range(mm + 1):
            a = row[ii] if ii < mm else {}
            b = row[ii - 1] if ii >= 1 else {}
            new.append(ladd(a, lmul(mono(mm - ii), b)))     # [m; i] = [m-1; i] + q^{m-i} [m-1; i-1]
        row = new
    return row[i]
_qb = {}
def QB(m, i):
    if (m, i) not in _qb: _qb[(m, i)] = qbin(m, i)
    return _qb[(m, i)]
def H(m, xexp):       # H_m(q^xexp)
    r = {}
    for i in range(m + 1): r = ladd(r, lmul(QB(m, i), mono(xexp*i)))
    return r
def h(m): return H(m, 0)

print("A. Theorem 273")
bad = []
for M in range(0, 23):
    pM = poch(M)
    lhs = {}
    for n in range(M):
        lhs = ladd(lhs, lmul(poch(n), ladd(lmul(mono(n + 1), h(n)), mono(-n*(n + 1)), -1)))
    R = {}
    for j in range(M): R = ladd(R, lmul(mono(-j*(j + 1)), H(M - 1 - j, -j)))
    if ladd(lhs, lmul(pM, R)) != {}: bad.append(('a', M))
    lhs2 = {}
    for n in range(1, M + 1):
        lhs2 = ladd(lhs2, lmul(poch(n - 1), ladd(lmul(mono(n), h(n)), mono(-n*n), -1)))
    R2 = {}
    for j in range(M + 1): R2 = ladd(R2, lmul(mono(-j*j), H(M - j, -j)))
    if ladd(lhs2, ladd(ONE, lmul(pM, R2), -1), -1) != {}: bad.append(('b', M))
ok(not bad, "Theorem 273 (a), (b) exactly for 0 <= M <= 22 %s" % bad)

print("B. the recursion (*)")
badB = []
for m in range(1, 16):
    for i in range(m + 1):
        # coefficient of x^i:  [m; i] = [m-1; i] + q^{m-1} q^{-(i-1)} [m-1; i-1]
        if QB(m, i) != ladd(QB(m - 1, i), lmul(mono(m - 1 - (i - 1)), QB(m - 1, i - 1))): badB.append((m, i))
ok(not badB, "(*) coefficientwise in x for m <= 15")

print("C. Corollary 113")
mp.mp.dps = 60
def F1(q, nmax):
    s = 0; P = mp.mpc(1)
    for n in range(nmax + 1):
        s += (-1)**n*q**(n*(n + 1)//2)*P; P *= 1 - q**(n + 1)
    return s
def F3(q, nmax):
    s = 0; P = mp.mpc(1)
    for n in range(1, nmax + 1):
        s += (-1)**n*q**(n*(n + 1)//2)*P; P *= 1 - q**n
    return s
def P1(q, nmax):
    s = 0; P = mp.mpc(1)
    hn = [mp.mpc(1), mp.mpc(2)]          # h_0, h_1; Rogers-Szego at x = 1: h_{n+1} = 2 h_n - (1 - q^n) h_{n-1}
    for n in range(2, nmax + 2): hn.append(2*hn[-1] - (1 - q**(n - 1))*hn[-2])
    for n in range(nmax + 1):
        s += P*q**(n + 1)*hn[n]; P *= 1 - q**(n + 1)
    return -s/2
def P3(q, nmax):
    s = 0; P = mp.mpc(1)
    hn = [mp.mpc(1), mp.mpc(2)]
    for n in range(2, nmax + 2): hn.append(2*hn[-1] - (1 - q**(n - 1))*hn[-2])
    for n in range(1, nmax + 1):
        s += P*q**n*hn[n]; P *= 1 - q**n
    return (1 - s)/2
worst = 0; cnt = 0
for N in range(1, 41):
    for k in range(N):
        if math.gcd(k, N) != 1: continue
        z = mp.expjpi(mp.mpf(2*k)/N); zi = 1/z
        cnt += 1
        worst = max(worst, abs(F1(zi, N + 2) + 2*P1(z, N + 2)), abs(F3(zi, N + 2) - 2*P3(z, N + 2)))
print("   %d roots, worst |difference| = %s" % (cnt, mp.nstr(worst, 3)))
ok(worst < mp.mpf(10)**-45, "Corollary 113 at all %d primitive roots of unity of order <= 40" % cnt)

print("D. Remark 2")
mp.mp.dps = 40
def P1_inf(Q):
    # fixed length: the terms are tiny for a while and then grow again near n ~ log(1/t)/t (the second copy of v250),
    # so a stop at the first small term is wrong; stop when |Q|^n < 1e-30
    nmax = int(70/(1 - abs(Q))) + 50
    s = 0; P = mp.mpf(1); hm1, hn = mp.mpf(0), mp.mpf(1); Qn1 = Q; Qn = mp.mpf(1)
    for n in range(nmax):
        s += P*Qn1*hn
        P *= 1 - Qn*Q
        hm1, hn = hn, (2*hn - (1 - Qn)*hm1 if n > 0 else 2*hn)
        Qn *= Q; Qn1 *= Q
    return -s/2
vals = {Q: P1_inf(mp.mpf(Q)) for Q in ('0.9', '0.99', '-0.9', '-0.99', '-0.999')}
print("   P_1:", {k: mp.nstr(v, 5) for k, v in vals.items()})
printed = {'0.9': -1.184, '0.99': -1.010, '-0.9': -3.288, '-0.99': -3.175, '-0.999': -3.015}
ok(all(abs(vals[k] - printed[k]) < 0.0006 for k in printed) and abs(F1(mp.mpf(1), 3) - 1) < 1e-20 and abs(F1(mp.mpf(-1), 4) - 3) < 1e-20,
   "Remark 2: the printed values of P_1 and F_1(1) = 1, F_1(-1) = 3")
print("\n%d / %d checks passed" % (N_OK, N_ALL))
