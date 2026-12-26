# Independent check of addendum v281 (Claude Opus 5.5, 26 Dec 2026). Own code, nothing imported from
# verify_growth_law.py. Part A: exact integer power series in p (or q) truncated at p^N.
import sys, math, cmath, itertools
from fractions import Fraction
res = []
def rep(name, ok, info=''):
    res.append(bool(ok)); print(('ok   ' if ok else 'FAIL ') + name + ('  ' + info if info else '')); sys.stdout.flush()
N = 220
def z(): return [0]*(N + 1)
def mono(e, c=1):
    a = z()
    if 0 <= e <= N: a[e] = c
    return a
def add(*xs):
    out = z()
    for x in xs:
        for i in range(N + 1): out[i] += x[i]
    return out
def sc(a, c): return [c*v for v in a]
def mul(a, b):
    out = z()
    for i, ai in enumerate(a):
        if ai:
            for j in range(N + 1 - i):
                if b[j]: out[i + j] += ai*b[j]
    return out
def inv(a):
    assert abs(a[0]) == 1
    out = z(); out[0] = a[0]
    for n in range(1, N + 1):
        s = sum(a[k]*out[n - k] for k in range(1, n + 1))
        out[n] = -s*a[0]
    return out
def one_minus(c, e):                 # 1 - c p^e
    a = mono(0); 
    if e <= N: a[e] -= c
    return a
def poch(c, e, step, n):             # (c p^e; p^step)_n
    out = mono(0)
    for k in range(n):
        if e + k*step > N: break
        out = mul(out, one_minus(c, e + k*step))
    return out
def pinf(c, e, step):
    n = 0
    while e + n*step <= N: n += 1
    return poch(c, e, step, n + 1)
def prod_res(res_list, mod, scale=1):  # prod over n>=1, n mod `mod` in res_list, of (1 - p^{scale n})
    out = mono(0)
    for n in range(1, N//scale + 1):
        if n % mod in [r % mod for r in res_list]: out = mul(out, one_minus(1, scale*n))
    return out
def eq(a, b): return all(a[i] == b[i] for i in range(N + 1))
# ---- Lemma P388 (1), (2): q-binomials as polynomials
def qbin(n, m):
    if m < 0 or m > n: return {0: 1} if False else {}
    # polynomial dict via recursion [n,m] = [n-1,m-1] + q^m [n-1,m]
    from functools import lru_cache
    return QB(n, m)
from functools import lru_cache
@lru_cache(None)
def QBt(n, m):
    if m < 0 or m > n: return ()
    if m == 0 or m == n: return ((0, 1),)
    d = {}
    for e, c in QBt(n - 1, m - 1): d[e] = d.get(e, 0) + c
    for e, c in QBt(n - 1, m): d[e + m] = d.get(e + m, 0) + c
    return tuple(sorted((e, c) for e, c in d.items() if c))
def polyadd(d, tup, sign, shift):
    for e, c in tup: d[e + shift] = d.get(e + shift, 0) + sign*c
okA = okS = True
for Nn in range(0, 26):
    d = {}
    for j in range(-Nn - 2, Nn + 3):
        polyadd(d, QBt(Nn, (Nn + 1 - 3*j)//2), (-1)**(j % 2), j*(3*j - 1)//2)
    okA &= {e: c for e, c in d.items() if c} == {0: 1}
    if Nn >= 1:
        d = {}
        for j in range(-Nn - 2, Nn + 3):
            m = (Nn - 3*j - 1)//2 if (Nn - 3*j) % 2 else (Nn - 3*j)//2 + 1
            polyadd(d, QBt(Nn, m), (-1)**(j % 2), j*(3*j - 1)//2)
        okS &= {e: c for e, c in d.items() if c} == {0: 1, Nn: -1}
rep('Lemma P388 (1): A(N) = 1 for N = 0..25 (exact polynomials)', okA)
rep('Lemma P388 (2): S(N) = 1 - q^N for N = 1..25 (exact polynomials)', okS)
# ---- Bailey pairs A (a = q) and B (a = q^2), as series in q, n <= 10
def alphaA(n):   # as series in q
    k, r = divmod(n, 3)
    if r == 1: return z()
    if r == 0: return mul(add(mono(6*k*k - k), sc(mono(6*k*k + 5*k + 1), -1)), inv(one_minus(1, 1)))
    return sc(mul(add(mono(6*k*k + 7*k + 2), sc(mono(6*k*k + 13*k + 7), -1)), inv(one_minus(1, 1))), -1)
def alphaB(n):
    k, r = divmod(n, 3)
    if r == 2: return z()
    if r == 0: return mul(add(mono(6*k*k + k), sc(mono(6*k*k + 7*k + 2), -1)), inv(one_minus(1, 2)))
    return sc(mul(add(mono(6*k*k + 5*k + 1), sc(mono(6*k*k + 11*k + 5), -1)), inv(one_minus(1, 2))), -1)
okp = True
for n in range(0, 11):
    lhsA = inv(poch(1, 1, 1, 2*n)); rhsA = z()
    lhsB = mul(one_minus(1, 1), inv(poch(1, 1, 1, 2*n + 1))); rhsB = z()
    for r in range(n + 1):
        rhsA = add(rhsA, mul(alphaA(r), inv(mul(poch(1, 1, 1, n - r), poch(1, 2, 1, n + r)))))
        rhsB = add(rhsB, mul(alphaB(r), inv(mul(poch(1, 1, 1, n - r), poch(1, 3, 1, n + r)))))
    okp &= eq(lhsA, rhsA) and eq(lhsB, rhsB)
rep('Lemma P388 (3): Bailey pairs A (a = q) and B (a = q^2) for n = 0..10 (exact series, q^220)', okp)
# ---- Theorem 318 (1): the four identities, against the definitions of v113 (alpha_eps, beta_eps as single sums)
def alpha_def(eps):
    out = z(); l = 0
    while l*l + 2*l <= N:
        out = add(out, sc(mul(mul(mono(l*l + 2*l), poch(-eps, 1, 2, l)), inv(poch(1, 2, 2, 2*l))), eps**l)); l += 1
    return out
def beta_def(eps):
    out = z(); l = 0
    while l*l + 3*l + 1 <= N:
        out = add(out, sc(mul(mul(mono(l*l + 3*l + 1), poch(-eps, 2, 2, l)), inv(poch(1, 2, 2, 2*l + 1))), eps**l)); l += 1
    return out
ap, bp, bm = alpha_def(1), beta_def(1), beta_def(-1)
alpha_prod = mul(pinf(1, 14, 28), inv(prod_res([3, -3, 4, -4, 5, -5, 7, -7, 8, -8, 9, -9, 11, -11], 28)))
beta_prod = mul(mono(1), inv(mul(prod_res([m for m in range(14) if m % 14 not in (0, 4, 10)], 14, 2), prod_res([5, 9], 14, 2))))
bm_ser = z()
for j in range(0, 10):
    for (A, B) in ((11, 1), (17, 3), (25, 7), (31, 11)):
        bm_ser = add(bm_ser, sc(mono(21*j*j + A*j + B), (-1)**j))
def Fy(c, e):          # F(y) = sum y^r p^{r^2+r}/(p^3; p^2)_r with y = c p^e (e >= -1 ok for r^2 + r + e r >= 0)
    out = z(); r = 0
    while r*r + r + e*r <= N:
        out = add(out, sc(mul(mono(r*r + r + e*r), inv(poch(1, 3, 2, r))), c**r)); r += 1
    return out
Fm1 = Fy(-1, 0)
Fm1_ser = z()
for j in range(0, 10):
    Fm1_ser = add(Fm1_ser, sc(add(mono(j*(3*j + 2)), mono(j*(3*j + 2) + 2*j + 1)), (-1)**j))
Fm1_ser = mul(one_minus(1, 1), Fm1_ser)
rep('Theorem 318 (1): alpha_+ (single sum of v113) = the product of modulus 28 (exact to p^220)', eq(ap, alpha_prod))
rep('Theorem 318 (1): beta_+ = p / [prod_{m != 0, +-4 (14)} (1 - p^{2m}) prod_{m = +-5 (14)} (1 - p^{2m})]', eq(bp, beta_prod))
rep('Theorem 318 (1): beta_- = the four-term false theta series', eq(bm, bm_ser))
rep('Theorem 318 (1): F(-1) = (1 - p) sum (-1)^j p^{j(3j+2)}(1 + p^{2j+1})', eq(Fm1, Fm1_ser))
# the steps of the proof: Bailey's lemma output for alpha_+, the bilateral reduction and the quintuple product value
def bailey_rhs(alpha, a_e, rho, n_max):
    # (aq/rho; q)_inf/(aq; q)_inf * sum (-1)^n q^{n(n-1)/2} (aq/rho)^n (rho; q)_n/(aq/rho; q)_n alpha_n, q = p^2, a = p^{a_e}, rho = c p^e
    c, e = rho; out = z()
    for n in range(n_max):
        ex = n*(n - 1) + n*(a_e + 2 - e)          # q^{n(n-1)/2} (aq/rho)^n, with aq/rho = (1/c) p^{a_e + 2 - e}
        if ex > N: break
        num = poch(c, e, 2, n); den = poch(1//c if c in (1, -1) else c, a_e + 2 - e, 2, n)
        term = mul(mul(mono(ex), num), inv(den)); term = sc(term, (-1)**n * (1//c)**n)
        out = add(out, mul(term, alpha(n)))
    pref = mul(pinf(1//c, a_e + 2 - e, 2), inv(pinf(1, a_e + 2, 2)))
    return mul(pref, out)
def sq(alpha_q):        # an alpha as series in q -> series in p (q = p^2)
    def f(n):
        a = alpha_q(n); out = z()
        for i, v in enumerate(a):
            if 2*i <= N: out[2*i] += v
        return out
    return f
rhsAp = bailey_rhs(sq(alphaA), 2, (-1, 1), 40)
rep("Theorem 318 proof: Bailey's lemma on pair A with rho = -p gives alpha_+ (exact)", eq(rhsAp, ap))
lhsBp = bailey_rhs(sq(alphaB), 4, (-1, 2), 40)
lhsBm = bailey_rhs(sq(alphaB), 4, (1, 2), 40)
# Bailey's lemma left side for pair B: sum (-1)^n q^{n(n-1)/2}(aq/rho)^n (rho;q)_n beta_n, beta_n = (1-p^2)/(p^2;p^2)_{2n+1}; beta_eps = p * that / (1 - p^2)
rep("Theorem 318 proof: Bailey's lemma on pair B with rho = -p^2 and rho = +p^2 gives beta_+ and beta_- (times (1 - p^2)/p)",
    eq(mul(mono(1), mul(lhsBp, inv(one_minus(1, 2)))), bp) and eq(mul(mono(1), mul(lhsBm, inv(one_minus(1, 2)))), bm))
quint = z()
for k in range(-6, 7):
    for ee in (21*k*k + 4*k, ):
        if 0 <= ee <= N: quint[ee] += 1
    ee = 21*k*k + 10*k + 1
    if 0 <= ee <= N: quint[ee] -= 1
qprod = mul(mul(pinf(1, 14, 14), mul(pinf(1, 1, 14), pinf(1, 13, 14))), mul(pinf(1, 12, 28), pinf(1, 16, 28)))
quint2 = z()
for k in range(-6, 7):
    for ee, s in ((21*k*k - 11*k, 1), (21*k*k + 25*k + 6, -1)):
        if 0 <= ee <= N: quint2[ee] += s
qprod2 = mul(mul(pinf(1, 14, 14), mul(pinf(1, 6, 14), pinf(1, 8, 14))), mul(pinf(1, 2, 28), pinf(1, 26, 28)))
rep('Theorem 318 proof: the two quintuple-product evaluations (Q = p^14, z = p and z = p^6)', eq(quint, qprod) and eq(quint2, qprod2))
# eta-quotient forms of H
def Hy(c, e):       # H(y) = (1 - p) j(-y p^2; p^2) / ((p; p^2)_inf (-p/y; p^2)_inf), y = c p^e, e in {0, -1}
    # j(x; q) = (x; q)(q/x; q)(q; q), x = -c p^{e+2}, q = p^2
    j = mul(mul(pinf(-c, e + 2, 2), pinf(-1*c, -e, 2) if -e >= 0 else None), pinf(1, 2, 2)) if False else None
    return None
E = lambda d: pinf(1, d, d)
# direct: H(1) = (1-p)(-p^2;p^2)(-1;p^2)(p^2;p^2)/((p;p^2)(-p;p^2)); (-1;p^2)_inf = 2(-p^2;p^2)_inf
H1 = mul(sc(one_minus(1, 1), 2), mul(mul(mul(pinf(-1, 2, 2), pinf(-1, 2, 2)), pinf(1, 2, 2)), inv(mul(pinf(1, 1, 2), pinf(-1, 1, 2)))))
# H(1/p): x = -p, q/x = -p: j(-p; p^2) = (-p;p^2)^2 (p^2;p^2); (-p/y; p^2) = (-p^2; p^2)
H1p = mul(one_minus(1, 1), mul(mul(mul(pinf(-1, 1, 2), pinf(-1, 1, 2)), pinf(1, 2, 2)), inv(mul(pinf(1, 1, 2), pinf(-1, 2, 2)))))
# H(-1/p): x = p, j(p; p^2) = (p;p^2)^2 (p^2;p^2); (-p/y; p^2) = (p^2; p^2)
Hm1p = mul(one_minus(1, 1), mul(mul(mul(pinf(1, 1, 2), pinf(1, 1, 2)), pinf(1, 2, 2)), inv(mul(pinf(1, 1, 2), pinf(1, 2, 2)))))
ok = eq(H1, mul(sc(one_minus(1, 1), 2), mul(mul(mul(E(4), E(4)), E(4)), inv(mul(E(2), E(2))))))
ok &= eq(H1p, mul(one_minus(1, 1), mul(mul(mul(mul(E(2), E(2)), mul(E(2), E(2))), mul(mul(E(2), E(2)), E(2))), inv(mul(mul(mul(E(1), E(1)), E(1)), mul(mul(E(4), E(4)), E(4)))))))
ok &= eq(Hm1p, mul(one_minus(1, 1), mul(E(1), inv(E(2)))))
rep('Theorem 318 (2): eta-quotient forms of H(+1), H(+1/p), H(-1/p) from v114 Lemma P95 (iii) (H(-1) = 0 since j(p^2; p^2) = 0)', ok)
# ---- Theorem 318 (2): cusp exponents from the B_2 formula (own implementation), all cusps k <= 84
def B2(u): u = u - math.floor(u); return u*u - u + 1/6
def expo_poch(a, M, h, k):     # exponent of (p^a; p^M)_inf in units of pi^2 cos(alpha)/(6 k^2 |t|), p = e(h/k) e^{-t}
    g = math.gcd(k, M)
    return -(g*g/M)*6*B2(h*a/g)
def expo_prod(classes, M, h, k, sign=+1):   # prod over n = c mod M, n >= 1, of (1 - p^n)^sign
    return sign*sum(expo_poch(c % M if c % M else M, M, h, k) for c in classes)
def expo_alpha(h, k):  # (p^14; p^28) / prod_{+-3,4,5,7,8,9,11 mod 28}
    return expo_poch(14, 28, h, k) - sum(expo_poch(c, 28, h, k) for c in (3, 25, 4, 24, 5, 23, 7, 21, 8, 20, 9, 19, 11, 17))
def expo_beta(h, k):   # p / [prod_{m != 0,+-4 (14)} (1 - p^{2m}) prod_{m = +-5} (1 - p^{2m})], i.e. classes 2m mod 28
    cls = [m for m in range(1, 14) if m not in (4, 10)] + [5, 9]
    return -sum(expo_poch(2*m, 28, h, k) for m in cls)
def expo_E(d, h, k): return expo_poch(d, d, h, k)
def expo_H1(h, k): return 3*expo_E(4, h, k) - 2*expo_E(2, h, k)
def expo_H1p(h, k): return 7*expo_E(2, h, k) - 3*expo_E(1, h, k) - 3*expo_E(4, h, k)
def expo_Hm1p(h, k): return expo_E(1, h, k) - expo_E(2, h, k)
F7 = Fraction
def fr(x): return F7(x).limit_denominator(1000)
bad = []
for k in range(1, 85):
    for h in range(k):
        if math.gcd(h, k) != 1: continue
        ea, eb = fr(expo_alpha(h, k) + expo_H1(h, k)), fr(expo_beta(h, k) + expo_H1p(h, k))
        em = fr(expo_Hm1p(h, k))
        if k % 2 == 0:
            if em != 1: bad.append(('H(-1/p)', h, k, em))
            if k % 7 != 0 or h % 7 in (2, 5):
                dom, oth = (ea, eb) if k % 4 == 2 else (eb, ea)
                if dom != F7(5, 7) or oth > F7(-43, 7): bad.append(('even +', h, k, ea, eb))
            elif h % 7 in (1, 6):
                exp_pair = (F7(-235, 7), F7(-67, 7)) if k % 4 == 2 else (F7(-67, 7), F7(-235, 7))
                if (ea, eb) != exp_pair: bad.append(('7|k, +-1', h, k, ea, eb))
            else:
                if (ea, eb) != (F7(-43, 7), F7(-43, 7)): bad.append(('7|k, +-3', h, k, ea, eb))
        else:
            if em != F7(-1, 2): bad.append(('odd H(-1/p)', h, k, em))
            if k == 1 and (ea, eb) != (F7(5, 7), F7(5, 7)): bad.append(('k=1', ea, eb))
rep('Theorem 318 (2): exponents of alpha_+H(+1), beta_+H(+1/p), H(-1/p) at every cusp h/k, k <= 84 (B_2 formula)', not bad, str(bad[:6]))
# the parts quoted in the proof: alpha_+ = -2/7 and beta_+ = 13/7 at k = 2 mod 4 (7 not | k); odd k with 7 not | k: both 5/7
sub = []
for k in range(1, 85):
    for h in range(k):
        if math.gcd(h, k) != 1: continue
        if k % 2 and k % 7: sub.append((fr(expo_alpha(h, k) + expo_H1(h, k)), fr(expo_beta(h, k) + expo_H1p(h, k))))
rep('proof of Theorem 318 (2): at every odd k with 7 not | k both terms have exponent 5/7 (k <= 84)', all(x == (F7(5, 7), F7(5, 7)) for x in sub))
odd7 = sorted(set((fr(expo_alpha(h, k) + expo_H1(h, k)), fr(expo_beta(h, k) + expo_H1p(h, k))) for k in range(7, 85, 14) for h in range(k) if math.gcd(h, k) == 1))
print('     (odd k divisible by 7, not covered by the statement: exponent pairs', [(str(a), str(b)) for a, b in odd7], ')')
# ======== Part B: numerics with mpmath
from mpmath import mp, mpf, mpc, exp as mexp, log as mlog, pi as mpi, sqrt as msqrt, sin as msin, cos as mcos, polylog, clsin, quad, inf, findroot, fabs, re as mre, im as mim, arg as marg, nsum
mp.dps = 30
def pinf_num(x, q, nmax=200000):
    r = mpc(1); qk = mpc(1)
    for k in range(nmax):
        f = x*qk; r *= (1 - f); qk *= q
        if abs(f) < mpf(10)**(-mp.dps - 3) and k > 5: break
    return r
def prod_classes_num(p, classes, M):  # prod over n = c mod M of (1 - p^n)
    r = mpc(1)
    for c in classes: r *= pinf_num(p**c, p**M)
    return r
def alpha_num(p):
    return pinf_num(p**14, p**28)/prod_classes_num(p, [3, 25, 4, 24, 5, 23, 7, 21, 8, 20, 9, 19, 11, 17], 28)
def beta_num(p):
    cls = [m for m in range(1, 14) if m not in (4, 10)] + [5, 9]
    return p/prod_classes_num(p, [2*m for m in cls], 28)
def Enum(p, d): return pinf_num(p**d, p**d)
def H1_num(p): return 2*(1 - p)*Enum(p, 4)**3/Enum(p, 2)**2
def H1p_num(p): return (1 - p)*Enum(p, 2)**7/(Enum(p, 1)**3*Enum(p, 4)**3)
def Hm1p_num(p): return (1 - p)*Enum(p, 1)/Enum(p, 2)
def betam_num(p):
    s = mpc(0)
    for j in range(0, 4000):
        tt = sum(p**(21*j*j + A*j + B) for A, B in ((11, 1), (17, 3), (25, 7), (31, 11)))
        s += (-1)**j*tt
        if abs(tt) < mpf(10)**-35: break
    return s
# B_2 exponent formula against the actual products: slope of |t| log|X| between two |t| at the cusps 1/2, 1/4, 1/14, 3/14, 1/3
okB = True; info = []
for (h, k) in ((1, 2), (1, 4), (1, 14), (3, 14), (2, 7)):
    for name, f, ef in (('alpha+H(+1)', lambda p: alpha_num(p)*H1_num(p), lambda: expo_alpha(h, k) + expo_H1(h, k)),
                        ('beta+H(+1/p)', lambda p: beta_num(p)*H1p_num(p), lambda: expo_beta(h, k) + expo_H1p(h, k))):
        al = 0.3; vals = []
        for T in (mpf('0.004'), mpf('0.002')):
            t = T*mexp(-1j*al); p = mexp(2j*mpi*h/k)*mexp(-t)
            vals.append(float(mlog(abs(f(p)))))
        slope = (vals[1]*0.002*2 - vals[0]*0.004)/(0.002*2 - 0.004) if False else None
        # log|X| = E*c/T + b log T + const: eliminate with three points is overkill; use difference quotient of T log|X|
        T1, T2 = 0.004, 0.002
        est = T1*T2*(vals[1] - vals[0])/(T1 - T2)        # c in log|X| = c/T + b log T + d, up to the log term
        pred = ef()*math.pi**2*math.cos(al)/(6*k*k)
        okB &= abs(est - pred) < 0.01*0.004*30 + 0.03*abs(pred)
        info.append('%d/%d %s %.3f vs %.3f' % (h, k, name, est, pred))
rep('B_2 exponents against the actual products at arg t = -0.3 rad (difference quotients of |t| log|X|)', okB, '; '.join(info))
# k = 2 constants: beta_-(-e^{-t/2}) -> -2, the two leading terms of Theorem 318 (2a), (2b) with O(|t|)
okk = True; inf2 = []
for th in (0.0, 0.5, 1.0):
    errs = []
    for T in (mpf('0.04'), mpf('0.02'), mpf('0.01')):
        t = T*mexp(-1j*th); p0 = mexp(-t/2); p = -p0
        e1 = abs(betam_num(p) + 2)
        lead_m = -betam_num(p)*Hm1p_num(p); pred_m = 4*mexp(mpi**2/(12*t))
        lead_p = -alpha_num(p)*H1_num(p) - beta_num(p)*H1p_num(p)
        pred_p = -4*msqrt(2*mpi/(7*t))*msin(3*mpi/7)*mexp(5*mpi**2/(84*t))
        errs.append((float(e1), float(abs(lead_m/pred_m - 1)), float(abs(lead_p/pred_p - 1))))
    r = [errs[i][j]/errs[i + 1][j] for i in range(2) for j in range(3)]
    okk &= all(1.6 < r[3 + j] < 2.7 for j in range(3)) and all(errs[i][j]/float(T_) < 12 for i, T_ in enumerate((0.04, 0.02, 0.01)) for j in range(3))
    inf2.append('arg t = %.1f: |beta_- + 2| %.4f %.4f %.4f; rel. err. (2a) %.4f %.4f %.4f, (2b) %.5f %.5f %.5f' % (th, errs[0][0], errs[1][0], errs[2][0], errs[0][1], errs[1][1], errs[2][1], errs[0][2], errs[1][2], errs[2][2]))
rep('Theorem 318 (2a), (2b) at k = 2: beta_- = -2 + O(t), -beta_-H(-1/p) = 4e^{pi^2/(12t)}(1 + O(t)), the +1 term with -4 sqrt(2pi/7t) sin(3pi/7): errors O(|t|) (beta_- = -2 - 5t + O(t^2))', okk, ' | '.join(inf2))
# beta_- stays bounded at even cusps (Theorem 318 (2a))
mp.dps = 20
vals = []
for (h, k) in ((1, 4), (1, 6), (3, 8), (1, 10)):
    for al in (0, 0.7):
        vals.append(max(float(abs(betam_num(mexp(2j*mpi*h/k)*mexp(-mpf(T)*mexp(-1j*al))))) for T in ('0.004', '0.002', '0.001')))
rep('Theorem 318 (2a): beta_-(e(h/k) e^{-t}) = O(1) at 1/4, 1/6, 3/8, 1/10 (|t| = 0.004 ... 0.001, arg t = 0, -0.7)', max(vals) < 10, 'max %.3f' % max(vals))
mp.dps = 30
# ======== Part C: Lemma P389, Theorems 319-321 at k = 2 (V, E_eps of v118/v120: E_eps(w) = Re(i e^{-i eps} V(w)))
mp.dps = 30
Cl2 = clsin(2, mpi/3)
def Vs(w): return -w**2/4 - polylog(2, -mexp(w))                # strip |Im w| < pi
def Vc(w): return w**2/4 + mpi**2/6 + polylog(2, -mexp(-w))      # continuation for Re w > 0
def Ee(V, e): return mre(1j*mexp(-1j*e)*V)
wp = 2j*mpi/3; vm = -2j*mpi/3
# (1a) on Gamma_-: -Im V descent constant 0.3374, Re V difference = -I2(|r|); on Gamma_+: descent >= 0.02 min(s^2, s) on [20, 90]
I2 = lambda x: quad(lambda u: mlog(2*mcos(0)*0 + 2*__import__('mpmath').cosh(u) - 1)/2, [0, x])
mn = 1e9; okre = True
for i in range(1, 121):
    r = -mpf(i)/10
    d = float(-mim(Vs(r + wp)) + mim(Vs(wp)))
    mn = min(mn, -d/min(r*r, abs(r)))
    okre &= abs(mre(Vs(r + wp)) - mre(Vs(wp)) + I2(abs(r))) < 1e-15
rep('Lemma P389 (1a) on Gamma_-: -Im V(w) + Im V(w_+) <= -0.3374 min(r^2, |r|) and Re V difference = -I_2(|r|)', mn >= 0.3374 - 1e-4 and okre, 'min ratio %.4f' % mn)
mn = 1e9; where = None
for ed in range(20, 91, 5):
    e = mpi*ed/180
    for i in range(1, 161):
        s = mpf(i)/16; w = wp + s*mexp(1j*mpi/4)
        d = float(Ee(Vc(w), e) - Ee(Vc(wp), e))/float(min(s*s, s))
        if -d < mn: mn, where = -d, (ed, float(s))
rep('Lemma P389 (1a) on Gamma_+: E_eps(w) - E_eps(w_+) <= -0.02 min(s^2, s) for eps in [20, 90] (grid)', mn >= 0.02, 'min ratio %.4f at %s' % (mn, where))
# (2b) the identity on piece 1 of Lambda_L and the bound; (2c) on Lambda_R
ok1 = True
for ed in (25, 45, 70, 89):
    e = mpi*ed/180
    for i in range(0, 33):
        s = mpi*i/32; v = -1j*(mpi + s)
        V = (mpi + s)**2/4 - polylog(2, mexp(-1j*s))        # -v^2/4 - Li2(-e^v), -e^v = e^{-is}
        Et = Ee(V, e) - 2*mpi*s*msin(e)
        ok1 &= abs(Et - (mpi**2/12*msin(e) - mpi*s*msin(e) - clsin(2, s)*mcos(e))) < 1e-20
        ok1 &= Et <= Ee(Vs(vm), e) - Cl2*mcos(e) - mpi*s*msin(e) + 1e-20
rep('Lemma P389 (2b): E_tot(-i(pi + s)) = pi^2/12 sin - pi s sin - Cl2(s) cos and the bound on [0, pi]', ok1)
mn = 1e9; where = None
for ed in (25, 30, 35, 40, 45, 55, 70, 85, 89):
    e = mpi*ed/180; base = Ee(Vs(vm), e) - mpf('0.13')*Cl2*mcos(e)
    for i in range(0, 200):
        s = mpf(i)/20 + mpf(1)/1000; v = -1j*mpi + s*mexp(1j*mpi/4)
        Et = Ee(Vc(v), e) - mre(2*mpi*(v + 1j*mpi)*mexp(-1j*e))
        m = float((base - Et)/s)
        if m < mn: mn, where = m, (ed, float(s))
rep('Lemma P389 (2c): on Lambda_R, E_tot <= E_eps(v_-) - 0.13 Cl2 cos(eps) - c_1 s with c_1 > 0 (eps in [25, 89], grid)', mn > 0, 'min of the margin over s: %.4f at %s' % (mn, where))
Cg = quad(lambda u: mpi/3 - __import__('mpmath').atan(msqrt(3)*__import__('mpmath').tanh(u/2)), list(range(0, 81)))   # tail beyond 80 < 1e-30
c30 = 2*Cl2 - Cg
rep('Lemma P389 (3a): C_g = int_0^inf (pi/3 - arctan(sqrt3 tanh(u/2))) du equals Cl2(pi/3) = 1.01494, not 0.635 as in the text', abs(Cg - Cl2) < 1e-20, 'C_g = %.6f' % float(Cg))
lhs = 0.3703**2/0.5 + float(Cg)*math.cos(math.pi/6) + math.pi**2/36*math.sin(math.pi/4)
rep('Lemma P389 (3a) arithmetic with the true C_g: eps <= 30: margin 2Cl2 - C_g = Cl2 (text: 1.38 Cl2); 30 < eps <= 45: 0.274 + %.3f + 0.194 = %.3f < 2 Cl2 cos 45 = %.3f' % (float(Cg)*math.cos(math.pi/6), lhs, 2*float(Cl2)*math.cos(math.pi/4)),
    lhs < 2*float(Cl2)*math.cos(math.pi/4) and abs(math.pi/(12*math.cos(math.pi/4)) - 0.3703) < 1e-4)
# Theorem 320 (1): the envelope inequality h(a) <= -a^2/8 - (ln 2/2) a on a grid, from g, I_1 computed directly
def gfun(a):
    xs = findroot(lambda x: mlog(2*__import__('mpmath').cosh(x) - 1) - a, mpf(a) + 0.5) if a > 0 else mpf(0)
    return a/2*xs - I2(xs)
I1 = lambda a: quad(lambda u: mlog(1 + mexp(-u)), [0, a])
okh = all(gfun(mpf(a)) - mpf(a)**2/2 - I1(mpf(a)) <= -mpf(a)**2/8 - mlog(2)/2*a + 1e-20 for a in [0.05, 0.2, 0.5, 1, 2, 4, 8, 16])
rep('Theorem 320 (1): h(a) = g(a) - a^2/2 - I_1(a) <= -a^2/8 - (ln 2/2) a (grid a in [0.05, 16])', okh)
# the sums themselves: G(eps) = sum_r eps^r c_r a_{-r-1} and G'(eps) as double sums at p = -e^{-t/2}
def sums(t, dps, pfun=None):
    mp.dps = dps
    p = -mexp(-t/2) if pfun is None else pfun(t); lim = mpf(10)**(-dps + 8)
    # w_s, c_r
    w = [mpc(1)]; s = 0; den = mpc(1)
    while True:
        s += 1; den *= (1 - p**(2*s)); ws = p**(s*(s + 1)//2)/den; w.append(ws)
        if abs(ws) < lim*1e-30 and s > 10: break
        if s > 6000: break
    S = len(w)
    def omega(Y):
        tot = mpc(0); Yk = mpc(1)
        for ss in range(S):
            term = w[ss]*Yk; tot += term; Yk *= Y
            if ss > 20 and abs(term) < lim*abs(tot)*1e-10 and abs(Y) <= 1: break
        return tot
    G = {1: mpc(0), -1: mpc(0)}; r = 0; den = mpc(1); pinv = 1/p
    while True:
        if r > 0: den *= (1 - p**(2*r + 1))
        cr = p**(r*r + r)/den
        if abs(cr) < lim*1e-40 and r > 10: break
        ar = omega(pinv**r)
        for e in (1, -1): G[e] += e**r*cr*ar
        r += 1
        if r > 4000: break
    Gp = {1: mpc(0), -1: mpc(0)}; n = 0; pp = mpc(1)
    while True:
        an = omega(p**(n + 1)); term = p**n*pp*an
        for e in (1, -1): Gp[e] += (-e)**(n + 1)*term
        if abs(term) < lim and n > 10: break
        pp *= (1 - p**(2*n + 1)); n += 1
        if n > 20000: break
    for e in (1, -1): Gp[e] *= (1 - p)
    return G, Gp, p
# identity G - G' = alpha H + beta H (v114 Lemma P95 (iv)) at one point, as a cross-check of the code
t0 = mpf('0.2')*mexp(-1j*0.4)
G, Gp, p = sums(t0, 40)
idp = abs(G[1] - Gp[1] - (alpha_num(p)*H1_num(p) + beta_num(p)*H1p_num(p)))/abs(G[1])
idm = abs(G[-1] - Gp[-1] - betam_num(p)*Hm1p_num(p))/abs(G[-1])
rep('code cross-check: G(eps) - G\'(eps) = alpha_eps H(eps) + beta_eps H(eps/p) at |t| = 0.2', idp < 1e-25 and idm < 1e-25, '%.1e, %.1e' % (float(idp), float(idm)))
# Theorem 320 at the radius
vals = []
for T in (mpf('0.08'), mpf('0.04'), mpf('0.02')):
    G, Gp, p = sums(T, 30 + int(4/float(T)))
    mp.dps = 30
    rm = abs(Gp[-1]/(4*mexp(mpi**2/(12*T))) - 1)
    rp = abs(Gp[1]/(-4*msqrt(2*mpi/(7*T))*msin(3*mpi/7)*mexp(5*mpi**2/(84*T))) - 1)
    vals.append((float(abs(G[1])*msqrt(T)), float(abs(G[-1])*msqrt(T)), float(abs(G[1])), float(abs(G[-1])), float(rm), float(rp)))
info = '; '.join('T=%.2f: sqrt(T)|G(+-1)| = %.3f, %.3f (|G| = %.3f, %.3f); rel. err. G\'(-1) %.4f, G\'(+1) %.5f' % ((0.08/2**i,) + v) for i, v in enumerate(vals))
ok = all(v[0] < 3 and v[1] < 3 for v in vals) and all(1.5 < vals[i][5]/vals[i + 1][5] < 2.6 for i in range(2)) and vals[2][4] < vals[1][4] < vals[0][4]
rep('Theorem 320: |G(+-1)| <= C T^{-1/2} at the radius and the radial laws of G\'(-1), G\'(+1)', ok, info)
# ======== Part D: Lemma P390 (dense sampled maximum, not a certificate) and Theorem 321 end to end
import numpy as np
def lam_max(ed, du=0.004, amax=45.0, bmax=55.0):
    e = math.radians(ed); th = complex(math.sin(e), -math.cos(e))
    u = np.arange(0.0, max(amax, bmax) + du, du); um = u[:-1] + du/2
    f1 = -np.log(np.abs(1 - np.exp(-um*th))); f2 = -np.log(np.abs(1 + np.exp(-um*th)))
    # first cell of f1 integrated exactly enough: int_0^du -log|1 - e^{-u th}| ~ du(1 - log du)
    f1[0] = 1 - math.log(du)
    G1 = np.concatenate([[0], np.cumsum(f1*du)]); G2 = np.concatenate([[0], np.cumsum(f2*du)])
    a1 = math.pi/(2*math.cos(e)); ia = np.arange(int(math.ceil(a1/du)), int(amax/du) + 1, 5); ib = np.arange(0, int(bmax/du) + 1, 5)
    A = u[ia][:, None]; B = u[ib][None, :]
    L = -math.sin(e)/2*(A*A - A*B + B*B/2) + G2[ia][:, None] + G1[ib][None, :]
    i, j = np.unravel_index(np.argmax(L), L.shape)
    return float(L[i, j] - 0.4*math.cos(0)*0 - float(Cl2)*math.cos(e)), float(A[i, 0]), float(B[0, j]), a1
mx = -1e9; where = None
for ed in [6, 6.5, 7, 8, 9, 10, 12, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 70, 80]:
    v, a, b, a1 = lam_max(ed)
    if v > mx: mx, where = v, (ed, round(a, 3), round(b, 3), round(a1, 3))
rep('Lemma P390: max over a >= a_1(eps), b >= 0 of Lambda - Cl2 cos(eps) < -0.02 on [6, 80] (dense grid, not a certificate)', mx < -0.02, 'max %.4f at (eps, a, b, a_1) = %s' % (mx, where))
e60 = math.radians(60)
v60 = -math.sin(e60)/4*(math.pi/(2*math.cos(e60)))**2 + math.pi**2/(6*math.sin(e60)) + float(polylog(2, mexp(-mpi/2*math.tan(e60))))/math.sin(e60)
rep('Lemma P390 at 60 degrees: the analytic bound equals -0.16012', abs(v60 + 0.16012) < 5e-5, '%.5f' % v60)
# Theorem 321: G(+-1) and G'(+-1) on rays, against the laws
mp.dps = 30
kap = msqrt(2)*mpf(3)**(-0.25)
Aamp = {e: kap/2*(1/(1 - e*mexp(-1j*mpi/6)/2) - 1j/(1 + e*mexp(-1j*mpi/6)/2)) for e in (1, -1)}
rows = []; ok321 = True
for ed, rhos in ((30, (0.08, 0.04)), (50, (0.08, 0.04)), (70, (0.08, 0.04))):
    e = mpi*ed/180; errs = []
    for rho in rhos:
        t = mpf(rho)*(msin(e) - 1j*mcos(e))
        dps = 30 + int(float(mpi**2/(3*msin(e)*rho))/2.3)
        G, Gp, p = sums(t, dps); mp.dps = 30
        main = {k_: Aamp[k_]*mexp(-1j*Cl2/t) for k_ in (1, -1)}
        lawm = main[-1] + 4*mexp(mpi**2/(12*t))
        lawp = main[1] - 4*msqrt(2*mpi/(7*t))*msin(3*mpi/7)*mexp(5*mpi**2/(84*t))
        sp = max(abs(main[1]), abs(lawp - main[1])); sm = max(abs(main[-1]), abs(lawm - main[-1]))
        errs.append([float(abs(G[1]/main[1] - 1)), float(abs(G[-1]/main[-1] - 1)), float(abs(Gp[1] - lawp)/sp), float(abs(Gp[-1] - lawm)/sm)])
    rat = [errs[0][j]/errs[1][j] for j in range(4)]
    ok321 &= all(1.5 < r_ < 3.2 for r_ in rat) and all(errs[i][j]/rhos[i] < 7 for i in range(2) for j in range(4))   # G'(-1) carries beta_- = -2 - 5t + O(t^2)
    rows.append('%d deg: G(+1) %.4f->%.4f, G(-1) %.4f->%.4f, G\'(+1) %.4f->%.4f, G\'(-1) %.4f->%.4f' % (ed, errs[0][0], errs[1][0], errs[0][1], errs[1][1], errs[0][2], errs[1][2], errs[0][3], errs[1][3]))
rep('Theorem 321 end to end at 30, 50, 70 degrees, rho = 0.08 -> 0.04 (errors relative to the larger of the two terms)', ok321, '; '.join(rows))
# ======== Part E: odd cusps (Lemma P391, Theorem 322)
mp.dps = 30
phi = (1 + msqrt(5))/2
def A0(h, k):
    zt = mexp(2j*mpi*h/k); u0 = phi**(-mpf(2)/k)
    r = msqrt(2)*mpf(5)**(-0.25)*phi**(mpf(1)/2 - mpf(1)/(2*k))
    for b in range(1, k):
        r *= ((1 - zt**(2*b)*u0)/(1 - zt**(2*b)))**(1 - mpf(b)/k)
    return r
def Bn(h, k, n):
    zt = mexp(2j*mpi*h/k); u0 = phi**(-mpf(2)/k); tot = mpc(0); den = mpc(1)
    for r in range(k):
        if r > 0: den *= (1 - zt**(2*r)*u0)
        tot += zt**(r*(r + 1)//2 + r*(n + 1))*phi**(-mpf(r)/k)/den
    return phi**(-mpf(n + 1)/k)*tot
def Aeps(h, k, e):
    if k == 1: return -e/phi
    zt = mexp(2j*mpi*h/k); tot = mpc(0); pc = mpc(1)
    for n in range((k - 1)//2 + 1):
        tot += (-e)**(n + 1)*zt**n*pc*Bn(h, k, n)
        pc *= (1 - zt**(2*n + 1))
    return (1 - zt)*tot
def omega0(p, Y, dps):
    mp.dps = dps; tot = mpc(0); den = mpc(1); s = 0; lim = mpf(10)**(-dps + 5)
    while True:
        if s > 0: den *= (1 - p**(2*s))
        term = p**(s*(s + 1)//2)*Y**s/den; tot += term
        if s > 20 and abs(term) < lim*max(1, abs(tot)): break
        s += 1
    return tot
ok = True; info = []
for (h, k) in ((0, 1), (1, 3), (2, 3), (1, 5), (3, 5), (2, 7)):
    for al in (0, 30, -45):
        for n in (0, 2):
            errs = []
            for T in (mpf('0.02'), mpf('0.01')):
                mp.dps = 30
                t = T*mexp(-1j*mpi*al/180); p = mexp(2j*mpi*h/k)*mexp(-t)
                dps = 30 + int(float(mpi**2/(12*k*k*T*mcos(mpi*al/180)))/2.3)
                om = omega0(p, p**(n + 1), dps); mp.dps = 30
                errs.append(float(abs(om - A0(h, k)*Bn(h, k, n)*mexp(mpi**2/(20*k*k*t)))/abs(A0(h, k)*mexp(mpi**2/(20*k*k*t)))))   # additive error, see below
            good = 1.6 < errs[0]/errs[1] < 2.5 and errs[1] < 0.2
            ok &= good
            if not good: info.append('FAILED %d/%d %d deg n=%d: %.4f -> %.4f' % (h, k, al, n, errs[0], errs[1]))
            if n == 0 and al != 30: info.append('%d/%d, %d deg: %.4f -> %.4f' % (h, k, al, errs[0], errs[1]))
rep('Lemma P391 (1): omega_0(p^{n+1}) = A_0 B_{h,k}(n) exp(pi^2/(20k^2 t)) + O(|t| exp(pi^2 cos(alpha)/(20k^2|t|))) at 6 odd cusps, alpha = 0, 30, -45, n = 0, 2 (error / |A_0 e^{pi^2/(20k^2 t)}|)', ok, '; '.join(info))
zs = []
mp.dps = 40
for k in range(3, 30, 2):
    for h in range(1, k):
        if math.gcd(h, k) != 1: continue
        for n in range(0, (k - 1)//2 + 1):
            if abs(Bn(h, k, n)) < mpf(10)**-30: zs.append((h, k, n))
mp.dps = 30
rep('Lemma P391 (1) as stated with (1 + O(|t|)) fails where B_{h,k}(n) = 0: this happens, e.g. B_{1,5}(1) = B_{2,5}(2) = 0 (all zeros with n <= (k-1)/2, k < 30, have 5 | k); only the additive form holds there, which is what Theorem 322 uses',
    len(zs) > 0 and all(k_ % 5 == 0 for (_, k_, _) in zs), 'zeros (h, k, n): %s' % zs[:8])
# A_eps(h, k) != 0 for all odd k <= 45 (floating point, not a certificate), the minimum and where
mp.dps = 25
mn = (1e9, None)
cnt = 0
for k in range(1, 46, 2):
    for h in range(k):
        if math.gcd(h, k) != 1: continue
        cnt += 1
        for e in (1, -1):
            v = float(abs(Aeps(h, k, e)))
            if v < mn[0]: mn = (v, (h, k, e))
rep('Theorem 322 (2): |A_eps(h, k)| > 0 for all %d odd cusps 1 <= k <= 45 (text: 423; min 0.15829 at (34, 35, +1))' % cnt, mn[0] > 0.1 and cnt == 423, 'min %.5f at %s' % mn)
# Lemma P391 (3): the tail sum over n >= (k+1)/2 is O(|t|) (double precision; the constant is reached only for small |t|)
def tail_ratio(k, h, T, al):
    t = T*cmath.exp(-1j*math.radians(al)); p = cmath.exp(2j*math.pi*h/k)*cmath.exp(-t)
    tot = 0.0; pc = 1; pn = 1; n = 0
    while True:
        if n >= (k + 1)//2: tot += abs(pn*pc)
        if n > 50 and abs(pn) < 1e-18: break
        pc *= (1 - p**(2*n + 1)); pn *= p; n += 1
    return tot/T
ok = True; info = []
for (k, h) in ((1, 0), (3, 1), (5, 1), (5, 2), (7, 1), (9, 2)):
    for al in (0, 45, -30):
        v = [tail_ratio(k, h, T, al) for T in (0.000625, 0.00015625, 0.0000390625)]
        ok &= abs(v[2]/v[1] - 1) < 0.05
        if al != -30: info.append('%d/%d, %d deg: %.1f %.1f %.1f' % (h, k, al, *v))
rep('Lemma P391 (3): sum_{n >= (k+1)/2} |p^n (p; p^2)_n| / |t| converges to a constant (|t| = 0.000625, 0.00016, 0.00004; large constants, e.g. 30 at 1/3 and 415 at 1/7)', ok, '; '.join(info))
# Theorem 322 (1) end to end: G'(eps) at odd cusps against C t^{delta} exp(pi^2/(20 k^2 t))
def Gprime_float(p):
    out = {}
    # omega_0(Y) = sum_s p^{s(s+1)/2} Y^s/(p^2; p^2)_s, with the weights precomputed
    w = [1]; den = 1; s_ = 0
    while True:
        s_ += 1; den *= (1 - p**(2*s_)); ws = p**(s_*(s_ + 1)//2)/den; w.append(ws)
        if abs(ws) < 1e-30 and s_ > 10: break
    tots = {1: 0, -1: 0}; pc = 1; pn = 1; n = 0
    while True:
        Y = p**(n + 1); om = 0; Yk = 1
        for ws in w:
            om += ws*Yk; Yk *= Y
            if abs(Yk) < 1e-30: break
        term = pn*pc*om
        for e in (1, -1): tots[e] += (-e)**(n + 1)*term
        if n > 30 and abs(pn) < 1e-17: break
        pc *= (1 - p**(2*n + 1)); pn *= p; n += 1
    return {e: (1 - p)*tots[e] for e in (1, -1)}
ok = True; info = []
for (h, k, al) in ((0, 1, 0), (0, 1, 40)):
    for e in (1, -1):
        errs = []
        for T in (mpf('0.04'), mpf('0.02')):
            mp.dps = 30
            t = T*mexp(-1j*mpi*al/180); p = mexp(-t)
            dps = 30 + int(float(mpi**2/(12*T*mcos(mpi*al/180)))/2.3)
            mp.dps = dps; tot = mpc(0); pc = mpc(1); pn = mpc(1); n = 0
            while True:
                term = pn*pc*omega0(p, p**(n + 1), dps); mp.dps = dps
                tot += (-e)**(n + 1)*term
                if n > 30 and abs(pn) < mpf(10)**(-dps + 10): break
                pc *= (1 - p**(2*n + 1)); pn *= p; n += 1
            Gp_ = (1 - p)*tot; mp.dps = 30
            pred = A0(h, k)*Aeps(h, k, e)*t*mexp(mpi**2/(20*t))
            errs.append(float(abs(Gp_/pred - 1)))
        ok &= 1.5 < errs[0]/errs[1] < 2.6
        info.append('%d/%d %d deg eps=%+d: %.4f -> %.4f' % (h, k, al, e, errs[0], errs[1]))
for (h, k, al) in ((1, 3, 0), (1, 3, -30), (2, 5, 20), (1, 5, 45)):
    errs = {1: [], -1: []}
    for T in (0.004, 0.002, 0.001):
        t = T*cmath.exp(-1j*math.radians(al)); p = cmath.exp(2j*math.pi*h/k)*cmath.exp(-t)
        Gp_ = Gprime_float(p)
        for e in (1, -1):
            pred = complex(A0(h, k)*Aeps(h, k, e))*cmath.exp(math.pi**2/(20*k*k*t))
            errs[e].append(abs(Gp_[e]/pred - 1))
    for e in (1, -1):
        r_ = errs[e]
        ok &= 1.5 < r_[1]/r_[2] < 2.6 and r_[2] < 0.1
        info.append('%d/%d %d deg eps=%+d: %.4f -> %.4f -> %.4f' % (h, k, al, e, *r_))
rep("Theorem 322 (1): G'(eps) = C_{h,k,eps} t^{delta_{k,1}} exp(pi^2/(20k^2 t))(1 + O(|t|)) at 0/1, 1/3, 2/5, 1/5 (k = 1: |t| = 0.04, 0.02; k >= 3: |t| = 0.004, 0.002, 0.001)", ok, '; '.join(info))
# Theorem 322 (3) at k = 1: G(-1) and G(+1) from the double sum
ok = True; info = []
for al in (0, 40):
    d1 = []
    for T in (mpf('0.08'), mpf('0.04')):
        t = T*mexp(-1j*mpi*al/180)
        G, Gp, p = sums(t, 30 + int(float(mpi**2/(3*T*mcos(mpi*al/180)))/2.3), pfun=lambda tt: mexp(-tt)); mp.dps = 30
        d1.append(float(mlog(abs(G[-1])) - (mpi**2*mcos(mpi*al/180)/(20*T) + mlog(T) + mlog(msqrt(2)*mpf(5)**(-0.25)/phi))))
        if al == 0:
            info.append('T=%.2f: log|G(+1)| - 5pi^2/(42T) - (1/2)log T = %.4f' % (T, float(mlog(abs(G[1])) - 5*mpi**2/(42*T) - mlog(T)/2)))
    ok &= abs(d1[1]) < abs(d1[0]) and abs(d1[1]) < 0.1
    info.append('alpha=%d: log|G(-1)| - law = %.4f -> %.4f' % (al, d1[0], d1[1]))
rep('Theorem 322 (3): log|G(-1)| at k = 1 and the 5pi^2/(42|t|) rate of G(+1) on the radius', ok, '; '.join(info))
print('all pass' if all(res) else '%d FAIL' % res.count(False))
