# Ancillary program to 'The fifth-order mock theta functions psi_0, psi_1, f_0, f_1 modulo 4'.
# Sections 2 to 4: the functions, the Bailey pairs, the four Hecke-Rogers identities, the bijection with the
# fundamental domain of 15y^2 - x^2 = D, the number of representations, the parity, and Lemma 2.4.
# Exact integer power series up to q^259. Python 3, no packages. Run without arguments.
import sys, time
from math import isqrt
N = 260
t0 = time.time(); results = []
def chk(name, cond, note=''):
    results.append(bool(cond)); print(('PASS  ' if cond else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
def mul(a, b):
    c = [0]*N
    for i, x in enumerate(a):
        if x:
            for k in range(N-i):
                y = b[k]
                if y: c[i+k] += x*y
    return c
def add(a, b): return [x+y for x, y in zip(a, b)]
def sc(a, k): return [k*x for x in a]
def mono(e, c=1):
    a = [0]*N
    if 0 <= e < N: a[e] = c
    return a
one = mono(0)
def inv(a):
    assert a[0] in (1, -1); b = [0]*N; b[0] = a[0]
    for n in range(1, N): b[n] = -a[0]*sum(a[k]*b[n-k] for k in range(1, n+1))
    return b
def poch(a_e, a_c, step, n):      # (a_c q^a_e ; q^step)_n
    p = one
    for k in range(n):
        e = a_e + step*k
        if e >= N: break
        p = mul(p, add(one, mono(e, -a_c)))
    return p
def qpoch_inf(a_e, a_c, step): return poch(a_e, a_c, step, N)
tri = lambda n: n*(n+1)//2
# the functions
psi0 = [0]*N; psi1 = [0]*N; M0 = [0]*N; M1 = [0]*N
n = 0
while tri(n) < N:
    psi1 = add(psi1, mul(mono(tri(n)), poch(1, -1, 1, n)))          # q^{n(n+1)/2} (-q;q)_n
    M1 = add(M1, sc(mul(mono(tri(n)), poch(1, 1, 1, n)), (-1)**n))  # (-1)^n q^{n(n+1)/2} (q;q)_n
    psi0 = add(psi0, mul(mono(tri(n+1)), poch(1, -1, 1, n)))        # q^{(n+1)(n+2)/2} (-q;q)_n
    M0 = add(M0, sc(mul(mono(tri(n+1)), poch(1, 1, 1, n)), (-1)**n))
    n += 1
th4 = [0]*N
for k in range(-isqrt(N)-1, isqrt(N)+2):
    if k*k < N: th4[k*k] += (-1)**k
chk('Section 2: theta_4 = (q;q)/(-q;q)', mul(th4, qpoch_inf(1, -1, 1)) == qpoch_inf(1, 1, 1))
chk('(2.2): psi_0 = M_0, psi_1 = M_1 (mod 2)', all((a-b) % 2 == 0 for a, b in zip(psi0, M0)) and all((a-b) % 2 == 0 for a, b in zip(psi1, M1)))
# Section 3: Bailey pairs.  Laurent polynomials as dicts
def pmul(a, b):
    c = {}
    for i, x in a.items():
        for k, y in b.items(): c[i+k] = c.get(i+k, 0) + x*y
    return {k: v for k, v in c.items() if v}
def padd(a, b, s=1):
    c = dict(a)
    for k, y in b.items(): c[k] = c.get(k, 0) + s*y
    return {k: v for k, v in c.items() if v}
def ppoch(n):
    p = {0: 1}
    for k in range(1, n+1): p = pmul(p, {0: 1, k: -1})
    return p
def pdivexact(a, b):       # exact division of polynomials (dict), b monic-ish with b[0] = 1
    a = dict(a); out = {}
    lo = min(b)
    it = 0
    while a:
        it += 1; assert it < 100000, 'not divisible'
        k = min(a); c = a[k]//b[lo]; out[k-lo] = c
        a = padd(a, pmul({k-lo: c}, b), -1)
    return out
def W(Nn, M): 
    tot = {}
    for k in range(M+1): tot = padd(tot, pmul({k*(k-1)//2: (-1)**k}, pdivexact(ppoch(Nn-k), ppoch(k))))
    return tot
def R1(r):
    d = {}
    for s in range(-r, r+1): d = padd(d, {2*r*r + r - s*(3*s+1)//2: (-1)**s})
    return d
def R0(r):
    d = {}
    for s in range(-r, r): d = padd(d, {2*r*r - r - s*(3*s+1)//2: -(-1)**s})
    return d
ok = all(W(2*r, r) == R1(r) for r in range(0, 9)) and all(W(2*r-1, r-1) == R0(r) for r in range(1, 9))
chk('proof of Lemma 3.2: S_r = R^(1)_r (r <= 8), T_r = R^(0)_r (1 <= r <= 8), exact polynomials', ok)
ok = all(padd(W(Nn, M), pmul({Nn: 1}, W(Nn-1, M))) == padd(W(Nn-1, M), pmul({Nn-1: 1}, W(Nn-2, M-1))) for Nn in range(3, 14) for M in range(1, (Nn-1)//2 + 1))
chk('proof of Lemma 3.2, (3.8): W(N,M) + q^N W(N-1,M) = W(N-1,M) + q^(N-1) W(N-2,M-1), 3 <= N <= 13, 1 <= M <= (N-1)/2', ok)
ok = all(padd(W(2*r-1, r-1), pmul({2*r-1: 1}, W(2*r-2, r-1))) == {r*(r-1)//2: -(-1)**r} and padd(W(2*r, r), pmul({2*r: 1}, W(2*r-1, r-1))) == {r*(r+1)//2: (-1)**r} for r in range(1, 9))
chk('proof of Lemma 3.2, (3.9): the two coupled recurrences, 1 <= r <= 8', ok)
# inversion: alpha_r from beta
def to_ser(p):
    a = [0]*N
    for k, v in p.items():
        assert k >= 0
        if k < N: a[k] += v
    return a
def alpha1(r):   # alpha^(1)_r = q^{2r^2+r} (1-q^{2r+1})/(1-q) sum_{s=-r}^{r} (-1)^s q^{-s(3s+1)/2}
    return mul(mul(to_ser(R1(r)), add(one, mono(2*r+1, -1))), inv(add(one, mono(1, -1))))
def alpha0(r):
    if r == 0: return [0]*N
    return mul(to_ser(R0(r)), add(one, mono(2*r, -1)))       # (1 - q^{2r}) T_r = q^{2r^2-r}(q^{2r}-1) sum
ok = True
for n in range(0, 8):
    s1 = [0]*N; s0 = [0]*N
    for r in range(0, n+1):
        s1 = add(s1, mul(alpha1(r), inv(mul(poch(1, 1, 1, n-r), poch(2, 1, 1, n+r)))))
        s0 = add(s0, mul(alpha0(r), inv(mul(poch(1, 1, 1, n-r), poch(1, 1, 1, n+r)))))
    ok = ok and s1 == one and s0 == (one if n >= 1 else [0]*N)
chk('Lemma 3.2: the two Bailey pairs, n <= 7 (as power series to q^%d)' % N, ok)
# the inversion formula itself, for the two beta sequences, r <= 7
ok = True
for r in range(1, 8):
    a1 = [0]*N; a0 = [0]*N
    for j in range(0, r+1):
        k = r - j
        term1 = mul(mul(poch(2, 1, 1, r+j-1), inv(poch(1, 1, 1, k))), mono(k*(k-1)//2, (-1)**k))
        a1 = add(a1, term1)
        if j >= 1: a0 = add(a0, mul(mul(poch(1, 1, 1, r+j-1), inv(poch(1, 1, 1, k))), mono(k*(k-1)//2, (-1)**k)))
    a1 = mul(a1, add(one, mono(2*r+1, -1))); a0 = mul(a0, add(one, mono(2*r, -1)))
    ok = ok and a1 == alpha1(r) and a0 == alpha0(r)
chk('(3.5): the inversion formula gives alpha^(1), alpha^(0), 1 <= r <= 7', ok)
# Section 3 (b): the four cone sums
def cone(alpha, signf):
    a = [0]*N
    for r in range(-40, 41):
        for s in range(-70, 71):
            if 3*abs(10*r+alpha) > 5*abs(6*s+1):
                e2 = 5*r*r + alpha*r - 3*s*s - s; assert e2 % 2 == 0; e = e2//2
                assert e >= 0
                if e < N: a[e] += signf(r, s)
    return a
sg = lambda v: 1 if v > 0 else -1
C_psi0 = cone(1, lambda r, s: sg(10*r+1)*(-1)**s); C_psi1 = cone(3, lambda r, s: sg(10*r+3)*(-1)**s)
C_M0 = cone(1, lambda r, s: (-1)**(r+s)); C_M1 = cone(3, lambda r, s: (-1)**(r+s))
chk('Theorem 3.1: theta_4 psi_0 = cone sum (alpha = 1, sign sgn(10r+1)(-1)^s), to q^%d' % N, mul(th4, psi0) == C_psi0)
chk('Theorem 3.1: theta_4 psi_1 = cone sum (alpha = 3, sign sgn(10r+3)(-1)^s)', mul(th4, psi1) == C_psi1)
chk('Theorem 3.1: M_0 = -F_3(1,1;q) = cone sum (alpha = 1, sign (-1)^(r+s))', M0 == C_M0)
chk('Theorem 3.1: M_1 = F_1(1,1;q) = cone sum (alpha = 3, sign (-1)^(r+s))', M1 == C_M1)
# the half-plane forms (Andrews (6.7), Wang (5.10); BLR (3.8) at k = l = 1)
def half(kind):
    a = [0]*N
    for n_ in range(0, 40):
        if kind in ('psi1', 'M1'):
            for j in range(-n_, n_+1):
                e = n_*(5*n_+3)//2 - j*(3*j+1)//2; c = (-1)**j * ((-1)**n_ if kind == 'M1' else 1)
                if e < N: a[e] += c
                if e + 2*n_+1 < N: a[e+2*n_+1] -= c
        else:
            if n_ == 0: continue
            for j in range(-n_, n_):
                e = n_*(5*n_-1)//2 - j*(3*j+1)//2
                if kind == 'psi0':
                    c = -(-1)**j
                    if e < N: a[e] += c
                    if e + n_ < N: a[e+n_] -= c
                else:
                    c = (-1)**(n_+j)       # -F_3 = + sum (-1)^{n+nu} q^{...}(1+q^n)
                    if e < N: a[e] += c
                    if e + n_ < N: a[e+n_] += c
    return a
chk('the forms of Andrews (6.7) / Wang (5.15), Wang (5.10), and BLR (3.8) at k = l = 1 are the same sums', half('psi1') == C_psi1 and half('psi0') == C_psi0 and half('M1') == C_M1 and half('M0') == C_M0)
a63 = [0]*N   # Andrews (6.3) corrected: 1 + 2 psi_0 = (1/theta_4)(1 + 2 sum_{n>=1} (-1)^n q^{n^2+n} - 2 sum_{n>=1,|j|<n} (-1)^j q^{n(5n-1)/2 - j(3j+1)/2}(1-q^n))
a63p = [0]*N  # as printed, with q^{2n^2+n}
a63[0] += 1; a63p[0] += 1
for n_ in range(1, 40):
    if n_*n_+n_ < N: a63[n_*n_+n_] += 2*(-1)**n_
    if 2*n_*n_+n_ < N: a63p[2*n_*n_+n_] += 2*(-1)**n_
    for j in range(-n_+1, n_):
        e = n_*(5*n_-1)//2 - j*(3*j+1)//2
        for arr in (a63, a63p):
            if e < N: arr[e] -= 2*(-1)**j
            if e+n_ < N: arr[e+n_] += 2*(-1)**j
lhs63 = mul(th4, add(one, sc(psi0, 2)))
chk('Andrews (6.3) with q^(n^2+n) holds; as printed (q^(2n^2+n)) it fails', lhs63 == a63 and lhs63 != a63p, 'first difference of the printed form at q^%d' % next(i for i in range(N) if lhs63[i] != a63p[i]))
# Section 4: the fundamental domain
def FD(D):
    out = []
    y = 1
    while 15*y*y - 9*y*y < D + 1:       # x < 3y: 15y^2 - x^2 > 6y^2, so 6y^2 < D
        x2 = 15*y*y - D
        if x2 > 0:
            x = isqrt(x2)
            if x*x == x2 and 0 < x < 3*y: out.append((x, y))
        y += 1
    return out
kap = {0: {1: 1, 4: 1, 26: 1, 29: 1, 11: -1, 14: -1, 16: -1, 19: -1}, 1: {2: 1, 7: 1, 23: 1, 28: 1, 8: -1, 13: -1, 17: -1, 22: -1}}
def chi60(d):
    d %= 60
    return {1: 1, 7: 1, 11: 1, 17: 1, 43: 1, 49: 1, 53: 1, 59: 1, 13: -1, 19: -1, 23: -1, 29: -1, 31: -1, 37: -1, 41: -1, 47: -1}.get(d, 0)
def jac(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
chk('chi_60(d) = (15/d) (Jacobi) for odd d < 2000 prime to 15', all(chi60(d) == jac(15, d) for d in range(1, 2000, 2) if d % 3 and d % 5))
okA = okR = okpar = okbij = True; nbij = 0
for i, (alpha, delta, Mi, psi) in enumerate(((1, -1, M0, psi0), (3, 11, M1, psi1))):
    # the bijection, point by point
    pts = {}
    for r in range(-40, 41):
        for s in range(-70, 71):
            X = 10*r + alpha; Y = 6*s + 1
            if 3*abs(X) > 5*abs(Y):
                e = (5*r*r + alpha*r - 3*s*s - s)//2
                if e < N:
                    x = (3*abs(X) - 5*abs(Y))//2; y = (abs(X) - abs(Y))//2; D = 60*e + delta
                    okbij = okbij and 15*y*y - x*x == D and y > 0 and 0 < x < 3*y and (x % 30) in kap[i] and kap[i][x % 30] == (-1)**(r+s) and (x, y) not in pts.setdefault(D, set())
                    pts[D].add((x, y)); nbij += 1
    for n_ in range(0, N):
        D = 60*n_ + delta
        if D <= 0: continue
        F = FD(D)
        okbij = okbij and set(F) == pts.get(D, set())
        A = sum(1 for x, y in F if kap[i][x % 30] == 1); B = len(F) - A
        okA = okA and A - B == Mi[n_]
        okR = okR and 2*len(F) == sum(chi60(d) for d in range(1, D+1) if D % d == 0)
        # parity: odd iff D = p^{4a+1} m^2
        m = D; fac = {}
        p = 2
        while p*p <= m:
            while m % p == 0: fac[p] = fac.get(p, 0) + 1; m //= p
            p += 1
        if m > 1: fac[m] = fac.get(m, 0) + 1
        odd_form = sum(1 for e in fac.values() if e % 2) == 1 and [e for e in fac.values() if e % 2][0] % 4 == 1
        okpar = okpar and (psi[n_] % 2 == 1) == odd_form and (psi[n_] - len(F)) % 2 == 0
chk('Proposition 4.1: cone points <-> fundamental domain, sign (-1)^(r+s) = kappa(x mod 30)', okbij, '%d points' % nbij)
chk('Proposition 4.1: the coefficients of M_0, M_1 are A - B', okA)
chk('Proposition 4.2: R(D) = (1/2) sum_{d | D} chi_60(d), D = 60n - 1, 60n + 11, n < %d' % N, okR)
chk('Corollary 4.3: c(psi_i; n) = R(D) mod 2, odd iff D = p^(4a+1) m^2', okpar)
# Section 2: f_0, f_1 and Watson's (C_0), (C_1)
f0 = [0]*N; f1 = [0]*N; phi0 = [0]*N; phi1 = [0]*N; F0 = [0]*N; F1 = [0]*N
n = 0
while n*n < N:
    f0 = add(f0, mul(mono(n*n), inv(poch(1, -1, 1, n)))); f1 = add(f1, mul(mono(n*n+n), inv(poch(1, -1, 1, n))))
    phi0 = add(phi0, mul(mono(n*n), poch(1, -1, 2, n))); phi1 = add(phi1, mul(mono((n+1)**2), poch(1, -1, 2, n)))
    F0 = add(F0, mul(mono(2*n*n), inv(poch(1, 1, 2, n)))); F1 = add(F1, mul(mono(2*n*n+2*n), inv(poch(1, 1, 2, n+1))))
    n += 1
def sub_q(a, k, sign=1):      # a(sign*q^k)
    b = [0]*N
    for i, x in enumerate(a):
        if i*k < N: b[i*k] += x*(sign**i)
    return b
shift = lambda a, k: ([0]*k + a)[:N] if k >= 0 else a[-k:] + [0]*(-k)
lhs = add(add(sub_q(f0, 1, -1), sc(sub_q(F0, 2), 2)), sc(one, -2)); rhs = add(sub_q(phi0, 2, -1), sub_q(psi0, 1, -1))
c0 = lhs[:N-2] == rhs[:N-2]
lhs = add(sub_q(f1, 1, -1), sc(shift(sub_q(F1, 2), 1), -2)); rhs = add(shift(sub_q(phi1, 2, -1), -1), sub_q(psi1, 1, -1))
c1 = lhs[:N-2] == rhs[:N-2]
chk("Watson's (C_0) and (C_1) (first equality of each), as power series", c0 and c1)
chk('Lemma 2.4: c(f_0; 2m+1) = c(psi_0; 2m+1), c(f_1; 2m) = c(psi_1; 2m)', all(f0[k] == psi0[k] for k in range(1, N, 2)) and all(f1[k] == psi1[k] for k in range(0, N, 2)))
print('first coefficients: psi_0', psi0[:12], ' psi_1', psi1[:12], ' M_0', M0[:10], ' M_1', M1[:10])
print('\n%d checks, %d passed, %d failed; %.0f s' % (len(results), sum(results), len(results)-sum(results), time.time()-t0))
