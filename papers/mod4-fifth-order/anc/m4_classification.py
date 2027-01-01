# Ancillary program to 'The fifth-order mock theta functions psi_0, psi_1, f_0, f_1 modulo 4'.
# Section 8 and the statements of Section 2: Theorem 2.2 and Corollary 2.3 directly against the coefficients
# modulo 4 for n <= 30000, the character chi_0 on Z[sqrt15], Lemmas 8.1 to 8.4.
# Exact integer arithmetic. Python 3, no packages. Run without arguments.
import time
from math import isqrt, gcd
t0 = time.time(); results = []
pm = lambda n: 1 if n % 2 == 0 else -1
def chk(name, cond, note=''):
    results.append(bool(cond)); print(('PASS  ' if cond else 'FAIL  ') + name + ('   [' + note + ']' if note else ''))
NN = 30001                      # coefficients n < NN
DMAX = 60*NN + 12
spf = list(range(DMAX+1))       # smallest prime factor
for i in range(2, isqrt(DMAX)+1):
    if spf[i] == i:
        for k in range(i*i, DMAX+1, i):
            if spf[k] == k: spf[k] = i
def factor(m):
    f = {}
    while m > 1:
        p = spf[m]; f[p] = f.get(p, 0) + 1; m //= p
    return f
def leg(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p-1)//2, p) == 1 else -1
NP = {7, 17, 43, 53}            # non-principal split classes mod 60
PS = {1, 11, 49, 59}            # principal split
chi60 = lambda d: 1 if d % 60 in NP | PS else -1
# the coefficients modulo 4
def psi_coeffs(shift):
    a = [0]*NN; P = [0]*NN; P[0] = 1; n = 0
    while (n+shift)*(n+shift+1)//2 < NN:
        e = (n+shift)*(n+shift+1)//2
        for k in range(NN-e): a[e+k] = (a[e+k] + P[k]) % 4
        n += 1
        for k in range(NN-1, n-1, -1): P[k] = (P[k] + P[k-n]) % 4      # times (1 + q^n)
    return a
psi1 = psi_coeffs(0); psi0 = psi_coeffs(1)
def f_coeffs(lin):
    a = [0]*NN; P = [0]*NN; P[0] = 1; n = 0
    while n*n + lin*n < NN:
        e = n*n + lin*n
        for k in range(NN-e): a[e+k] = (a[e+k] + P[k]) % 4
        n += 1
        for k in range(n, NN): P[k] = (P[k] - P[k-n]) % 4               # divided by (1 + q^n)
    return a
f0 = f_coeffs(0); f1 = f_coeffs(1)
chk('Lemma 2.4 modulo 4: c(f_0; n) = c(psi_0; n) for odd n, c(f_1; n) = c(psi_1; n) for even n, n < %d' % NN, all(f0[n] == psi0[n] for n in range(1, NN, 2)) and all(f1[n] == psi1[n] for n in range(0, NN, 2)))
print('      psi_0 mod 4:', psi0[:16], ' psi_1 mod 4:', psi1[:16], ' %.0f s' % (time.time()-t0))
def predict(D):
    f = factor(D); odd = [p for p, e in f.items() if e % 2]
    if len(odd) == 1 and f[odd[0]] % 4 == 1: return 'odd'
    if len(odd) == 2 and all(f[p] % 4 == 1 for p in odd):
        p, q = odd
        npair = (p % 60 in NP) and (q % 60 in NP)
        assert npair or (p % 60 not in NP and q % 60 not in NP)
        assert leg(p, q) == leg(q, p)
        if (npair and leg(p, q) == 1) or (not npair and leg(p, q) == -1): return 2
    return 0
ok = True; cnt = {'odd': 0, 2: 0, 0: 0}
for n in range(NN):
    for c, D in ((psi0[n], 60*n-1), (psi1[n], 60*n+11)):
        if D <= 0: continue
        pr = predict(D); cnt[pr] += 1
        ok = ok and ((c % 2 == 1) if pr == 'odd' else c == pr)
chk('Theorem 2.2 directly, n < %d (%d values)' % (NN, sum(cnt.values())), ok, 'odd: %d, 2 mod 4: %d, 0 mod 4: %d' % (cnt['odd'], cnt[2], cnt[0]))
# Corollary 2.3
hits = {'a': 0, 'b': 0, 'c': 0, 'd': 0}; okc = True
for n in range(NN):
    for c, D in ((psi0[n], 60*n-1), (psi1[n], 60*n+11)):
        if D <= 0: continue
        f = factor(D); odd = [p for p, e in f.items() if e % 2]
        fl = set()
        for p, e in f.items():
            if e == 1:
                m = D//p; L = leg(m, p); sq = isqrt(m)**2 == m
                if p % 60 in NP and L == -1: fl.add('a')
                if p % 60 not in NP and p % 60 not in (11, 59) and L == 1: fl.add('b')
                if p % 60 in (11, 59) and not sq and L == 1: fl.add('c')
        if len(odd) >= 3 or any(e % 4 == 3 for e in f.values()): fl.add('d')
        for k in fl:
            hits[k] += 1; okc = okc and c == 0
chk('Corollary 2.3 (a), (b), (c) and the last sentence, n < %d' % NN, okc, 'hits: ' + str(hits))
okp = all(psi0[n] == 0 for n in range(NN) if n % 49 in (2, 30, 44)) and all(psi1[n] == 0 for n in range(NN) if n % 49 in (20, 34, 41))
def classes(p, delta, want):
    out = []
    for r in range(p*p):
        D = 60*r + delta
        if D % p == 0 and (D//p) % p and leg(D//p, p) == want: out.append(r)
    return out
chk('p = 7: c(psi_0; 49n + 2, 30, 44) = 0 and c(psi_1; 49n + 20, 34, 41) = 0 (mod 4); these are the classes of (a)', okp and classes(7, -1, -1) == [2, 30, 44] and classes(7, 11, -1) == [20, 34, 41])
okp = True; info = []
for p, want in ((13, 1), (17, -1), (19, 1), (23, 1), (43, -1), (101, 1)):
    for delta, psi in ((-1, psi0), (11, psi1)):
        cl = classes(p, delta, want); okp = okp and len(cl) == (p-1)//2 and all(psi[n] == 0 for n in range(NN) if n % (p*p) in set(cl))
    info.append('%d: %d' % (p, (p-1)//2))
chk('(a)/(b) on progressions modulo p^2: (p-1)/2 classes for each of psi_0, psi_1, all coefficients 0 mod 4', okp, 'p: number of classes  ' + ', '.join(info))
print('      %.0f s' % (time.time()-t0))
# Section 8: the character
psi5 = {1: 1, 2: 1j, 3: -1j, 4: -1}
def chi0(x, y): return pm(y)*(1 if x % 3 == 1 else -1)*psi5[x % 5]
import random
random.seed(1); okm = True
for _ in range(4000):
    x1, y1, x2, y2 = [random.randint(-60, 60) for _ in range(4)]
    n1, n2 = x1*x1 - 15*y1*y1, x2*x2 - 15*y2*y2
    if gcd(n1, 30) != 1 or gcd(n2, 30) != 1: continue
    okm = okm and chi0(x1*x2 + 15*y1*y2, x1*y2 + x2*y1) == chi0(x1, y1)*chi0(x2, y2) and chi0(x1, -y1) == chi0(x1, y1)
chk('Lemma 8.1 (a): chi_0 is multiplicative and invariant under conjugation; chi_0(-1) = chi_0(4 + sqrt15) = 1', okm and chi0(-1, 0) == 1 and chi0(4, 1) == 1)
chk('Section 8: chi_0(8 + sqrt15) = -i, chi_0(7) = i, N(8 + sqrt15) = 49', chi0(8, 1) == -1j and chi0(7, 0) == 1j and 64 - 15 == 49)
def FD(D):
    out = []; y = 1
    while 6*y*y < D:
        x2 = 15*y*y - D
        if x2 > 0:
            x = isqrt(x2)
            if x*x == x2 and 0 < x < 3*y: out.append((x, y))
        y += 1
    return out
kap = {0: {1: 1, 4: 1, 26: 1, 29: 1, 11: -1, 14: -1, 16: -1, 19: -1}, 1: {2: 1, 7: 1, 23: 1, 28: 1, 8: -1, 13: -1, 17: -1, 22: -1}}
N2 = 8000
okk = ok1 = ok2 = ok3 = okT = okR = True; c1 = c2 = c3 = cT2 = 0
for n in range(N2):
    for i, D in ((0, 60*n-1), (1, 60*n+11)):
        if D <= 0: continue
        F = FD(D); u = 1 if i == 0 else 1j
        okk = okk and all(chi0(x, y) == u*kap[i][x % 30] for x, y in F)
        A = sum(1 for x, y in F if kap[i][x % 30] == 1); B = len(F) - A
        f = factor(D); odd = [p for p, e in f.items() if e % 2]
        nu = 1
        for p, e in f.items(): nu *= (e+1) if chi60(p) == 1 else (1 if e % 2 == 0 else 0)
        okR = okR and 2*len(F) == nu
        if any(chi60(p) == -1 for p in odd):
            c1 += 1; ok1 = ok1 and len(F) == 0
        elif any(p % 60 in NP for p in odd):
            c2 += 1; ok2 = ok2 and A == B
        else:
            c3 += 1; nup = 1
            for p, e in f.items():
                if p % 60 in PS: nup *= e+1
            ok3 = ok3 and 2*abs(A - B) == nup
        T = 2*A if i == 0 else 2*B
        if not (len(odd) == 1 and f[odd[0]] % 4 == 1):
            want = 2 if (len(odd) == 2 and all(p % 60 in NP and f[p] % 4 == 1 for p in odd)) else 0
            okT = okT and T % 4 == want; cT2 += want == 2
chk('Lemma 8.1 (b): kappa(x) = chi_0(x + y sqrt15) for D = 59, and = -i chi_0 for D = 11 (mod 60), n < %d' % N2, okk)
chk('(8.2): the number of ideals of norm D is 2 #F(D) = prod of the local numbers', okR)
chk('Lemma 8.3, case 1 (an inert prime with odd exponent): F(D) is empty', ok1, '%d values' % c1)
chk('Lemma 8.3, case 2 (no such inert prime, a non-principal split prime with odd exponent): A = B', ok2, '%d values' % c2)
chk("Lemma 8.3, case 3 (all primes with odd exponent principal split): 2|A - B| = prod (e+1) over the principal split primes", ok3, '%d values' % c3)
chk('Lemma 8.3 (2A, 2B modulo 4 if D is not of odd type): 2 exactly if D_0 = pq, p, q = +-7, +-17 (60), both exponents = 1 (4)', okT, '%d values with 2 mod 4' % cT2)
print('      %.0f s' % (time.time()-t0))
# class numbers
HM = 240000
H6 = [0]*(HM+1); hprim = [0]*(HM+1)
a = 1
while 3*a*a <= HM:
    for b in range(-a+1, a+1):
        c = a
        while 4*a*c - b*b <= HM:
            if not (a == c and b < 0):
                Nn = 4*a*c - b*b
                H6[Nn] += 3 if (a == c and b == 0) else (2 if (a == b == c) else 6)
                if gcd(gcd(a, abs(b)), c) == 1: hprim[Nn] += 1
            c += 1
    a += 1
okP = okG = True; cP = 0
for p in range(5, 700):
    if spf[p] != p: continue
    for q in range(5, HM//p + 1):
        if spf[q] != q or q == p or p % 4 != 1 or q % 4 != 3 or p*q > HM: continue
        cP += 1; okP = okP and hprim[p*q] % 4 == (0 if leg(p, q) == 1 else 2)
chk('Pizer, Proposition 4: h(-pq) = 0 or 2 (mod 4) as (p/q) = +1 or -1, for primes p = 1, q = 3 (mod 4), p, q >= 5, pq <= %d' % HM, okP, '%d pairs' % cP)
okH = True; cH = 0; okM = True
for D in list(range(11, HM, 60)) + list(range(59, HM, 60)):
    f = factor(D); odd = [p for p, e in f.items() if e % 2]
    assert H6[D] % 6 == 0
    Hd = H6[D]//6
    D0 = 1
    for p in odd: D0 *= p
    okG = okG and hprim[D0] % (2**(len(odd)-1)) == 0
    if len(odd) == 1 and f[odd[0]] % 4 == 1:
        okH = okH and Hd % 2 == 1; continue
    cH += 1
    if len(odd) == 2 and all(f[p] % 4 == 1 for p in odd):
        want = 0 if leg(odd[0], odd[1]) == 1 else 2
    else: want = 0
    okH = okH and Hd % 4 == want
    # the master congruence again on this range
n_max = HM//60 - 1
for n in range(n_max):
    for i, (c, D) in enumerate(((psi0[n], 60*n-1), (psi1[n], 60*n+11))):
        if D <= 0 or n >= N2: continue
        F = FD(D); A = sum(1 for x, y in F if kap[i][x % 30] == 1); B = len(F) - A
        okM = okM and (c - H6[D]//6 - 2*(A if i == 0 else B)) % 4 == 0
chk('Lemma 8.4, D = 11, 59 (60), D < %d: odd in the case of Theorem 2.2 (1); else 2 exactly if D_0 = pq, exponents = 1 (4), (p/q) = -1' % HM, okH, '%d even cases' % cH)
chk('genus theory: 2^(omega(D_0)-1) divides h(-D_0)', okG)
chk('Theorem 2.1 again, n < %d' % min(n_max, N2), okM)
print('\n%d checks, %d passed, %d failed; %.0f s' % (len(results), sum(results), len(results)-sum(results), time.time()-t0))
