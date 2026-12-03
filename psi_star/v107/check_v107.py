"""Independent spot check of addendum v107 (Claude Opus, 3 Dec 2026). Own code from the text; nothing from the scripts of v107.
Exact integer polynomials and power series throughout.
A. Lemma P87 (a) for N = 0..80; (R00), (R01), (R10), (R11) for j = 0..40.
B. Theorem 118: (Q)_inf z_ab = T_a for the four series, exactly to Q^4000 (z summed as q-series, (Q)_inf as a product).
C. Lemma P88: D_k, e_k from the recurrence against the two Gaussian-binomial sums, k = 1..60.
D. (v105, revised) Lemma 3.1 of the paper for k = 2 (the Bailey sums of its alpha_n against the multisum H_n), and Theorem 113 (i), (ii)
   for k = 2, l = 1, 2, alpha = 1, 3, 5, with phi_alpha, psi_m as printed in v105 (also re-derived symbolically), to q^150.
Not checked: the step-by-step derivation by Pascal's rules (read), Cauchy's summation (classical)."""
import time
t0 = time.time()
def padd(a, b, s=1):
    n = max(len(a), len(b)); r = [0]*n
    for i, v in enumerate(a): r[i] += v
    for i, v in enumerate(b): r[i] += s*v
    while len(r) > 1 and r[-1] == 0: r.pop()
    return r
def pmul(a, b):
    r = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] += x*y
    return r
def mono(e, c=1): return [0]*e + [c]
from functools import lru_cache
@lru_cache(maxsize=None)
def gb(L, m):                                  # Gaussian binomial [L; m] in Q
    if m < 0 or m > L or L < 0: return (0,)
    if m == 0 or m == L: return (1,)
    a = gb(L - 1, m - 1); b = gb(L - 1, m)     # [L; m] = [L-1; m-1] + Q^m [L-1; m]
    return tuple(padd(list(a), mono(m) and pmul(mono(m), list(b))))
def G(L, m): return list(gb(L, m))
def shift(p, e): return [0]*e + p if e >= 0 else None
one = [1]
okA = True
for N in range(0, 81):
    s = [0]
    for lam in range(-N - 2, N + 3):
        m = (N - 3*lam)//2
        e = lam*(3*lam + 1)//2
        if e < 0: raise ValueError
        s = padd(s, shift(G(N, m), e), (-1)**(lam % 2))
    okA &= (s == one)
print('A. Lemma P87 (a), N = 0..80:', okA, flush=True)
def sumterms(terms):
    s = [0]
    for sg, e, L, m in terms:
        if e < 0: raise ValueError((e, L, m))
        s = padd(s, shift(G(L, m), e), sg)
    return s
res = {}
for name in ('R00', 'R01', 'R10', 'R11'):
    ok = True
    for j in range(0, 41):
        R = range(-j - 3, j + 4)
        if name == 'R00': t = [(1, 6*n*n - n, 2*j, j - 3*n) for n in R] + [(-1, 6*n*n + 5*n + 1, 2*j, j - 3*n - 1) for n in R]; lhs = one
        if name == 'R01': t = [(1, 6*n*n - n, 2*j + 1, j - 3*n + 1) for n in R] + [(-1, 6*n*n + 5*n + 1, 2*j + 1, j - 3*n - 1) for n in R]; lhs = one
        if name == 'R10': t = [(1, 6*n*n + 2*n, 2*j, j - 3*n) for n in R] + [(-1, 6*n*n + 2*n, 2*j, j - 3*n - 1) for n in R]; lhs = mono(j)
        if name == 'R11': t = [(1, 6*n*n - 4*n, 2*j + 1, j - 3*n + 1) for n in R] + [(-1, 6*n*n + 8*n + 2, 2*j + 1, j - 3*n - 1) for n in R]; lhs = mono(j)
        t = [x for x in t if not (x[3] < 0 or x[3] > x[2])]
        ok &= (sumterms(t) == lhs)
    res[name] = ok
print('   (R00), (R01), (R10), (R11), j = 0..40:', res, f'({time.time() - t0:.0f} s)', flush=True)
# B
E = 4000
def series_z(e_of_j, n_of_j):
    S = [0]*(E + 1); cur = [1] + [0]*E; n = 0; j = 0
    targets = {}
    jj = 0
    while e_of_j(jj) <= E: targets[n_of_j(jj)] = targets.get(n_of_j(jj), []) + [e_of_j(jj)]; jj += 1
    top = max(targets)
    for n in range(0, top + 1):
        if n > 0:
            for k in range(n, E + 1): cur[k] += cur[k - n]
        for e in targets.get(n, []):
            for t in range(E + 1 - e):
                if cur[t]: S[t + e] += cur[t]
    return S
qinf = [1] + [0]*E
for i in range(1, E + 1):
    for k in range(E, i - 1, -1): qinf[k] -= qinf[k - i]
def mulE(a, b):
    r = [0]*(E + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(E + 1 - i):
                if b[j]: r[i + j] += x*b[j]
    return r
def T(a):
    r = [0]*(E + 1)
    for n in range(-30, 31):
        for e, sg in ((15*n*n + (5 - 3*a)*n, 1), (15*n*n + (5 + 3*a)*n + a, -1)):
            if 0 <= e <= E: r[e] += sg
    return r
zs = {'00': (lambda j: j*j, lambda j: 2*j, 2), '01': (lambda j: j*j + j, lambda j: 2*j + 1, 3),
      '10': (lambda j: j*j + j, lambda j: 2*j, 1), '11': (lambda j: j*j + 2*j, lambda j: 2*j + 1, 4)}
for k, (e, n, a) in zs.items():
    print(f'B. Theorem 118: (Q)inf z{k} = T_{a} exactly to Q^{E}:', mulE(qinf, series_z(e, n)) == T(a), f'({time.time() - t0:.0f} s)', flush=True)
# C
K = 60
y = {}
for name, y0, y1 in (('e', [1], [0]), ('D', [0], [1])):
    ys = [y0, y1]
    for kk in range(0, K):
        ys.append(padd(ys[kk + 1], shift(ys[kk], kk)))
    y[name] = ys
ok = True
for kk in range(1, K + 1):
    D = sumterms([((-1)**(n % 2), n*(5*n + 1)//2, kk - 1, (kk - 1 - 5*n)//2) for n in range(-kk - 2, kk + 3) if 0 <= (kk - 1 - 5*n)//2 <= kk - 1])
    e = sumterms([((-1)**(n % 2), n*(5*n - 3)//2, kk - 1, (kk - 1 - 5*n)//2 + 1) for n in range(-kk - 2, kk + 3) if 0 <= (kk - 1 - 5*n)//2 + 1 <= kk - 1])
    ok &= (D == y['D'][kk]) and (e == y['e'][kk])
print(f'C. Lemma P88: D_k and e_k from the recurrence equal the two sums, k = 1..{K}:', ok, f'({time.time() - t0:.0f} s)', flush=True)
# controls: perturbed statements must fail
s = [0]
for lam in range(-12, 13):
    s = padd(s, shift(G(10, (10 - 3*lam)//2), lam*(3*lam - 1)//2 if lam*(3*lam - 1) >= 0 else 0), (-1)**(lam % 2))
print('   controls: P87 (a) with lam(3 lam - 1)/2 at N = 10 gives 1:', s == one, '; (Q)inf z00 = T_1:', mulE(qinf, series_z(*zs['00'][:2])) == T(1),
      '; D_k with 5n - 1 in place of 5n + 1:', sumterms([((-1)**(n % 2), n*(5*n - 1)//2 if n*(5*n - 1) >= 0 else 0, 9, (9 - 5*n)//2) for n in range(-12, 13) if 0 <= (9 - 5*n)//2 <= 9]) == y['D'][10])
# ---------- D: v105 Theorem 113 for k = 2 (and the Bailey pairs of Lemma 3.1 of the paper against the multisum H_n), to q^NQ
NQ = 160
def L_add(a, b, s=1):
    r = dict(a)
    for e, v in b.items():
        r[e] = r.get(e, 0) + s*v
        if r[e] == 0: del r[e]
    return r
def L_mul(a, b, lim=NQ):
    r = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            if e1 + e2 <= lim: r[e1 + e2] = r.get(e1 + e2, 0) + v1*v2
    return {e: v for e, v in r.items() if v}
def L_inv_poch(n, lim=NQ + 60):                # 1/(q)_n as a power series
    c = [1] + [0]*lim
    for i in range(1, n + 1):
        for kk in range(i, lim + 1): c[kk] += c[kk - i]
    return {e: v for e, v in enumerate(c) if v}
def L_poch(n):
    c = {0: 1}
    for i in range(1, n + 1): c = L_add(c, {e + i: -v for e, v in c.items()})
    return c
def L_gb(A, B): return {e: v for e, v in enumerate(G(A, B)) if v} if 0 <= B <= A else {}
k = 2; p, pp = 7, 5
def H(n, l, b):                                # (1.1) of the paper for k = 2: sum over n >= n1 >= 0
    chi1 = 1 if l > 1 else 0; s = {}
    for n1 in range(0, n + 1):
        c1 = 2*n1 + chi1 - b
        s = L_add(s, L_mul({n1*n1 + (1 - b)*n1: 1}, L_gb(n - n1 + c1, n - n1), 10**6))
    return s
def alpha_a1(n, beta):                         # Lemma 3.1, relative to a = 1
    if n == 0: return {}
    inner = {}
    for nu in range(-n, n):
        e2 = -(pp*nu*nu + beta*nu)
        inner = L_add(inner, {e2//2: (-1)**(nu % 2)})
    return L_mul(L_mul({(k + 1)*n*n - n: -1}, {0: 1, 2*n: -1}, 10**6), inner, 10**6)
def alpha_aq(n, beta):
    inner = {}
    for nu in range(-n, n + 1):
        inner = L_add(inner, {-(pp*nu*nu + beta*nu)//2: (-1)**(nu % 2)})
    geo = {i: 1 for i in range(0, 2*n + 1)}    # (1 - q^{2n+1})/(1 - q)
    return L_mul(L_mul({(k + 1)*n*n + k*n: 1}, geo, 10**6), inner, 10**6)
okpair = True
for l in (1, 2):
    beta = 2*k - 2*l + 1
    for n in range(0, 7):                      # beta_n = sum_r alpha_r/((q)_{n-r}(aq)_{n+r}), as power series to q^NQ
        b1 = {}; b0 = {}
        for r in range(0, n + 1):
            b1 = L_add(b1, L_mul(alpha_a1(r, beta), L_mul(L_inv_poch(n - r), L_inv_poch(n + r))))
            b0 = L_add(b0, L_mul(alpha_aq(r, beta), L_mul(L_inv_poch(n - r), {e - 0: v for e, v in L_mul(L_inv_poch(n + r + 1), {0: 1, 1: -1}).items()})))
        h1 = {e: v for e, v in H(n, l, 1).items() if e <= NQ}; h0 = {e: v for e, v in H(n, l, 0).items() if e <= NQ}
        if n == 0: h1 = {}                     # beta_0 = 0 for the pair relative to 1
        okpair &= ({e: v for e, v in b1.items() if e <= NQ} == h1) and ({e: v for e, v in b0.items() if e <= NQ} == h0)
print(f'D. Lemma 3.1 of the paper for k = 2, l = 1, 2, n <= 6: the Bailey sums of alpha_n equal the multisum H_n(2, l; 1 resp. 0), to q^{NQ}:', okpair, flush=True)
def lp(*terms):                                # Laurent polynomial from (exponent, coefficient) pairs; equal exponents add up
    r = {}
    for e, c in terms: r[e] = r.get(e, 0) + c
    return {e: c for e, c in r.items() if c}
phi = {1: lambda n: lp((n, 1)), 3: lambda n: lp((0, 1)), 5: lambda n: lp((-n, 1), (-1, 1), (n - 1, -1))}      # at x = q^n
psi = {1: lambda n: lp((0, 1)), 2: lambda n: lp((0, 1), (-n, 1)), 3: lambda n: lp((-2*n, 1), (-n, 1), (-n - 1, 1))}
for l in (1, 2):
    beta = 2*k - 2*l + 1
    for al in (1, 3, 5):                       # (i)
        lhs = {}
        for n in range(1, 25):
            term = L_mul(L_mul({n*(n - 1)//2: (-1)**(n % 2)}, L_poch(n - 1), 10**6), L_mul(phi[al](n), H(n, l, 1), 10**6), NQ)
            lhs = L_add(lhs, term)
        rhs = {}
        for n in range(1, 40):
            for nu in range(-n, n):
                e2 = p*n*n - al*n - (pp*nu*nu + beta*nu)
                for ee in (e2, e2 + 2*al*n):
                    if ee % 2 == 0 and ee//2 <= NQ: rhs = L_add(rhs, {ee//2: -(-1)**((n + nu) % 2)})
                    elif ee % 2: raise ValueError
        okA_ = {e: v for e, v in lhs.items() if e <= NQ - 10} == {e: v for e, v in rhs.items() if e <= NQ - 10}
        m = (p - al)//2
        lhs2 = {}
        for n in range(0, 25):
            term = L_mul(L_mul({n*(n + 1)//2: (-1)**(n % 2)}, L_poch(n), 10**6), L_mul(psi[m](n), H(n, l, 0), 10**6), NQ)
            lhs2 = L_add(lhs2, term)
        rhs2 = {}
        for n in range(0, 40):
            for nu in range(-n, n + 1):
                e2 = p*n*n + al*n - (pp*nu*nu + beta*nu)
                for ee, sg in ((e2, 1), (e2 + 2*m*(2*n + 1), -1)):
                    if ee//2 <= NQ: rhs2 = L_add(rhs2, {ee//2: sg*(-1)**((n + nu) % 2)})
        okB_ = {e: v for e, v in lhs2.items() if e <= NQ - 10} == {e: v for e, v in rhs2.items() if e <= NQ - 10}
        print(f'   Theorem 113 (v105), k = 2, l = {l}, alpha = {al}: (i) A_alpha = Hecke sum: {okA_};  (ii) B_alpha (m = {m}) = Hecke sum: {okB_}  (to q^{NQ - 10})', flush=True)
