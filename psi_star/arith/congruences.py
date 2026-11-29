"""Congruence scan: a(M n + r) = 0 mod l^k for all n with M n + r <= N, for the family's q-series.
Exact integer series to q^N. Minimal hits only (not implied by a smaller modulus M' | M, or by a higher power).
Control: p(n) must give Ramanujan's 5n+4, 7n+5, 11n+6 (and 25n+24, 49n+47 mod 25, 49)."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 60
PR = [int(p) for p in sys.argv[3].split(",")] if len(sys.argv) > 3 else [2, 3, 5, 7, 11, 13]
MINTERMS = 40                                  # an AP must have at least this many terms in range

def mul1(a, k, s):                             # a * (1 + s q^k)
    b = a[:]
    for n in range(N, k - 1, -1): b[n] += s*a[n - k]
    return b
def div1(a, k, s):                             # a / (1 + s q^k)
    b = a[:]
    for n in range(k, N + 1): b[n] -= s*b[n - k]
    return b
def shift_add(tot, a, e, c=1):
    for n in range(N + 1 - e): tot[n + e] += c*a[n]

def series_num(exp, poch_k, step, sign):       # sum_n sign^n q^{exp(n)} prod_{j<n} (1 + q^{poch_k(j)})
    tot = [0]*(N + 1); P = [1] + [0]*N; n = 0
    while exp(n) <= N:
        shift_add(tot, P, exp(n), sign**n)
        P = mul1(P, poch_k(n), 1); n += 1
    return tot
def series_den(exp, den_k, s, sign):           # sum_n sign^n q^{exp(n)} / prod_{j<n} (1 + s q^{den_k(j)})
    tot = [0]*(N + 1); P = [1] + [0]*N; n = 0
    while exp(n) <= N:
        shift_add(tot, P, exp(n), sign**n)
        P = div1(P, den_k(n), s); n += 1
    return tot

S = {}
part = [1] + [0]*N
for k in range(1, N + 1): part = div1(part, k, -1)
S['p(n) [control]'] = part
S['OE(n) = coeff of G(1;q)'] = series_den(lambda m: m*(m+1)//2, lambda j: 2*(j+1), -1, 1)
S['psi0'] = series_num(lambda n: (n+1)*(n+2)//2, lambda j: j+1, 1, 1)
S['psi1'] = series_num(lambda n: n*(n+1)//2, lambda j: j+1, 1, 1)
S['psi0* (z = -1)'] = series_num(lambda n: (n+1)*(n+2)//2, lambda j: j+1, 1, -1)
S['psi1* (z = -1)'] = series_num(lambda n: n*(n+1)//2, lambda j: j+1, 1, -1)
S['phi0'] = series_num(lambda n: n*n, lambda j: 2*j+1, 1, 1)
S['phi1'] = series_num(lambda n: (n+1)**2, lambda j: 2*j+1, 1, 1)
S['f0 [known 5th order]'] = series_den(lambda n: n*n, lambda j: j+1, 1, 1)
S['f1 [known 5th order]'] = series_den(lambda n: n*n + n, lambda j: j+1, 1, 1)
S['f1* (z = -1)'] = series_den(lambda n: n*n + n, lambda j: j+1, 1, -1)

def scan(a):
    hits = []
    for l in PR:
        for M in range(1, MMAX + 1):
            for r in range(M):
                idx = range(r, N + 1, M)
                if len(idx) < MINTERMS: continue
                vals = [a[i] for i in idx]
                if all(v == 0 for v in vals):
                    if l == PR[0] and not any(M % M2 == 0 and h[1] == M2 and h[2] == r % M2 and h[0] == 'zero' for h in hits for M2 in [h[1]]):
                        hits.append(('zero', M, r, 0))
                    continue
                k = 0
                while all(v % l**(k+1) == 0 for v in vals): k += 1
                if k == 0: continue
                implied = any(h[0] == l and M % h[1] == 0 and r % h[1] == h[2] and h[3] >= k for h in hits)
                if not implied: hits.append((l, M, r, k))
    return hits

print(f'N = {N}, moduli M <= {MMAX}, primes {PR}, at least {MINTERMS} terms per progression')
for name, a in S.items():
    hits = scan(a)
    zero = [f'{M}n+{r}' for (t, M, r, k) in hits if t == 'zero']
    cong = [f'{M}n+{r} = 0 mod {l}^{k}' if k > 1 else f'{M}n+{r} = 0 mod {l}' for (l, M, r, k) in hits if l != 'zero']
    print(f'\n{name}: a(0..12) = {a[:13]}')
    if zero: print('   vanishing progressions:', ', '.join(zero[:12]))
    print('   congruences:', ', '.join(cong) if cong else 'none')
