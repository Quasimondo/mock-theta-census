"""Independent spot check of v60 (Claude Opus, 30 Nov 2026): the exact, finite and series parts of Lemma P14, (P), Theorem 42,
the remark after it, and (I2-), with own code (nothing from psi_star/v57-v60). Variable p = -t throughout."""
import sys, random
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
K = 30                                                                   # size of the finite checks
def one(): return [1] + [0]*N
def add(a, b): return [x + y for x, y in zip(a, b)]
def scal(c, a): return [c*x for x in a]
def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                if b[j]: c[i + j] += x*b[j]
    return c
def times1(a, e, s):
    b = a[:]
    for k in range(N, e - 1, -1): b[k] += s*a[k - e]
    return b
def div1(a, e, s):
    b = a[:]
    for k in range(e, N + 1): b[k] -= s*b[k - e]
    return b
def mono(e, c=1):
    a = [0]*(N + 1)
    if 0 <= e <= N: a[e] = c
    return a
def over_pp(a, m):                                                       # a/(p^2;p^2)_m
    for j in range(1, m + 1): a = div1(a, 2*j, -1)
    return a
def inv(a):
    b = [0]*(N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
# --- finite polynomial arithmetic in p (dicts exponent -> coeff, exponents may be negative)
def pm(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items(): c[i + j] = c.get(i + j, 0) + x*y
    return {k: v for k, v in c.items() if v}
def pa(*xs):
    c = {}
    for a in xs:
        for i, x in a.items(): c[i] = c.get(i, 0) + x
    return {k: v for k, v in c.items() if v}
def ps(c, a): return {k: c*v for k, v in a.items() if c*v}
from functools import lru_cache
@lru_cache(None)
def gb(n, m):                                                            # Gaussian binomial [n; m]_p via Pascal
    if m < 0 or m > n: return ()
    if m == 0 or m == n: return ((0, 1),)
    return tuple(sorted(pa(dict(gb(n - 1, m - 1)), pm({m: 1}, dict(gb(n - 1, m)))).items()))
G = lambda n, m: dict(gb(n, m))
def poch(start, step, n, sgn=-1):                                       # prod_{j<n} (1 + sgn p^{start+step j})
    a = {0: 1}
    for j in range(n): a = pm(a, {0: 1, start + step*j: sgn})
    return a
# sign rules
eps = lambda m: (1, 1, -1, -1)[m % 4]; epsp = lambda m: (1, -1, -1, 1)[m % 4]
ok = all(eps(m)*(-1)**(m*(m+1)//2) == (-1)**m and epsp(m)*(-1)**(m*(m+1)//2) == 1 and
         epsp(m)*(-1)**(m*(m-1)//2) == (-1)**m and eps(m)*(-1)**(m*(m-1)//2) == 1 for m in range(100))
print(f'sign rules (m < 100): {ok}')
# Gauss's identity and companion
g1 = all(pa(*[ps((-1)**m, G(n, m)) for m in range(n + 1)]) == (poch(1, 2, n//2) if n % 2 == 0 else {}) for n in range(K))
def pp(n): return poch(1, 1, n)                                          # (p;p)_n
def p2(n): return poch(2, 2, n)                                          # (p^2;p^2)_n
g2 = all(pm(pa(*[pm(G(n, m), {m: (-1)**m}) for m in range(n + 1)]), p2(n//2)) == pp(n) for n in range(K))
print(f'Gauss: sum [N;m](-1)^m = (p;p^2)_(N/2) or 0: {g1};  sum [N;m](-p)^m (p^2;p^2)_j = (p;p)_N: {g2}  (N < {K})')
# w_m and the finite identity of Theorem 42
def w(m):
    a = {}
    for n in range(m): a = pa(a, {m*(m - 1)//2 - n*(n + 1)//2: 1})
    return a
rec = all(w(m + 1) == pa({0: 1}, pm({m: 1}, w(m))) for m in range(K))
fin = all(pa(*[pm(G(n, m), ps((-1)**(m - 1), w(m))) for m in range(n + 1)]) == (poch(1, 2, (n - 1)//2) if n % 2 else {}) for n in range(K))
print(f'w_(m+1) = 1 + p^m w_m: {rec};  sum [N;m](-1)^(m-1) w_m = (p;p^2)_j (N = 2j+1), 0 (N even): {fin}  (N < {K})')
# Lemma P14 with random integer c_m (series to p^N)
random.seed(1); cm = [random.randint(-5, 5) for _ in range(N + 2)]
mpp = one()                                                              # (-p;p)_inf
for j in range(1, N + 1): mpp = times1(mpp, j, 1)
lhs = [0]*(N + 1); m = 0
while m*(m + 1)//2 <= N:
    lhs = add(lhs, over_pp(mono(m*(m + 1)//2, cm[m]), m)); m += 1
lhs = mul(mpp, lhs)
rhs = [0]*(N + 1); n = 0
while n*(n + 1)//2 <= N:
    Gn = pa(*[ps(cm[m], G(n, m)) for m in range(n + 1)]) if n < 60 else None
    if Gn is None: break
    t = [0]*(N + 1)
    for e, c in Gn.items():
        if n*(n + 1)//2 + e <= N: t[n*(n + 1)//2 + e] += c
    for j in range(1, n + 1): t = div1(t, j, -1)                        # /(p;p)_n
    rhs = add(rhs, t); n += 1
print(f'Lemma P14 with random c_m in [-5,5]: {lhs == rhs}  (to p^{N})')
# series: (P), Theorem 42, the remark, (I2-)
oddp = one()                                                             # (p;p^2)_inf
for j in range(N):
    if 2*j + 1 <= N: oddp = times1(oddp, 2*j + 1, -1)
def nn(i):                                                               # n_i = sum p^{2j^2+(2i+1)j}/(p^2;p^2)_j
    s = [0]*(N + 1); j = 0
    while 2*j*j + (2*i + 1)*j <= N: s = add(s, over_pp(mono(2*j*j + (2*i + 1)*j), j)); j += 1
    return s
def h(sgn, shiftm):                                                      # sum z^m p^{m(m+1)/2}/(p^2;p^2)_m, z = sgn p^{-shiftm}
    s = [0]*(N + 1); m = 0
    while m*(m + 1)//2 - shiftm*m <= N:
        s = add(s, over_pp(mono(m*(m + 1)//2 - shiftm*m, sgn**m), m)); m += 1
    return s
n0, n1 = nn(0), nn(1)
print(f'(P) h(-1) = (p;p^2) n0: {h(-1, 0) == mul(oddp, n0)};  h(-1/p) = p (p;p^2) n1: {h(-1, 1) == mul(oddp, mono(1) and [0] + n1[:N])}')
tail = [0]*(N + 1); n = 0                                                # -sum_n p^{-n(n+1)/2} sum_{m>n} (-1)^m p^{m^2}/(p^2;p^2)_m
while (n + 1)**2 - n*(n + 1)//2 <= N:
    m = n + 1
    while m*m - n*(n + 1)//2 <= N:
        tail = add(tail, over_pp(mono(m*m - n*(n + 1)//2, -(-1)**m), m)); m += 1
    n += 1
r42 = [0]*(N + 1); k = 0
while 2*k*k + 3*k + 1 <= N:
    r42 = add(r42, div1(over_pp(mono(2*k*k + 3*k + 1), k), 2*k + 1, -1)); k += 1
print(f'Theorem 42: tail = (p;p^2) sum p^(2k^2+3k+1)/((p^2;p^2)_k (1 - p^(2k+1))): {tail == mul(oddp, r42)}')
rem = [0]*(N + 1); i = 1
while i <= N: rem = add(rem, [0]*i + nn(i)[:N + 1 - i]); i += 1
print(f'remark: tail/(p;p^2) = sum_(i>=1) p^i n_i: {mul(tail, inv(oddp)) == rem};  n_i = n_(i+1) + p^(2i+3) n_(i+2) (i < 5): '
      f'{all(nn(i) == add(nn(i + 1), [0]*(2*i + 3) + nn(i + 2)[:N - 2*i - 2]) for i in range(5))}')
def psisum(base, off):                                                   # sum_j p^{base(j)} psi_{j+off}/(p^2;p^2)_j, psi_j = sum_{n<=j} (-1)^n p^{-n(n+1)}
    s = [0]*(N + 1); j = 0
    while base(j) - (j + off)*(j + off + 1) <= N or j < 3:
        t = [0]*(N + 1)
        for n in range(0, j + off + 1):
            e = base(j) - n*(n + 1)
            if 0 <= e <= N: t[e] += (-1)**n
        if not any(t) and base(j) - (j + off)*(j + off + 1) > N: break
        s = add(s, over_pp(t, j)); j += 1
        if j > N: break
    return s
L = add(mul(n0, psisum(lambda j: 2*j*j + 3*j, 0)), scal(-1, mul(n1, psisum(lambda j: 2*j*j + j, -1))))
print(f'(I2-): n0 sum p^(2j^2+3j) psi_j/(p^2;p^2)_j - n1 sum p^(2j^2+j) psi_(j-1)/(p^2;p^2)_j = tail/p: {L[:N] == tail[1:N + 1] and tail[0] == 0}  (to p^{N - 1})')
print(f'(series to p^{N})')
# Step C (numerically): c phi(P) = i phi(R), c(tau) c(-1/tau) = -1, f(u) = f(-1/u), with R^a = e^{-pi i a tau}, P^a = e^{pi i a/tau}
from mpmath import mp, mpc, exp, pi, sqrt, nprod, nsum, inf
mp.dps = 30
cc = lambda tau: exp(pi*1j/4)/sqrt(tau)
for tau in (mpc(0.3, -0.6), mpc(-0.2, -0.5), mpc(-1.3, -0.4), mpc(2.1, -0.7)):
    R, P = exp(-pi*1j*tau), exp(pi*1j/tau)
    phi = lambda x: nsum(lambda n: x**(n*n), [-inf, inf])
    fR = exp(pi*1j*tau/24)*nprod(lambda j: 1 + R**(2*j + 1), [0, inf])
    fP = exp(-pi*1j/(24*tau))*nprod(lambda j: 1 + P**(2*j + 1), [0, inf])
    print(f'Step C at tau={complex(tau)}: |c phi(P) - i phi(R)| = {float(abs(cc(tau)*phi(P) - 1j*phi(R))):.1e}, '
          f'|c c\' + 1| = {float(abs(cc(tau)*cc(-1/tau) + 1)):.1e}, |f(u) - f(-1/u)| = {float(abs(fR - fP)):.1e}')
