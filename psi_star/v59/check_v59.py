"""Independent spot check of v59 §0 item 2 (Claude Opus, 30 Nov 2026): the identities (P), (I3), (I4) as exact integer
power series, own code (nothing from psi_star/v57-v59). Definitions typed in from v59's notation."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 250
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
def shift(a, e, c=1):
    b = [0]*(N + 1)
    for k in range(max(0, -e), N + 1):
        if 0 <= k + e <= N: b[k + e] = c*a[k]
    return b
def qsub(a, s): return [x*(s**k) for k, x in enumerate(a)]               # t -> s t (s = +-1)
def sq(a):                                                               # f(t) -> f(t^2)
    b = [0]*(N + 1)
    for k, x in enumerate(a):
        if 2*k <= N: b[2*k] = x
    return b
def inv(a):
    b = [0]*(N + 1); b[0] = 1                                            # a[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a[k]*b[n - k] for k in range(1, n + 1))
    return b
eps = lambda m: (1, 1, -1, -1)[m % 4]; epsp = lambda m: (1, -1, -1, 1)[m % 4]
odd = one()                                                              # (-t;t^2)_inf
for j in range(N):
    if 2*j + 1 <= N: odd = times1(odd, 2*j + 1, 1)
t2 = one()                                                               # (t^2;t^2)_inf
for j in range(1, N):
    if 2*j <= N: t2 = times1(t2, 2*j, -1)
def nahm(sig, expo):
    s = [0]*(N + 1); m = 0
    while expo(m) <= N:
        t = shift(one(), expo(m), sig(m))
        for j in range(1, m + 1): t = div1(t, 2*j, -1)
        s = add(s, t); m += 1
    return s
A1 = nahm(eps, lambda m: m*(m + 1)//2); A0 = nahm(epsp, lambda m: m*(m - 1)//2)
def frakN(vexp):                                                         # sum (-1)^j t^{2j^2} t^{vexp j}/(t^2;t^2)_j
    s = [0]*(N + 1); j = 0
    while 2*j*j + vexp*j <= N:
        t = shift(one(), 2*j*j + vexp*j, (-1)**j)
        for k in range(1, j + 1): t = div1(t, 2*k, -1)
        s = add(s, t); j += 1
    return s
print(f'(P) A1 = (-t;t^2) N(t): {A1 == mul(odd, frakN(1))};  A0 = -t (-t;t^2) N(t^3): {A0 == shift(mul(odd, frakN(3)), 1, -1)}')
def tail(sig):                                                           # -sum_n sig_n t^{-n(n+1)/2} sum_{m>n} t^{m^2}/(t^2;t^2)_m
    s = [0]*(N + 1); n = 0
    while (n + 1)**2 - n*(n + 1)//2 <= N:
        m = n + 1
        while m*m - n*(n + 1)//2 <= N:
            t = shift(one(), m*m - n*(n + 1)//2, -sig(n))
            for j in range(1, m + 1): t = div1(t, 2*j, -1)
            s = add(s, t); m += 1
        n += 1
    return s
frakt = tail(epsp); s0 = tail(eps)
def S(g):                                                                # sum (-1)^k t^{2k^2+3k+1} g_k/((t^2;t^2)_k (1 + t^{2k+1}))
    s = [0]*(N + 1); k = 0
    while 2*k*k + 3*k + 1 - k*k <= N:
        t = shift(g(k), 2*k*k + 3*k + 1, (-1)**k)
        for j in range(1, k + 1): t = div1(t, 2*j, -1)
        t = div1(t, 2*k + 1, 1)
        s = add(s, t); k += 1
    return s
def S_theta():
    s = [0]*(N + 1); k = 0
    while 2*k*k + 3*k + 1 - k*k <= N:
        g = [0]*(N + 1)
        base = 2*k*k + 3*k + 1
        for n in range(-k, k + 1):
            e = base - n*n
            if e <= N: g[e] += 1
        t = scal((-1)**k, g)
        for j in range(1, k + 1): t = div1(t, 2*j, -1)
        t = div1(t, 2*k + 1, 1)
        s = add(s, t); k += 1
    return s
S1 = S(lambda k: one())
print(f'(I3) S[1] = -frakt/(-t;t^2): {mul(S1, odd) == scal(-1, frakt)}')
# second-order functions
def poch_ser(sgn, start, step, n):                                       # prod_{j<n} (1 + sgn t^{start + step j})
    a = one()
    for j in range(n):
        e = start + step*j
        if e <= N: a = times1(a, e, sgn)
    return a
def mu2():
    s = [0]*(N + 1); n = 0
    while n*n <= N:
        t = mul(shift(one(), n*n, (-1)**n), poch_ser(-1, 1, 2, n))
        for j in range(1, n + 1): t = div1(div1(t, 2*j, 1), 2*j, 1)
        s = add(s, t); n += 1
    return s
def A2():
    s = [0]*(N + 1); n = 0
    while (n + 1)**2 <= N:
        t = mul(shift(one(), (n + 1)**2), poch_ser(1, 1, 2, n))
        for j in range(n + 1): t = div1(div1(t, 2*j + 1, -1), 2*j + 1, -1)
        s = add(s, t); n += 1
    return s
def B2():
    s = [0]*(N + 1); n = 0
    while n <= N:
        t = mul(shift(one(), n), poch_ser(1, 1, 2, n))
        for j in range(n + 1): t = div1(t, 2*j + 1, -1)
        s = add(s, t); n += 1
    return s
MU, A = mu2(), A2()
N0 = N; N = 2*N0 + 1; B = B2(); N = N0                                  # B_o(t) to t^N needs B to x^(2N+1)
Bo = [B[2*k + 1] for k in range(N + 1)]                                 # B(x) = B_e(x^2) + x B_o(x^2)
from fractions import Fraction as Fr
y = add(scal(Fr(1, 4), qsub(MU, -1)), scal(-1, A))
W = add(s0, mul(odd, y))
Omega = add(W, scal(-1, mul(S_theta(), inv(mul(odd, t2)))))
lhs = scal(4, mul(mul(odd, odd), Omega))
rhs = add(add(sq(MU), scal(-4, sq(qsub(A, -1)))), scal(-4, shift(Bo, 1)))
print(f'(I4) 4 (-t;t^2)^2 Omega = mu(t^2) - 4A(-t^2) - 4t B_o(t): {lhs == rhs}')
# (I1), (I2)
B1 = nahm(epsp, lambda m: m*(m + 1)//2); B0 = nahm(eps, lambda m: m*(m - 1)//2)
phi = [0]*(N + 1)
n = 0
while n*n <= N:
    phi[n*n] += 1 if n == 0 else 2; n += 1
def wsum(base, wt):                                                      # sum_j (-1)^j t^{base(j)} wt_j/(t^2;t^2)_j, wt_j = list of (exponent, coeff)
    s = [0]*(N + 1); j = 0
    while base(j) + min(e for e, c in wt(j)) <= N and j < N:
        g = [0]*(N + 1)
        for e, c in wt(j):
            if 0 <= base(j) + e <= N: g[base(j) + e] += c*(-1)**j
        for k in range(1, j + 1): g = div1(g, 2*k, -1)
        s = add(s, g); j += 1
    return s
theta = lambda j: [(-n*n, 1) for n in range(-j, j + 1)]
psi = lambda j: [(-n*(n + 1), (-1)**n) for n in range(0, j + 1)] or [(0, 0)]
iodd = inv(odd)
I1a = wsum(lambda j: 2*j*j + j, theta) == mul(mul(phi, B1), iodd)
I1b = wsum(lambda j: 2*j*j + 3*j + 1, lambda j: theta(j + 1)) == mul(mul(phi, B0), iodd)
print(f'(I1) first: {I1a};  second: {I1b}')
q0a = scal(-2, wsum(lambda j: 2*j*j + j, lambda j: psi(j - 1)))
q0b = scal(2, shift(wsum(lambda j: 2*j*j + 3*j, psi), 2))
St = mul(S_theta(), inv(t2)); ft = mul(frakt, odd)
r_a = add(mul(St, A1), mul(ft, B1)); r_b = add(mul(St, shift(A0, 1)), mul(ft, shift(B0, 1, -1)))
print(f'(I2) first component: {q0a == r_a};  second component: {q0b == r_b}')
print(f'(all identities to t^{N})')
print('H0 bracket mu(R^2) - 4A(-R^2) - 4R B_o(R), first terms:', rhs[:8])
# Lemma P12 numerically: mu((j+1/2) tau) = 1/2 R^{(j+1/2)^2} [(i tau)^{-1/2} + i theta_j(R)], Im tau < 0
from mpmath import mp, mpf, mpc, quad, exp, pi, inf, linspace
mp.dps = 40                                                              # fractional powers as in v59: R^a = e^{-pi i a tau}
for tau in (mpc(0.3, -0.8), mpc(-1.1, -0.5)):
    R = exp(-pi*1j*tau)
    for j in (0, 1, 2):
        c = (j + mpf(1)/2)*tau
        lhs = quad(lambda s: exp(-pi*1j*tau*s*s + 2*pi*c*s)/(1 + exp(2*pi*s)), [-inf] + list(linspace(-25, 15, 161)) + [inf])
        th = sum(R**(-n*n) for n in range(-j, j + 1))
        rhs = exp(-pi*1j*tau*(j + mpf(1)/2)**2)/2*((1j*tau)**(-mpf(1)/2) + 1j*th)
        print(f'P12 tau={complex(tau)} j={j}: |diff| = {float(abs(lhs - rhs)):.1e}')
