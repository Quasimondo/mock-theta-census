"""Independent spot check of v57 and v58 (Claude Opus, 30 Nov 2026). Own code: integer power series and mpmath;
nothing from psi_star/v57, v58.
 (a) exact to q^N: mu(q) + 4A(-q) = (q;q^2)^5_inf (q^2;q^2)_inf; the expansion of y(q) = mu(-q)/4 - A(q);
     v57's product formulas A1(R) = (-R;R^2)_inf sum (-1)^j R^{2j^2+j}/(R^2;R^2)_j,
     A0(R) = -R (-R;R^2)_inf sum (-1)^j R^{2j^2+3j}/(R^2;R^2)_j, and A1 B0 + A0 B1 = 2; the first terms of t(R).
 (b) Theorem 39 (III) above the axis: Yhat(u) + c(u) Yhat(-1/u) = N2(u), N2 as the period integral of g2 (own quadrature,
     g2 by its series; for small v by g2(iv) = v^{-3/2} g2(i/v), which is checked first by brute force).
 (c) Corollary H below the axis: F(u) = sum_{m odd} (-2/m) e^{-pi i m^2 u/8} satisfies F(u) + c(u) F(-1/u) = N2(u),
     N2 continued below the axis by turning the ray of the integral of Lemma P11 (i) (which is first checked above
     the axis against the period integral)."""
import sys
import mpmath as mp
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
# ---------- (a) integer power series ----------
def mul(a, b):
    c = [0]*(N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(N + 1 - i):
                if b[j]: c[i + j] += x*b[j]
    return c
def one(): return [1] + [0]*N
def times1(a, e, s):          # a * (1 + s q^e)
    b = a[:]
    for k in range(N, e - 1, -1): b[k] += s*a[k - e]
    return b
def div1(a, e, s):            # a / (1 + s q^e)
    b = a[:]
    for k in range(e, N + 1): b[k] -= s*b[k - e]
    return b
def shift(a, e, c=1):
    b = [0]*(N + 1)
    for k in range(N + 1 - e): b[k + e] = c*a[k]
    return b
def add(a, b): return [x + y for x, y in zip(a, b)]
def sub(q_sign, series):      # q -> -q
    return [x*(q_sign**k) for k, x in enumerate(series)]
mu = [0]*(N + 1); n = 0
while n*n <= N:
    t = shift(one(), n*n, (-1)**n)
    for j in range(n): t = times1(t, 2*j + 1, -1)
    for j in range(1, n + 1): t = div1(div1(t, 2*j, 1), 2*j, 1)
    mu = add(mu, t); n += 1
A = [0]*(N + 1); n = 0
while (n + 1)**2 <= N:
    t = shift(one(), (n + 1)**2)
    for j in range(n): t = times1(t, 2*j + 1, 1)
    for j in range(n + 1): t = div1(div1(t, 2*j + 1, -1), 2*j + 1, -1)
    A = add(A, t); n += 1
rhs = one()
for j in range(N):
    if 2*j + 1 <= N:
        for _ in range(5): rhs = times1(rhs, 2*j + 1, -1)
    if 2*(j + 1) <= N: rhs = times1(rhs, 2*(j + 1), -1)
lhs = add(mu, [4*x for x in sub(-1, A)])
print(f'(a) mu(q) + 4A(-q) = (q;q^2)^5 (q^2;q^2): {"exact" if lhs == rhs else "FAILS"} to q^{N}')
y4 = add(sub(-1, mu), [-4*x for x in A])
print('    4 y(q) =', y4[:9])
eps = lambda m: (1, 1, -1, -1)[m % 4]; epsp = lambda m: (1, -1, -1, 1)[m % 4]
def nahm(sig, expo):
    s = [0]*(N + 1); m = 0
    while expo(m) <= N:
        t = shift(one(), expo(m), sig(m))
        for j in range(1, m + 1): t = div1(t, 2*j, -1)
        s = add(s, t); m += 1
    return s
A1 = nahm(eps, lambda m: m*(m + 1)//2); B1 = nahm(epsp, lambda m: m*(m + 1)//2)
A0 = nahm(epsp, lambda m: m*(m - 1)//2); B0 = nahm(eps, lambda m: m*(m - 1)//2)
pr = one()
for j in range(N):
    if 2*j + 1 <= N: pr = times1(pr, 2*j + 1, 1)
def rr(off, sgn=1):
    s = [0]*(N + 1); j = 0
    while 2*j*j + off*j <= N:
        t = shift(one(), 2*j*j + off*j, (-1)**j)
        for k in range(1, j + 1): t = div1(t, 2*k, -1)
        s = add(s, t); j += 1
    return s
print(f'    A1 = (-R;R^2) sum (-1)^j R^(2j^2+j)/(R^2;R^2)_j: {"exact" if A1 == mul(pr, rr(1)) else "FAILS"};'
      f'  A0 = -R (-R;R^2) sum (-1)^j R^(2j^2+3j)/(R^2;R^2)_j: {"exact" if A0 == shift(mul(pr, rr(3)), 1, -1) else "FAILS"};'
      f'  A1 B0 + A0 B1 = 2: {"exact" if add(mul(A1, B0), mul(A0, B1)) == [2] + [0]*N else "FAILS"}  (to R^{N})')
# t(R) = - sum_n eps'_n R^{-n(n+1)/2} sum_{m>n} R^{m^2}/(R^2;R^2)_m
tt = [0]*(N + 1); n = 0
while (n + 1)**2 - n*(n + 1)//2 <= N:
    m = n + 1
    while m*m - n*(n + 1)//2 <= N:
        t = shift(one(), m*m - n*(n + 1)//2, -epsp(n))
        for j in range(1, m + 1): t = div1(t, 2*j, -1)
        tt = add(tt, t); m += 1
    n += 1
print('    t(R) =', ' '.join(f'{c:+d}R^{k}' for k, c in enumerate(tt[:16]) if c))
# ---------- (b), (c) ----------
mp.mp.dps = 30
I = mp.mpc(0, 1); pi = mp.pi
k2 = mp.exp(-I*pi/4)/(2*mp.sqrt(2))
chi8 = lambda m: {1: 1, 3: 1, 5: -1, 7: -1}.get(m % 8, 0)        # (-2/m)
def g2(w, M=400): return mp.fsum(m*chi8(m)*mp.exp(I*pi*m*m*w/8) for m in range(1, M, 2))
def g2_iv(v):
    v = mp.mpf(v)
    return g2(I*v) if v >= 1 else v**(-1.5)*g2(I/v)
for v in (mp.mpf(3)/10, mp.mpf(7)/10):
    print(f'(b) g2(iv) = v^(-3/2) g2(i/v) at v = {mp.nstr(v, 2)}: {mp.nstr(abs(g2(I*v, 3000) - v**(-1.5)*g2(I/v)), 3)}')
def N2_period(u): return k2*mp.quad(lambda v: g2_iv(v)/mp.sqrt(I*v + u)*I, [0, 0.25, 1, 4, mp.inf])
def N2_ray(u, th):
    e = mp.exp(I*th)
    return mp.sqrt(2)*mp.quad(lambda t: mp.exp(I*pi*u*(e*t)**2/2)*mp.cosh(pi*e*t/2)/mp.cosh(pi*e*t)*e, [0, 1, 4, mp.inf])
def poch(a, q, n, s=1):
    p = mp.mpc(1)
    for j in range(n): p *= 1 + s*a*q**j
    return p
def mu_(q): return mp.fsum((-1)**n*q**(n*n)*poch(q, q*q, n, -1)/poch(q*q, q*q, n)**2 for n in range(80))
def A_(q): return mp.fsum(q**((n + 1)**2)*poch(q, q*q, n)/poch(q, q*q, n + 1, -1)**2 for n in range(80))
def Yhat(u):
    R = mp.exp(I*pi*u)
    return mp.exp(-I*pi*u/8)*(mu_(-R)/4 - A_(R))
c = lambda u: mp.exp(I*pi/4)/mp.sqrt(u)
for u in (mp.mpc(0.2, 0.9), mp.mpc(-0.35, 1.1), I, mp.mpc(0.5, 0.8)):
    Np = N2_period(u)
    print(f'(b) u = {mp.nstr(u, 3)}: |Yhat + c Yhat(-1/u) - N2| = {mp.nstr(abs(Yhat(u) + c(u)*Yhat(-1/u) - Np), 3)};'
          f'  Lemma P11 (i) ray against period integral: {mp.nstr(abs(N2_ray(u, 0) - Np), 3)}')
def F(u): return mp.fsum(chi8(m)*mp.exp(-I*pi*m*m*u/8) for m in range(1, 400, 2))
# continued from above the axis across the positive real axis (Re u > 0), where c(u) keeps the principal branch;
# the ray of Lemma P11 (i) is turned so that Re(i u w^2) < 0 on it (it stays clear of the poles at +-i(k + 1/2))
for u in (mp.mpc(0.4, -0.7), mp.mpc(0.9, -0.5), mp.mpc(0.7, -1.2), mp.mpc(1.5, -0.05)):
    th = mp.mpf(-mp.arg(-I*u))/2
    Nc = N2_ray(u, th)
    print(f'(c) u = {mp.nstr(u, 3)} (ray arg {mp.nstr(th, 3)}): |F(u) + c(u) F(-1/u) - N2(u)| = {mp.nstr(abs(F(u) + c(u)*F(-1/u) - Nc), 3)}  (|F| = {mp.nstr(abs(F(u)), 4)})')
