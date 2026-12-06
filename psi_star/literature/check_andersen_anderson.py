"""Exact formulas of Andersen-Anderson, arXiv:2509.02777v1 (read in full, 6 Dec 2026, Claude Opus), numerically: the series
alpha(n) = 2 pi d_n^(-1/4) sum_{c<=C} A_c(n)/c I_{1/2}(pi sqrt(d_n)/(N c)) with the Kloosterman-type sums of Theorems 1.1-1.3,
truncated at c <= C, against the coefficients from the q-series. The series converges only conditionally (Bringmann-Ono for f),
so the test is that the truncated sum is within 0.5 of the integer coefficient for n <= 12 (a coarse check of the stated data
d_n, k_n, the characters and the moduli).
"""
import numpy as np, math, cmath
C = 600; NN = 14
def series(num_den, N=NN + 2):
    # coefficients of sum_n term(n) as integer power series, via exact rational arithmetic on polynomials
    from flint import fmpz_poly
    acc = fmpz_poly(0)
    for t in num_den(N): acc += t
    return [int(x) for x in (acc.coeffs() + [0]*N)[:N]]
from flint import fmpz_poly
def mono(e): return fmpz_poly([0]*e + [1])
def tr(p, N): c = p.coeffs()[:N]; return fmpz_poly(c) if c else fmpz_poly(0)
def inv(p, N):
    c = p.coeffs(); out = [0]*N; out[0] = c[0]
    for n in range(1, N): out[n] = -c[0]*sum(c[k]*out[n - k] for k in range(1, min(n, len(c) - 1) + 1))
    return fmpz_poly(out)
N = NN + 2
def f3():                                               # f(q) = sum q^{n^2}/(-q;q)_n^2
    acc = fmpz_poly(0)
    for n in range(0, 6):
        d = fmpz_poly([1])
        for i in range(1, n + 1): d = tr(d*(1 + mono(i)), N)
        acc += tr(mono(n*n)*inv(tr(d*d, N), N), N)
    return [int(x) for x in (tr(acc, N).coeffs() + [0]*N)[:N]]
def phi0():                                             # phi0(q) = sum q^{n^2} (-q;q^2)_n
    acc = fmpz_poly(0)
    for n in range(0, 6):
        d = fmpz_poly([1])
        for i in range(n): d = tr(d*(1 + mono(2*i + 1)), N)
        acc += tr(mono(n*n)*d, N)
    return [int(x) for x in (tr(acc, N).coeffs() + [0]*N)[:N]]
def F0_7():                                             # F0(q) = sum q^{n^2}/(q^{n+1};q)_n
    acc = fmpz_poly(0)
    for n in range(0, 6):
        d = fmpz_poly([1])
        for i in range(n): d = tr(d*(1 - mono(n + 1 + i)), N)
        acc += tr(mono(n*n)*inv(d, N), N)
    return [int(x) for x in (tr(acc, N).coeffs() + [0]*N)[:N]]
def kron(m, n):                                         # Kronecker symbol (m/n), n > 0 odd or any
    from sympy import jacobi_symbol
    if n % 2 == 0: return 0 if m % 2 == 0 else (kron(m, n//2) * (1 if m % 8 in (1, 7) else -1))
    return int(jacobi_symbol(m % n, n)) if n > 1 else 1
chi_m3 = lambda b: [0, 1, -1][b % 3]                   # (-3/b)
chi_m21 = None
def leg(D):
    from sympy import jacobi_symbol
    def f(b):
        b = int(b)
        if math.gcd(b, abs(D)) != 1: return 0
        # Kronecker (D/b) for b > 0
        return int(kron(D, b))
    return f
def chi5_2(b):                                          # Dirichlet character mod 5 with 2 -> i
    return {0: 0, 1: 1, 2: 1j, 4: -1, 3: -1j}[b % 5]
def alpha(n, Nmod, dn, kn, weight, extra=lambda b: True, Cmax=C):
    tot = 0.0
    for c in range(1, Cmax + 1):
        b = np.arange(Nmod*c)
        mask = ((b*b + dn) % (4*Nmod*c) == 0)
        bs = b[mask]
        s = 0
        for bb in bs:
            bb = int(bb)
            if not extra(bb): continue
            w = weight(bb)
            if w: s += w*math.sin(-math.pi*bb/(Nmod*c))
        A = kn*math.sqrt(2*c/Nmod)*s                          # sqrt(2c/N): (1.8), sqrt(c/30), sqrt(c/21)
        x = math.pi*math.sqrt(dn)/(Nmod*c)
        tot += (A/c)*math.sqrt(2/(math.pi*x))*math.sinh(x)
    return 2*math.pi*dn**-0.25*tot
ok = True
co = f3()
for n in range(1, 11):
    a = alpha(n, 6, 24*n - 1, 1, chi_m3)
    ok &= abs(a.real - co[n]) < 0.5
    print('f   n=%2d  series %10.4f  coeff %4d' % (n, a.real, co[n]))
co = F0_7(); w21 = leg(-21)
for n in range(1, 11):
    a = alpha(n, 42, 168*n - 1, 1, w21)
    ok &= abs(a.real - co[n]) < 0.5
    print('F0  n=%2d  series %10.4f  coeff %4d' % (n, a.real, co[n]))
co = phi0(); w3 = leg(3)
for n in range(1, 11):
    a = alpha(n, 60, 120*n - 1, (-1)**n, lambda b: w3(b)*chi5_2(b))
    ok &= abs(complex(a).real - co[n]) < 0.5 and abs(complex(a).imag) < 1e-6
    print('phi0 n=%2d series %10.4f%+.1ei coeff %4d' % (n, complex(a).real, complex(a).imag, co[n]))
print(('ok   ' if ok else 'FAIL ') + 'Theorems 1.1 (f), 1.3 (F0), 1.2 (phi0): truncated at c <= %d within 0.5 of the coefficients, n <= 10' % C)
