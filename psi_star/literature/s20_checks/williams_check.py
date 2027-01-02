# S20: Williams arXiv:1711.10519v2 p. 8-9, items (1) m = 5 and (6) m = 20, as read on the page images:
# sum_r H(4n - m r^2) = (5/3) sigma_1(n, chi_5) for n = 3, 7 mod 10; = (2/3) sigma_1(n, chi_20) for n = 3, 7, 13, 17 mod 20,
# with sigma_1(n, chi_m) = sum_{d | n} d * (m / (n/d)) (Kronecker symbol), from the display on p. 8 with d_gamma = 1.
import sys; sys.path.insert(0, 'psi_star/literature/s20_checks')
from fractions import Fraction as F
from sympy import divisors
from sympy.ntheory import legendre_symbol
from h_mod5_check import H
def kron(m, k):  # Kronecker symbol (m/k) for m = 5, 20, k >= 1
    from sympy.ntheory.residue_ntheory import jacobi_symbol
    if m == 20:
        if k % 2 == 0: return 0
        return jacobi_symbol(5, k)  # (20/k) = (4/k)(5/k) = (5/k) for k odd
    if m == 5:
        s = 1; kk = k
        while kk % 2 == 0: kk //= 2; s *= -1      # (5/2) = -1
        return s * (jacobi_symbol(5, kk) if kk > 1 else 1)
def sig(n, m): return sum(d * kron(m, n // d) for d in divisors(n))
def lhs(n, m): return sum(H(4*n - m*r*r) for r in range(-40, 41) if m*r*r <= 4*n)
bad = tot = 0
for n in range(1, 700):
    if n % 10 in (3, 7):
        tot += 1
        if lhs(n, 5) != F(5, 3)*sig(n, 5): bad += 1; print('m=5', n, lhs(n, 5), F(5,3)*sig(n,5))
    if n % 20 in (3, 7, 13, 17):
        tot += 1
        if lhs(n, 20) != F(2, 3)*sig(n, 20): bad += 1; print('m=20', n, lhs(n, 20), F(2,3)*sig(n,20))
print(f'{tot} cases n < 700: {bad} mismatches')
