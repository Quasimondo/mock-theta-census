"""Turaev-Viro invariants of the Gieseking manifold and psi1* at roots of unity (Claude Opus, 1 Dec 2026; own code).
(1) 6j form (Chen-Yang, arXiv:1503.02547 3.4.1, as quoted in docs/related-tmin.md T8): TV_r = sum_a [2a+1] |a a a; a a a|,
    0 <= a <= (r-2)/3, q = h = e^{2 pi i/r}, [n] = (h^n - h^-n)/(h - h^-1), Racah formula with spins a.
(2) colour sum (related-tmin T8): TV_r = (1/2r) sum_{N=1}^{r-1} (2 - h^N - h^-N) J_N(4_1; t), t = h^2, J_N by Habiro's formula.
(3) S_r = sum_{n<r} (-1)^n h^{n(n+1)/2} (-h;h)_n = 3 psi1*(h) (Abel summation of the period-r tail)."""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, log, polylog
mp.dps = 40
I = mpc(0, 1)
def qint(n, h): return (h**n - h**(-n))/(h - 1/h)
def qfact(n, h):
    r = mpc(1)
    for k in range(1, n + 1): r *= qint(k, h)
    return r
def sixj_aaa(a, h):
    D2 = qfact(a, h)**3/qfact(3*a + 1, h)                      # Delta(a,a,a)^2
    s = fsum((-1)**z*qfact(z + 1, h)/(qfact(z - 3*a, h)**4*qfact(4*a - z, h)**3) for z in range(3*a, 4*a + 1))
    return D2**2*s
def TV_6j(r):
    h = exp(2*pi*I/r)
    return fsum(qint(2*a + 1, h)*sixj_aaa(a, h) for a in range(0, (r - 2)//3 + 1))
def J41(N, h):                                                   # J_N(4_1; t), t = h^2, half powers of t = powers of h
    tot = mpc(0); p = mpc(1)
    for k in range(0, N):
        if k > 0: p *= (h**(N + k) - h**(-(N + k)))*(h**(N - k) - h**(-(N - k)))
        tot += p
    return tot
def TV_col(r):
    h = exp(2*pi*I/r)
    return fsum((2 - h**N - h**(-N))*J41(N, h) for N in range(1, r))/(2*r)
def S(r):
    h = exp(2*pi*I/r); tot = mpc(0); p = mpc(1)
    for n in range(r):
        if n > 0: p *= 1 + h**n
        tot += (-1)**n*h**(n*(n + 1)//2)*p
    return tot
V = polylog(2, exp(I*pi/3)).imag
if __name__ == '__main__':
    print('r, TV by 6j, TV by colour sum, |difference|, (2pi/(r-2)) log|TV|  (vol G = %.6f)' % float(V))
    for r in (7, 9, 11, 13, 21, 31):
        a, b = TV_6j(r), TV_col(r)
        print(f'{r:3d} {complex(a):.10g} {complex(b):.10g} {float(abs(a - b)):.1e} {float(2*pi/(r - 2)*log(abs(a))):.6f}')
    print('r, w = S_r e^{-2 pi i (4-r)/12}/TV_r, (1 - Re w) r, -(Im w) r')
    for r in (31, 61, 101, 201):
        w = S(r)*exp(-2*pi*I*(4 - r)/12)/TV_col(r)
        print(f'{r:3d} {complex(w):.8f} {float((1 - w.real)*r):.4f} {float(-w.imag*r):.4f}')
