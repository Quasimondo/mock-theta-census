"""Independent spot check of docs/related-tmin.md §4 (Claude Opus, 1 Dec 2026), own code, nothing from psi_star/tmin.
1. Calibration: 1 + psi0(zeta) = xi (xi - 1) I_P(xi), xi = zeta^-2, for the Poincare sphere, against a DIFFERENT formula for its
   WRT invariant: the cyclotomic (Le / Habiro / Lawrence-Zagier) series W(q) = 1/(1-q) sum_{n>=0} q^n (q^{n+1};q)_{n+1},
   finite at roots of unity; we look for the normalization c(q) * W(q^s) that matches, then test it on many roots.
2. T4: h(z) = [j(-qz)/j(z)] R(q/z) solves h(z) = zq h(zq) + zq^2 h(zq^2), R(w) = sum w^n q^{n^2}/(q;q)_n.
3. T3 facts with SnapPy: Vol3 = m007(3,1), cs, a geodesic with 2cosh(l/2) = e^{-+ i pi/3}.
4. T1 arithmetic: (2/sqrt5) sin(pi/5) = e^{-0.642965}."""
from mpmath import mp, mpf, mpc, exp, pi, fsum, sqrt, sin, log, cosh
mp.dps = 30
I = mpc(0, 1)
def poch(a, q, n):
    r = mpc(1)
    for j in range(n): r *= 1 - a*q**j
    return r
def psi0_root(z, N):                                                    # Ramanujan psi0 at a root of unity of even order N: (-q;q)_n = 0 for n >= N/2
    return fsum(z**((n + 1)*(n + 2)//2)*poch(-z, z, n) for n in range(N//2 + 1))
def W(q, r):                                                             # cyclotomic series at a primitive r-th root of unity: terms vanish once n+1 <= r <= 2n+1
    return fsum(q**n*poch(q**(n + 1), q, n + 1) for n in range(r))/(1 - q)
print('1. Poincare sphere: 1 + psi0(zeta) against xi (xi - 1) W(xi^s), xi = zeta^-2')
from math import gcd
cases = [(k, N) for N in range(4, 31, 2) for k in range(1, N) if gcd(k, N) == 1]
for s in (1, -1):
    worst = 0; ratios = set()
    for k, N in cases:
        zeta = exp(2*pi*I*k/N); xi = zeta**-2; r = N//gcd(2, N)                # order of xi
        r = N//2 if N % 4 == 0 or True else N
        from math import gcd as g
        ordxi = N//g(2*k, N) if False else N//g(N, 2)
        lhs = 1 + psi0_root(zeta, N)
        rhs = xi*(xi - 1)*W(xi**s, ordxi)
        worst = max(worst, abs(lhs - rhs))
    print(f'   s = {s:+d}: max |1 + psi0(zeta) - xi(xi-1) W(xi^s)| over {len(cases)} roots (orders 4..30) = {float(worst):.1e}')
print('2. T4: h(z) = zq h(zq) + zq^2 h(zq^2)')
def j_(x, q): return poch(x, q, 400)*poch(q/x, q, 400)*poch(q, q, 400)
def R(w, q): return fsum(w**n*q**(n*n)/poch(q, q, n) for n in range(60))
def h(z, q): return j_(-q*z, q)/j_(z, q)*R(q/z, q)
for z, q in ((mpc(0.4, 0.7), mpc(0.3, 0.2)), (mpc(-1.3, 0.2), mpc(-0.25, 0.4))):
    print(f'   |h(z) - zq h(zq) - zq^2 h(zq^2)| = {float(abs(h(z, q) - z*q*h(z*q, q) - z*q*q*h(z*q*q, q))):.0e}')
q = mpc(0.3, 0.2); G = 1/(poch(q, q**5, 300)*poch(q**4, q**5, 300)); H = 1/(poch(q**2, q**5, 300)*poch(q**3, q**5, 300))
print(f'   R(q) - H(q) = {float(abs(R(q, q) - H)):.0e},  R(1) - G(q) = {float(abs(R(1, q) - G)):.0e}')
print('4. (2/sqrt5) sin(pi/5) =', float(2/sqrt(5)*sin(pi/5)), ' e^-0.642965 =', float(exp(-mpf('0.642965'))))
print('3. SnapPy:')
import warnings; warnings.filterwarnings('ignore')
import snappy
M = snappy.Manifold('m007(3,1)')
print('   m007(3,1): volume', M.volume(), ' H1', M.homology())
for nm, f in (('m007', (3, 1)), ('m003', (-3, 1)), ('m003', (-2, 3))):   # cs of a closed filling: through the cusped manifold
    X = snappy.Manifold(nm); X.chern_simons(); X.dehn_fill(f)
    print(f'   {nm}{f}: volume {X.volume()}, cs {X.chern_simons()}')
print('   L5a1(-6,1)(-3,2) (the Whitehead filling of [GTY]) isometric to m007(3,1):', snappy.Manifold('L5a1(-6,1)(-3,2)').is_isometric_to(M))
L = M.length_spectrum(1.5)
for g in L[:6]:
    ln = g['length']; tr = 2*cosh(mpc(float(ln.real()), float(ln.imag()))/2)
    print(f'   geodesic length {ln}: 2cosh(l/2) = {complex(tr):.10f}')
print('   e^{-i pi/3} =', complex(exp(-I*pi/3)))
