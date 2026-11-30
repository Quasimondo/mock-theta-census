"""Independent spot check of v61 (Claude Opus, 30 Nov 2026), own code (nothing from psi_star/v57-v61). Base p = -t.
Laurent series in p are dicts {exponent: integer}, truncated above at p^N."""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
def add(*xs):
    c = {}
    for a in xs:
        for e, v in a.items():
            if e <= N: c[e] = c.get(e, 0) + v
    return {e: v for e, v in c.items() if v}
def sc(k, a): return {e: k*v for e, v in a.items() if k*v}
def sh(a, s): return {e + s: v for e, v in a.items() if e + s <= N}
def mul(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            if i + j <= N: c[i + j] = c.get(i + j, 0) + x*y
    return {e: v for e, v in c.items() if v}
def div1(a, e, s):                                                       # a/(1 + s p^e), e > 0
    if not a: return {}
    lo = min(a); b = {}
    for k in range(lo, N + 1):
        v = a.get(k, 0) - s*b.get(k - e, 0)
        if v: b[k] = v
    return b
def qq(a, m):                                                            # a/(Q;Q)_m, Q = p^2
    for j in range(1, m + 1): a = div1(a, 2*j, -1)
    return a
def prod(start, step, sgn=-1, n=None):                                   # prod (1 + sgn p^{start+step j})
    a = {0: 1}; j = 0
    while start + step*j <= N and (n is None or j < n):
        e = start + step*j; a = add(a, {k + e: sgn*v for k, v in a.items()}); j += 1
    return a
Pi = prod(1, 2); QQinf = prod(2, 2)
theta = lambda j: {-(n*n): 0 for n in range(1)} and add(*[{-n*n: (-1)**n} for n in range(-j, j + 1)])
psi = lambda j: add(*[{-n*(n + 1): (-1)**n} for n in range(0, j + 1)]) if j >= 0 else {}
def Nsum(i, g, jmax=None):                                               # N_i[g] = sum_j p^{2j^2+(2i+1)j} g_j/(Q;Q)_j
    s = {}; j = 0
    while True:
        gj = g(j); base = 2*j*j + (2*i + 1)*j
        if gj and base + min(gj) <= N: s = add(s, qq(sh(gj, base), j))
        elif base - (j + i)**2 > N: break                               # all weights here have exponents >= -(j+i)^2 roughly
        j += 1
        if j > N: break
    return s
n_ = lambda i: Nsum(i, lambda j: {0: 1})
Ups = lambda i: Nsum(i, theta)
Psi = lambda i: Nsum(i, lambda j: psi(j + i - 1))
eq = lambda a, b: {e: v for e, v in a.items() if e <= N - 50} == {e: v for e, v in b.items() if e <= N - 50}
L = lambda Y, i: add(Y(i), sc(-1, Y(i + 1)), sc(-1, sh(Y(i + 2), 2*i + 3)))
I = 6
print('Lemma P15 (i)   L(n)_i = 0:', all(eq(L(n_, i), {}) for i in range(I)))
print('Lemma P15 (ii)  L(Ups)_i = -2 p^(2i+2) (Q;Q)inf/(Q;Q)_(i+1):', all(eq(L(Ups, i), sc(-2, sh(qq(QQinf, i + 1), 2*i + 2))) for i in range(I)))
print('Lemma P15 (iii) L(Psi)_i = -(-1)^i p^(-i(i+1)) Pi:', all(eq(L(Psi, i), sc(-(-1)**i, sh(Pi, -i*(i + 1)))) for i in range(I)))
# Theorem 44
def rhs44(w):
    s = {}; k = 0
    while 2*k*k + 3*k - k*k <= N:
        s = add(s, div1(qq(sh(w(k), 2*k*k + 3*k), k), 2*k + 1, -1)); k += 1
    return mul(Pi, s)
P0, P1 = Psi(0), Psi(1)
print('Theorem 44 (I2-) n0 Psi1 - n1 Psi0 = Pi sum p^(2k^2+3k)/((Q;Q)_k (1-p^(2k+1))):',
      eq(add(mul(n_(0), P1), sc(-1, mul(n_(1), P0))), rhs44(lambda k: {0: 1})))
print('Theorem 44 (I2+) N0[theta_j] Psi1 - N1[theta_(j+1)] Psi0 = Pi sum p^(2k^2+3k) theta_k/(...):',
      eq(add(mul(Ups(0), P1), sc(-1, mul(Nsum(1, lambda j: theta(j + 1)), P0))), rhs44(theta)))
Z = {}; k = 0
while 3*k <= N:
    Z = add(Z, sc((-1)**k, qq(sh(Psi(k), k*k + 2*k), k))); k += 1
print('Z = sum (-1)^k p^(k^2+2k) Psi_k/(Q;Q)_k = 0:', eq(Z, {}))
print('N1[theta_(j+1)] = Ups_1 - 2 p^-1 (Q;Q)inf:', eq(Nsum(1, lambda j: theta(j + 1)), add(Ups(1), sc(-2, sh(QQinf, -1)))))
print(f'(exact, compared to p^{N - 50}; Lemma P15 for i < {I})')
# Numerics: Mordell reciprocity mu(1/2; tau) = -i c mu(1/2; -1/tau), and Lemma P13 mu(1/2; tau) = H0(tau) - i c H0(-1/tau),
# H0 = 1/8 R^(-1/4) [mu(R^2) - 4A(-R^2) - 4R B_o(R)], the bracket taken from my own series in ../v59/check_v59.py (order 150).
import runpy, io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    old = sys.argv; sys.argv = ['check_v59.py', '150']
    g = runpy.run_path('../v59/check_v59.py'); sys.argv = old
br = g['add'](g['add'](g['sq'](g['MU']), g['scal'](-4, g['sq'](g['qsub'](g['A'], -1)))), g['scal'](-4, g['shift'](g['Bo'], 1)))
br = [int(x) for x in br]
from mpmath import mp, mpc, exp, pi, sqrt, quad, cosh, inf
mp.dps = 30
cc = lambda tau: exp(pi*1j/4)/sqrt(tau)
mu_half = lambda tau: quad(lambda s: exp(-pi*1j*tau*s*s)/cosh(pi*s), [0, 2, 5, inf])
H0 = lambda tau: exp(pi*1j*tau/4)/8*sum(c*exp(-pi*1j*tau)**k for k, c in enumerate(br))
for tau in (mpc(0.3, -0.9), mpc(-0.2, -0.6), mpc(-1.2, -0.8), mpc(1.7, -0.5)):
    m = mu_half(tau)
    print(f'tau={complex(tau)}: Mordell |mu - (-i c mu\')| = {float(abs(m + 1j*cc(tau)*mu_half(-1/tau))):.1e};  '
          f'Lemma P13 |mu - H0 + i c H0\'| = {float(abs(m - H0(tau) + 1j*cc(tau)*H0(-1/tau))):.1e}')
