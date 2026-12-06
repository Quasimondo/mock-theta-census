"""Theorem 7.2 of Zhu, arXiv:2512.15334v1 (read in full, 6 Dec 2026, Claude Opus), for the two lattices of v106, exactly in floating
point to 1e-9, from Shintani's formula (Proposition 2.1 there) by direct Gauss sums. The lattices are diagonal, so the sum over
t in L/cL factorises into two one-dimensional sums of length |c|.
  L1 = Z^2 with Q = 15 m^2 + 35 s^2 (Gram diag(30, 70), D = 2100, level 420)
  L2 = Z^2 with Q =  6 m^2 + 70 s^2 (Gram diag(12, 140), D = 1680, level 840)
  1. For random A in SL2(Z) with N | c > 0: rho(A)_{w,v} = delta_{aw,v} mu(a,c) e(abQ(w)), mu as in (1.6), all w, v of a sample.
  2. For random A in Gamma(840) with c > 0: rho(A) is the identity on the sample (what v106 uses).
  3. Control: A in Gamma(420) outside Gamma(840) is the identity for L1 but not for L2.
"""
import random, cmath
from math import gcd
from fractions import Fraction as F
def e(x): return cmath.exp(2j*cmath.pi*float(x % 1))      # reduce mod 1 exactly first (Fractions)
def kron(m, n):                                        # Kronecker symbol (m/n)
    if n == 0: return 1 if abs(m) == 1 else 0
    r = 1
    if n < 0:
        n = -n
        if m < 0: r = -r
    while n % 2 == 0:
        n //= 2
        if m % 2 == 0: return 0
        if m % 8 in (3, 5): r = -r
    m %= n; a, b = m, n
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5): r = -r
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3: r = -r
        a %= b
    return r if b == 1 else 0
def rho1d(g, a, c, d, y, x):                           # one coordinate: Q = g m^2/2 ... with Gram entry g; y, x in (1/g)Z
    s = 0
    for t in range(c):
        u = y + t
        s += e((F(a)*g*u*u/2 - g*u*x + F(d)*g*x*x/2)/c)
    return s
def rho(G, A, w, v):                                   # Shintani (2.2), n = 2, c > 0
    a, b, c, d = A
    D = G[0]*G[1]
    s = rho1d(G[0], a, c, d, w[0], v[0])*rho1d(G[1], a, c, d, w[1], v[1])
    return (-1j)**1 * s/(D**0.5*c)                       # (-i sgn c)^(n/2) = -i for n = 2
def mu(G, a, c):
    D = G[0]*G[1]
    if a % 2: return kron(-(1 if a > 0 else -1)*c, abs(a))**2*kron(D, a)*e(F(2*(1 if a > 0 else -1)*(1 - a), 8))
    return kron(a, D)
def randA(Nc, Na=1):                                   # random A with Nc | c > 0, a = 1 mod Na, b = 0 mod Na
    while True:
        c = Nc*random.randint(1, 2); a = Na*random.randint(-3, 3) + 1
        if gcd(a, c) != 1: continue
        # solve a d - b c = 1 with b = 0 mod Na
        for b0 in range(-3000, 3000):
            b = Na*b0
            if (1 + b*c) % a == 0:
                return (a, b, c, (1 + b*c)//a)
def Qf(G, w): return F(G[0])*w[0]*w[0]/2 + F(G[1])*w[1]*w[1]/2
def red(G, w): return tuple(F((x*g) % g, g) for x, g in zip(w, G))   # w mod L, w in (1/g)Z
random.seed(7)
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
for name, G, N in (('L1', (30, 70), 420), ('L2', (12, 140), 840)):
    sample = [(F(random.randrange(G[0]), G[0]), F(random.randrange(G[1]), G[1])) for _ in range(4)]
    ok = True
    for _ in range(2):
        A = randA(N); a, b, c, d = A
        for w in sample:
            for v in sample + [red(G, (a*w[0], a*w[1]))]:
                want = (mu(G, a, c)*e(a*b*Qf(G, w))) if red(G, (a*w[0], a*w[1])) == red(G, v) else 0
                ok &= abs(rho(G, A, w, v) - want) < 1e-9
    report(f'{name}: Theorem 7.2 (rho = delta_(aw,v) mu(a,c) e(abQ(w))) for two random A with N | c, 4 x 5 entries', ok)
    ok = True
    for _ in range(2):
        A = randA(840, 840)
        for w in sample:
            for v in sample:
                ok &= abs(rho(G, A, w, v) - (1 if red(G, w) == red(G, v) else 0)) < 1e-9
    report(f'{name}: A in Gamma(840) acts as the identity, two random A', ok)
A = randA(420, 420)
while A[0] % 840 == 1 and A[1] % 840 == 0: A = randA(420, 420)
for name, G in (('L1', (30, 70)), ('L2', (12, 140))):
    w = (F(1, G[0]), F(1, G[1]))
    val = rho(G, A, w, w)
    print(f'  control, A in Gamma(420) \\ Gamma(840) = {A}: rho_(w,w) for {name} = {val:.6f}')
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
