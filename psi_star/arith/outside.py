"""Bringmann-Folsom-Rhoades question for Part 13: the q-series of the odd-even identities at |q| > 1.
Claim (termwise algebra, (aQ^k;Q)_n -> q-Pochhammers with Q = 1/q): G(z; 1/q) = G(-z; q), v1(1/q) = v1(q),
P(1/q) = P(q), R(1/q) = R(q) with R = sum (-1)^n q^{n(n+1)/2}/(-q;q)_n^2. Checked by direct summation at |q| > 1."""
import mpmath as mp
mp.mp.dps = 40
def poch(a, q, n):
    p = mp.mpc(1)
    for j in range(n): p *= 1 - a*q**j
    return p
def S(f, M=400): return mp.fsum(f(n) for n in range(M))
G  = lambda z, q: S(lambda m: z**m*q**(m*(m+1)//2)/poch(q*q, q*q, m))
v1 = lambda q: S(lambda m: q**(m*(m+1)//2)/poch(-q*q, q*q, m))
P  = lambda q: S(lambda n: 0 if n == 0 else (-1)**(n-1)*q**(2*n*n)/poch(-q, q*q, 2*n), 120)
R  = lambda q: S(lambda n: (-1)**n*q**(n*(n+1)//2)/poch(-q, q, n)**2)
for q in (mp.mpc(0.6, 0.5), mp.mpc(-0.3, 0.7)):
    Q = 1/q
    print(f'q = {mp.nstr(q, 3)}, |1/q| = {mp.nstr(abs(Q), 4)}')
    for z in (1, -1, 1j):
        print(f'   G({z}; 1/q) - G({-z}; q) = {mp.nstr(abs(G(z, Q) - G(-z, q)), 3)}')
    print(f'   v1(1/q) - v1(q) = {mp.nstr(abs(v1(Q) - v1(q)), 3)};  P(1/q) - P(q) = {mp.nstr(abs(P(Q) - P(q)), 3)};  R(1/q) - R(q) = {mp.nstr(abs(R(Q) - R(q)), 3)}')
    print(f'   so R = v1(-q) + 2P holds outside:  R(1/q) - v1(-1/q) - 2P(1/q) = {mp.nstr(abs(R(Q) - v1(-Q) - 2*P(Q)), 3)}')
