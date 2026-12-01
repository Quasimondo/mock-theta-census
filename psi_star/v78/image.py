#!/usr/bin/env python3
"""Addendum v78: the lattice sums as solutions of the image of the functional equation of F; the two divergent expansions.

  python3 image.py        (mpmath, 300 digits because the sums at negative indices cancel; 8 seconds)

 1  F(z) = 1 + z q F(zq) + z q^2 F(zq^2) for |q| < 1, and the same for the other half -Fcheck(1/z)/(2z)
 2  G_i = -(-1)^i Q^{i(i-1)/2} Psi*_{-i}/(2(-Q;Q)) solves G_i + Q G_{i+1} + Q^{-i} G_{i+2} = Q^{-i} for Psi* = Psi + a nu + b Upsilon
 3  i -> +infinity: G_i against the partial sums of sum_n c_n z^n, c_n = Q^{-n(n+1)}(-Q;Q)_n, z = -Q^i
 4  i -> -infinity: z G_i against -1/2 + (-1)^i b J1/(2(-Q;Q)) and, for b = 0, the partial sums of the other half
 5  2(-Q;Q)^2 sigma^h = -4 c^ ;  the product candidate
"""
from mpmath import mp, mpf, mpc, qp, nstr
mp.dps = 300
Q = mpf('0.2')
def w(n, sign):                    # alpha (sign = -1) or beta (sign = +1) with their extensions to negative indices
    if n >= 0: return sum(sign**m*Q**(-mpf(m*(m + 1))/2) for m in range(n + 1))
    if n == -1: return mpf(0)
    return (-sign)*w(-n - 2, sign) if sign == 1 else w(-n - 2, sign)
def N(i, weight): return sum((-1)**j*Q**(j*j + i*j)*weight(j)/qp(Q, Q, j) for j in range(0, 70 + abs(i)))
nu = lambda i: N(i, lambda j: 1)
Ups = lambda i: N(i, lambda j: w(j + i - 1, 1))
Psi = lambda i: N(i, lambda j: w(j + i - 1, -1))
mq = qp(-Q, Q); J1 = qp(Q, Q)
print("1. the functional equation at q = 0.3, z = -0.7 + 0.2i:")
q = mpf('0.3'); z = mpc('-0.7', '0.2')
F = lambda z: sum(z**n*q**(n*(n + 1)//2)*qp(-q, q, n) for n in range(0, 60))
Fc = lambda v: sum(v**n*q**(n*n + n)/qp(-q, q, n) for n in range(0, 40))
Oh = lambda z: -Fc(1/z)/(2*z)
print("   F: %s   other half: %s" % (nstr(abs(F(z) - 1 - z*q*F(z*q) - z*q*q*F(z*q*q)), 3), nstr(abs(Oh(z) - 1 - z*q*Oh(z*q) - z*q*q*Oh(z*q*q)), 3)))
a = mpf('0.37'); b = mpf('-0.21')
nus = {i: nu(i) for i in range(-13, 14)}; ups = {i: Ups(i) for i in range(-13, 14)}; psis = {i: Psi(i) for i in range(-13, 14)}
def G(i, a, b):
    s = psis[-i] + a*nus[-i] + b*ups[-i]
    return -(-1)**i*Q**(mpf(i*(i - 1))/2)*s/(2*mq)
print("2. the image equation at Q = 0.2, -9 <= i <= 8, relative defect:")
for (aa, bb) in ((0, 0), (a, 0), (a, b)):
    d = max(abs(G(i, aa, bb) + Q*G(i + 1, aa, bb) + Q**(-i)*G(i + 2, aa, bb) - Q**(-i))*Q**i for i in range(-9, 9))
    print("   a = %s, b = %s: %s" % (nstr(aa, 3), nstr(bb, 3), nstr(d, 3)))
print("3. z -> 0 (i -> +infinity), a = 0.37, b = -0.21:  G_i - sum_{n<N} c_n z^n, divided by c_N z^N")
c = lambda n: Q**(-n*(n + 1))*qp(-Q, Q, n)
for i in (6, 8, 10, 12):
    zz = -Q**i
    print("   i = %2d:" % i, "  ".join("N = %d: %s" % (Nn, nstr((G(i, a, b) - sum(c(n)*zz**n for n in range(Nn)))/(c(Nn)*zz**Nn), 8)) for Nn in (1, 2, 3)))
print("4. z -> infinity (i -> -infinity): z G_i")
h = lambda n: -mpf(1)/2 if n == 0 else -mpf(1)/2/(Q**(mpf(n*(n + 1))/2)*qp(-Q, Q, n))     # z G ~ sum_n h_n z^{-n}
for i in (-6, -8, -10, -12):
    zz = -Q**i
    v1 = zz*G(i, a, b); pred = -mpf(1)/2 + (-1)**i*b*J1/(2*mq)
    v0 = zz*G(i, a, 0)
    print("   i = %3d: b = -0.21: z G - [-1/2 + (-1)^i b J1/(2(-Q;Q))] = %s;   b = 0: (z G - sum_{n<N} h_n z^-n)/(h_N z^-N), N = 1, 2: %s, %s" % (
        i, nstr(v1 - pred, 3), nstr((v0 - h(0))/(h(1)/zz), 8), nstr((v0 - h(0) - h(1)/zz)/(h(2)/zz**2), 8)))
mp.dps = 30
s = mp.sqrt(Q); A = qp(s, Q); B = qp(-s, Q); psi = qp(Q*Q, Q*Q)/qp(Q, Q*Q)
sig = -mpf(1)/4*psi*(B**8 + A**8)/mq**4
chat = J1*(A**8 + B**8)/8
print("5. 2(-Q;Q)^2 sigma^h + 4 c^ = %s" % nstr(abs(2*mq**2*sig + 4*chat), 3))
