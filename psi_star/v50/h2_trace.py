"""Addendum v50: the same test over fields of higher degree, by traces.
   f_{s}(q) = sum_k s^k q^(k^2)/(q;q)_k with s a primitive root of unity of order N: the saddles are the roots of s x^2 + x - 1 = 0.
   Summing f(h) f(-h) over all saddles and all primitive s gives a series with rational coefficients (the trace from the field of x to Q).
   If f(h) f(-h) is integral away from a finite set of primes in u = q - 1, so is its trace.  Controls: the traces of f(h) and of f(h)^2.
   Also printed: the discriminant of the minimal polynomial of x (the polynomial prod_s (s x^2 + x - 1)).
Usage: python3 h2_trace.py [M]      (default 16)"""
import sys
from math import gcd
from habiro_lib import *
import sympy
M = int(sys.argv[1]) if len(sys.argv) > 1 else 16
prec = 5000; mp.dps = 1200; ctx.prec = prec; DIG = 1100
pi = acb.pi()
def e_(fr): return mid((acb(0, 2)*pi*cq(fr)).exp())
X = sympy.symbols("x")
print(f"order M = {M}")
for N in (2, 3, 4, 6, 5, 8, 12):
    T = [mpc(0)]*(M + 1); Tf = [mpc(0)]*(M + 1); T2 = [mpc(0)]*(M + 1); count = 0
    for p in range(1, N + 1):
        if gcd(p, N) != 1: continue
        s = e_(Fr(p, N)); disc = mid((1 + 4*s).sqrt())
        for x0 in (mid((-1 + disc)/(2*s)), mid((-1 - disc)/(2*s))):
            a, res = saddle_series(Fr(2), Fr(0), Fr(p, N) % 1, [(acb(1), Fr(1))], x0, M, prec); count += 1
            am = [tomp(x, DIG) for x in a]
            for k in range(M + 1):
                Tf[k] += am[k]
                T[k] += sum(am[i]*am[k - i]*(-1)**(k - i) for i in range(k + 1))
                T2[k] += sum(am[i]*am[k - i] for i in range(k + 1))
    # the polynomial prod_s (s x^2 + x - 1) = resultant in s of (s x^2 + x - 1) and the cyclotomic polynomial
    S_ = sympy.symbols("s")
    pol = sympy.Poly(sympy.resultant(S_*X**2 + X - 1, sympy.cyclotomic_poly(N, S_), S_), X)
    D = sympy.discriminant(pol)
    print(f"N = {N}: {count} saddles; polynomial of x: {pol.as_expr()}; discriminant = {D} = {sympy.factorint(D)}")
    for lab, S in (("trace of f(h) f(-h)", T), ("control: trace of f(h)", Tf), ("control: trace of f(h)^2", T2)):
        assert max(abs(v.imag) for v in S) < mpf(10)**-900
        r = [ratl(v.real, DIG) for v in S]
        assert all(v is not None for v in r)
        ps, w = primes_in_den(in_u(r, M))
        print(f"   {lab}, in u: primes in the denominators {ps}" + (f", unexplained cofactor {w} digits" if w else ""))
