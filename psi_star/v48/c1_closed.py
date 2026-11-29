"""Addendum v48: the constants in closed form at roots of unity of order 3, 4, 6, and a table for all orders up to 12.
   expansion(p, N, order) gives  O(e(p/N) e^(-w)) ~ sum_E e^(E/w)(c_0 + c_1 w + ...).  Here d_k = c_k/c_0.
   (a) N = 3: c_0^2 and d_1..d_5 in Q(sqrt 5, sqrt -3)        (the stress test, round 4, fitted c_0^2, d_1 and the imaginary part of d_2)
   (b) N = 4: c_0^4 and d_1..d_4 in Q(sqrt 3, i) for both exponentials; comparison with the published constants of Folsom-Males-Rolen-Storzer for v_1
   (c) N = 6: for E = -i Cl_2/18: c_0^12 and d_k;  for E = +i Cl_2/18: c_0 = 0 (to the working precision), c_1^12 and c_k/c_1
   (d) table: for every primitive root of order N <= 12 (p < N/2): E, c_0, |c_0|^2
   (e) N odd <= 15: the numbers (sqrt 5/2)|c_0(zeta)|^2 over the classes p < N/2: their sum and product (integers)
Usage: python3 c1_closed.py"""
from roots import *
from mpmath import pslq, sqrt, mpf, mpc, nstr, clsin, pi as mpi
from functools import reduce
ctx.prec = 900; mp.dps = 160
TOL = mpf(10)**-120
def ident(z, basis, names):
    out = []
    for part, im in ((z.real, False), (z.imag, True)):
        if abs(part) < TOL: continue
        sel = [k for k, b in enumerate(basis) if (abs(b.imag) > 1e-50) == im]
        vec = [part] + [(basis[k].imag if im else basis[k].real) for k in sel]
        rel = pslq(vec, maxcoeff=10**40, maxsteps=10**6, tol=TOL)
        if rel is None or rel[0] == 0: return "not identified: " + nstr(z, 20)
        for k, r in zip(sel, rel[1:]):
            if r: out.append(f"({Fr(-r, rel[0])}) {names[k]}" if names[k] != "1" else f"{Fr(-r, rel[0])}")
    return " + ".join(out) if out else "0"
s3 = sqrt(3); s5 = sqrt(5); I = mpc(0, 1); Cl = clsin(2, mpi/3)
B3 = [mpc(1), mpc(s5), I*s3, I*s3*s5]; n3 = ["1", "sqrt5", "i sqrt3", "i sqrt15"]
B4 = [mpc(1), mpc(s3), I, I*s3]; n4 = ["1", "sqrt3", "i", "i sqrt3"]
def lab(E):
    E = tomp(E, 30)
    return f"pi^2/(20*{round(float(mpi**2/20/E.real))})" if abs(E.imag) < 1e-20 else f"{'+' if E.imag > 0 else '-'}i Cl_2/{round(float(Cl/abs(E.imag)))}"
print("(a) N = 3, zeta = e(1/3):  O ~ c_0 e^(pi^2/(180 w)) (1 + d_1 w + d_2 w^2 + ...)")
E, c = expansion(1, 3, 5)[0]; c = [tomp(x, 150) for x in c]
print("    c_0 =", nstr(c[0], 25), ";  c_0^2 =", ident(c[0]**2, B3, n3))
for k in range(1, 6): print(f"    d_{k} =", ident(c[k]/c[0], B3, n3))
print("(b) N = 4, zeta = i:  O ~ sum over E = -+i Cl_2/8 of c_0 e^(E/w)(1 + d_1 w + ...)")
for E, c in expansion(1, 4, 4):
    c = [tomp(x, 150) for x in c]
    print(f"    E = {lab(E)}:  c_0 = {nstr(c[0], 25)};  c_0^4 = {ident(c[0]**4, B4, n4)}")
    for k in range(1, 5): print(f"       d_{k} =", ident(c[k]/c[0], B4, n4))
print("    Folsom-Males-Rolen-Storzer, Theorem 1.2 (3) (for v_1): gamma^-+ = 1/(2 (3 (2 +- sqrt3))^(1/4)), coefficients (1/3 +- 77 sqrt3/216) i z, (-89449/31104 -+ 647 sqrt3/648) z^2:")
print("       2 gamma^+ =", nstr(2/(2*(3*(2 - s3))**mpf("0.25")), 25), ";  2 gamma^- =", nstr(2/(2*(3*(2 + s3))**mpf("0.25")), 25), " (the two |c_0| above; the series are theirs with z = -w)")
print("(c) N = 6, zeta = e(1/6)")
for E, c in expansion(1, 6, 5):
    c = [tomp(x, 150) for x in c]
    if abs(c[0]) > TOL:
        print(f"    E = {lab(E)}:  c_0 = {nstr(c[0], 25)};  c_0^12 = {ident(c[0]**12, B4, n4)}")
        for k in range(1, 6): print(f"       d_{k} =", ident(c[k]/c[0], B4, n4))
    else:
        print(f"    E = {lab(E)}:  |c_0| = {nstr(abs(c[0]), 3)} (zero);  c_1 = {nstr(c[1], 25)};  c_1^12 = {ident(c[1]**12, B4, n4)}")
        for k in range(2, 6): print(f"       c_{k}/c_1 =", ident(c[k]/c[1], B4, n4))
ctx.prec = 500
print("(d) all primitive roots of order N <= 12 (p < N/2; the conjugate root has the conjugate expansion)")
for N in range(1, 13):
    for p in ([0] if N == 1 else [1] if N == 2 else [p for p in range(1, (N + 1)//2) if gcd(p, N) == 1]):
        for E, c in expansion(p, N, 2):
            c0 = tomp(c[0], 40); c0 = mpc(c0.real if abs(c0.real) > 1e-30 else 0, c0.imag if abs(c0.imag) > 1e-30 else 0)
            print(f"    e({p}/{N}):  E = {lab(E):>14s}   c_0 = {nstr(c0.real, 14, strip_zeros=False):>18s} {'+' if c0.imag >= 0 else '-'} {nstr(abs(c0.imag), 14, strip_zeros=False):<17s} i   |c_0|^2 = {nstr(abs(c0)**2, 14)}")
print("(e) N odd: v(zeta) = (sqrt 5/2)|c_0(zeta)|^2 over p < N/2, gcd(p, N) = 1")
for N in (3, 5, 7, 9, 11, 13, 15):
    vals = [abs(tomp(expansion(p, N, 1)[0][1][0], 60))**2*s5/2 for p in range(1, (N + 1)//2) if gcd(p, N) == 1]
    S = sum(vals); P = reduce(lambda a, b: a*b, vals)
    print(f"    N = {N:2d}: v = {', '.join(nstr(v, 10) for v in vals)};  sum = {nstr(S, 30)}, product = {nstr(P, 30)};  distance to integers {nstr(abs(S - round(S)), 2)}, {nstr(abs(P - round(P)), 2)}")
