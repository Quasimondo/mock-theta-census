"""Addendum v48: the dual terms, from the exact counts.
   X(n) = OE(n) - sum_(N <= 30) Z_N(n)   (primary terms of n1_counts.py; needs layers.pkl, which n1_counts.py writes).
   (a) q = -1.  Y_T(n) = Z_2(n) with the exponents +-i Cl_2/2 replaced by +-i Cl_2/2 - pi^2 T (the term p^T, p = e^(-pi^2/w), times the same series).
       If the expansion at q = -1 is multiplied by 1 + b_1 p + b_2 p^2 + b_3 p^3 + ..., then X = b_1 Y_1 + b_2 Y_2 + b_3 Y_3 + ... + (other roots).
       Printed: X/Y_1 (-> b_1), then (X - b_1 Y_1)/Y_2 and (X - b_1 Y_1)/Y_3 with b_1 = -1.   O(-p) = 1 - p - 2 p^3 - 2 p^5 + p^6 - 3 p^7 ...
   (b) q = +-i.  After subtracting the terms of O(-p) up to p^9 at q = -1, a least-squares fit over 40 consecutive n of
           remainder(n) = 2 Re[ i^(-n) (f_+ U_+(n) + f_- U_-(n)) ],   U_+- = the two sums of Z_4 with E -> E - pi^2/4,
       for the two complex numbers f_+, f_-  (the first coefficients of the dual series at q = i; O(-i p) would give -i for both).
Usage: python3 d1_dual.py"""
import pickle
from n1_counts import *
from mpmath import matrix, qr_solve
lays = layers(30, verbose=False)
OE = oe(40040)
def X(n): return mpf(OE[n]) - sum(Z(N, lays[N], n) for N in range(1, 31))
def Y(n, T): return Z(2, lays[2], n, shift=T*mpi**2)
print("(a) q = -1")
for n in (12000, 12001, 20000, 20001, 40000, 40001):
    x = X(n); y1, y2, y3 = Y(n, 1), Y(n, 2), Y(n, 3); r = x + y1
    print(f"   n = {n}: X = {nstr(x, 10)};  X/Y_1 = {nstr(x/y1, 10)};  (X + Y_1)/Y_2 = {nstr(r/y2, 5)};  (X + Y_1)/Y_3 = {nstr(r/y3, 5)};  log10 |X|, |X + Y_1|, |X + Y_1 + 2 Y_3| = "
          f"{float(log10(abs(x))):.2f}, {float(log10(abs(r))):.2f}, {float(log10(abs(r + 2*y3))):.2f}", flush=True)
print("(b) q = +-i: fit of the first dual coefficients on n = 40000 .. 40039")
p, ex = lays[4][0]
ns = list(range(40000, 40040)); A = matrix(len(ns), 4); b = matrix(len(ns), 1); raw = []
for i, n in enumerate(ns):
    rem = X(n) - sum((-1)**T*OE[T]*Y(n, T) for T in range(1, 10) if OE[T])
    us = [exp(-2j*mpi*n/4)*bes_sum(E - mpi**2/4, c, n) for E, c in ex]
    sc = abs(us[0]) + abs(us[1]); raw.append((rem, us, sc))
    A[i, 0] = 2*us[0].real/sc; A[i, 1] = -2*us[0].imag/sc; A[i, 2] = 2*us[1].real/sc; A[i, 3] = -2*us[1].imag/sc; b[i] = rem/sc
sol, res = qr_solve(A, b)
nb = sqrt(sum(x**2 for x in b))
print(f"   exponents of the two sums: {nstr(ex[0][0].imag, 8)} i - pi^2/4 and {nstr(ex[1][0].imag, 8)} i - pi^2/4")
print(f"   f_+ = {nstr(mpc(sol[0], sol[1]), 6)},  f_- = {nstr(mpc(sol[2], sol[3]), 6)};  norm of the data {nstr(nb, 4)}, of the residual {nstr(res, 4)}")
r0 = sqrt(sum((rem/sc)**2 for rem, us, sc in raw)); r1 = sqrt(sum(((rem - 2*((mpc(0, -1))*(us[0] + us[1])).real)/sc)**2 for rem, us, sc in raw))
print(f"   with f_+ = f_- = -i fixed: norm of the residual {nstr(r1, 4)}  (without the term: {nstr(r0, 4)})")
