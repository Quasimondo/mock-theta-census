"""Round 14b, block 2: Theorems 106, 109 (v98, v99): the asymptotic expansion of the negative half at
zeta e^{-s} against the formal power series of -F_1(k, l; q) (resp. +F_3) at q = zeta^{-1} e^{s}.

Formal side: the coefficients c_0 .. c_4 of the truncated sum (n < 6N; the omitted terms are O(s^6)) by a
Cauchy integral on |s| = 0.004 (64 nodes, 160 digits). Lattice side: Q^{Q(a)} N_a^-(zeta e^{-s}) in mpmath at
30 values of s, a least-squares polynomial of degree 14 in s; the first five coefficients are compared.
Also Theorem 107 for k = 1 in the same way: the lattice values u_k = G^(-Q^k) are not computed here
(they need v86); see the report.
"""
import sys, time
import numpy as np
import mpmath as mp
from fractions import Fraction as Fr
from cor6 import H, comp_of, Qa, lattice_np, poch

mp.mp.dps = 40
T0 = time.time()


def F_trunc(j, k, l, q, N):
    tot = mp.mpc(0)
    nmax = 6 * N + 2
    for n in range(0, nmax):
        if j == 3 and n == 0:
            continue
        pz = mp.mpf(1)
        for i in range(1, (n if j == 1 else n - 1) + 1):
            pz *= 1 - q ** i
        h = H(k, l, 0 if j == 1 else 1, n)
        e, c = h.coeffs()
        hv = sum(a * q ** (e + kk) for kk, a in enumerate(c))
        tot += (-1) ** n * q ** (n * (n + 1) // 2) * pz * hv
    return tot


def formal_coeffs(j, k, l, x0, M=5, r=mp.mpf("0.004"), K=64):
    N = x0.denominator
    zinv = mp.exp(-2j * mp.pi * mp.mpf(x0.numerator) / N)
    sgn = -1 if j == 1 else 1
    vals = [sgn * F_trunc(j, k, l, zinv * mp.exp(r * mp.exp(2j * mp.pi * m / K)), N) for m in range(K)]
    return [sum(vals[m] * mp.exp(-2j * mp.pi * m * d / K) for m in range(K)) / K / r ** d for d in range(M)]


def lattice_values(j, k, l, x0, ss):
    N = x0.denominator
    al, be = comp_of(j, k, l)
    ex, co = lattice_np(k, al, be, 60 / min(ss), -1)
    ex = [int(e) for e in ex]; co = [mp.mpf(c) for c in co]
    z0 = mp.exp(2j * mp.pi * mp.mpf(x0.numerator) / N)
    out = []
    for s in ss:
        z = z0 * mp.exp(-mp.mpf(s))
        acc = mp.mpc(0)
        for e, c in zip(ex, co):
            acc += c * z ** e
        out.append(acc)
    return out


def main():
    print("== 14b.2 Theorems 106, 109: residues r_m(s) = (v(s) - sum_{d<m} c_d s^d)/s^m against c_m ==")
    print("   v(s) = Q^{Q(a)} N_a^-(zeta e^{-s}) (lattice, 30 digits); c_d from the formal series of -F_1 / +F_3 at zeta^{-1} e^{s}")
    ok = True
    cases = [(1, 1, 1, Fr(0, 1)), (1, 1, 1, Fr(1, 2)), (1, 1, 1, Fr(1, 3)), (3, 1, 1, Fr(1, 4)),
             (1, 2, 1, Fr(1, 2)), (3, 2, 2, Fr(1, 3))]
    for j, k, l, x0 in cases:
        N = x0.denominator
        mp.mp.dps = 160
        fc = formal_coeffs(j, k, l, x0)
        mp.mp.dps = 30
        ss = [mp.mpf("0.004") / N / 2 ** i for i in range(3)]
        vs = lattice_values(j, k, l, x0, ss)
        rows = []
        for m in range(5):
            rel = []
            for s, v in zip(ss, vs):
                r = (v - sum(fc[d] * s ** d for d in range(m))) / s ** m
                rel.append(abs(r - fc[m]) / abs(fc[m]))
            rows.append(f"c{m}={mp.nstr(fc[m], 6)}: " + "/".join(mp.nstr(x, 2) for x in rel))
            if m <= 3:
                ok &= rel[-1] < rel[0] and rel[-1] < 0.5
        print(f"  k={k} l={l} F_{j} at e({x0}), s = {mp.nstr(ss[0], 2)}/2^i: |r_m(s) - c_m|/|c_m| ->")
        print("      " + "; ".join(rows) + f"  [{time.time() - T0:.0f}s]")
    print("14b.2 results:", ok)


if __name__ == "__main__":
    main()
