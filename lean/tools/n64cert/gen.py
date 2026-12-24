#!/usr/bin/env python3
"""Certificates for v209 Corollary 72 (b), k <= 5 (lean/MockTheta/N64DCor72b.lean).

For every k = 1..5, alpha = 0..2k+1, b = 0..k-1 (beta = 2b + 1) the class
a = (alpha/(2p), beta/(2p')) is written as (X0/(4p), Y0/(4p')) with X0 = 2 alpha, Y0 = 2 beta, and
the lattice points are X = X0 + (8k+8) n, Y = Y0 + (8k+4) nu.  We look for a value
D0 = (2k+1) X^2 - (2k+2) Y^2 (the frequency m = D0 / (16 (2k+1)(2k+2))) whose coefficient
2 c(m) = sum over the points with D = D0 of (h3 + h3) (-1)^(n+nu) is non-zero, where the sum is
over the box |n| <= (s + |X0|) / (8k+8), |nu| <= (s + |Y0|) / (8k+4), s^2 >= 2|D0|; the Lean
file proves that the support of the frequency lies in that box.  Output: the Lean list
`n64_certs` of tuples (k, alpha, b, D0, s).  Usage: python3 gen.py > certs.txt
"""
import math


def h3(a, b):
    return 2 if a < b else (1 if a == b else 0)


def coeff(k, X0, Y0, D0, s):
    R1 = (s + abs(X0)) // (8 * k + 8)
    R2 = (s + abs(Y0)) // (8 * k + 4)
    c = 0
    for n1 in range(-R1, R1 + 1):
        for n2 in range(-R2, R2 + 1):
            X = X0 + (8 * k + 8) * n1
            Y = Y0 + (8 * k + 4) * n2
            if (2 * k + 1) * X * X - (2 * k + 2) * Y * Y == D0:
                w = h3((2 * k + 2) * abs(Y), (2 * k + 1) * abs(X)) + h3(abs(X), abs(Y))
                c += w * (1 if (n1 + n2) % 2 == 0 else -1)
    return c


def main():
    out = []
    for k in range(1, 6):
        for al in range(2 * k + 2):
            for b in range(k):
                X0, Y0 = 2 * al, 2 * (2 * b + 1)
                cand = set()
                for n1 in range(-4, 5):
                    for n2 in range(-4, 5):
                        X = X0 + (8 * k + 8) * n1
                        Y = Y0 + (8 * k + 4) * n2
                        cand.add((2 * k + 1) * X * X - (2 * k + 2) * Y * Y)
                for D0 in sorted(cand, key=lambda d: (abs(d), d)):
                    s = math.isqrt(2 * abs(D0))
                    if s * s < 2 * abs(D0):
                        s += 1
                    if coeff(k, X0, Y0, D0, s) != 0:
                        out.append((k, al, b, D0, s))
                        break
                else:
                    raise SystemExit(f"no certificate for {(k, al, b)}")
    items = [f"({k}, {a}, {b}, {d}, {s})" for k, a, b, d, s in out]
    lines, cur = [], "  ["
    for it in items:
        piece = it + ", "
        if len(cur) + len(piece) > 98:
            lines.append(cur.rstrip())
            cur = "   "
        cur += piece
    lines.append(cur.rstrip().rstrip(",") + "]")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
