#!/usr/bin/env python3
"""v105 section 6 item 1, looked at again on 6 Dec 2026 (Claude Fable 5.2).

The sequence gamma_rho dual to Q^(-i) c_{2i}/(Q)_{2i} relative to a = 1:
    Q^(-i) c_{2i} = sum_{rho=0}^{i} gamma_rho [2i; i - rho],
c_kappa the remainder of the lattice values of k = 1 (c_0 = c_1 = 0, c_kappa = Q^kappa c_{kappa-2} + Q c_{kappa-1} - Q^kappa).
gamma_rho is not sparse, but gamma_rho / (Q^(rho-1) (Q)_{2 rho}), as a power series, begins with a sparse series
whose exponents are linear in rho:  2 - 2Q - 2Q^(2rho-6) + 2Q^(2rho-3) - 2Q^(2rho+1) + 2Q^(4rho-17) - 2Q^(4rho-12) + ...
Exact integer arithmetic (python-flint).
"""
from flint import fmpz_poly as P
x = P([0, 1])
def qp(n):
    r = P([1])
    for j in range(1, n + 1):
        r = r * (1 - x ** j)
    return r
def gb(A, B):
    if B < 0 or B > A:
        return P([0])
    return qp(A) // (qp(B) * qp(A - B))
N = 18
c = [P([0]), P([0])]
for k in range(2, 2 * N + 2):
    c.append(x ** k * c[k - 2] + x * c[k - 1] - x ** k)
gam = []
for i in range(N + 1):
    s = c[2 * i] // (x ** i) - sum((gam[r] * gb(2 * i, i - r) for r in range(i)), P([0]))
    gam.append(s)
def quot(p, d, n):
    pc = [int(t) for t in p.coeffs()] + [0] * n
    dc = [int(t) for t in d.coeffs()] + [0] * n
    out = []
    for m in range(n):
        out.append(pc[m] - sum(dc[j] * out[m - j] for j in range(1, m + 1)))
    return out
print("gamma_1..4:", [str(g) for g in gam[1:5]])
print("rho: lowest exponent, degree, number of terms, largest |coefficient|")
for r in range(1, N + 1):
    co = [int(t) for t in gam[r].coeffs()]
    print("  %2d: %3d %4d %3d %2d" % (r, min(i for i, v in enumerate(co) if v), gam[r].degree(), sum(1 for v in co if v), max(abs(v) for v in co)))
ok1 = ok2 = True
print("gamma_rho / (Q^(rho-1) (Q)_{2 rho}) as a power series: the first nonzero terms (exponent, coefficient)")
for r in range(6, N + 1):
    g = gam[r] // x ** (r - 1)
    s = quot(g, qp(2 * r), 4 * r + 2)
    nz = [(i, v) for i, v in enumerate(s) if v]
    print("  %2d:" % r, nz[:8])
    want = {}
    for e, v in ((0, 2), (1, -2), (2 * r - 6, -2), (2 * r - 3, 2), (2 * r + 1, -2), (4 * r - 17, 2), (4 * r - 12, -2)):
        want[e] = want.get(e, 0) + v
    if r >= 9:
        ok1 = ok1 and all(s[i] == want.get(i, 0) for i in range(0, 4 * r - 17))        # below the family of slope 4
    if r >= 14:
        ok2 = ok2 and all(s[i] == want.get(i, 0) for i in range(0, 4 * r - 6))         # including its first two terms
print("below Q^(4rho-17): 2 - 2Q - 2Q^(2rho-6) + 2Q^(2rho-3) - 2Q^(2rho+1), 9 <= rho <= 18:", ok1)
print("below Q^(4rho-6): the same + 2Q^(4rho-17) - 2Q^(4rho-12), 14 <= rho <= 18:", ok2)
print("leading exponents of the families: 0, 2rho-6, 4rho-17 = 2j rho - (5j^2+7j)/2 for j = 0, 1, 2")
