# Slater 1951, p. 468, group B, read on the page image (30 Dec 2026). Her convention (p. 462, (1.3)):
#   beta_n = sum_{r<=n} alpha_r / ((x)_{n+r} (q)_{n-r}),  alpha_0 = 1;  x = q  <-> modern "relative to a = 1", x = q^2 <-> "relative to a = q".
# Exact check with rational q: each row as read, n <= 8.
from fractions import Fraction as Fr
q = Fr(3, 7)
def poch(a, n):
    p = Fr(1)
    for k in range(n): p *= 1 - a * q**k
    return p
def qp(e):  # q^e for half-integer e given as Fraction
    assert e.denominator in (1, 2)
    return q**int(e) if e.denominator == 1 else None
import math
# work with q = s^2 so half-integer powers are exact
s = Fr(3, 7); q = s * s
def Q(e2):  # q^(e2/2) = s^e2
    return s**e2
rows = {
 "B(1)": (q,    lambda n: 1/poch(q, n),         lambda r: (-1)**r * Q(3*r*r) * (Q(r) + Q(-r))),
 "B(2)": (q,    lambda n: q**n/poch(q, n),      lambda r: (-1)**r * Q(3*r*r) * (Q(3*r) + Q(-3*r))),
 "B(3)": (q**2, lambda n: 1/poch(q, n),         lambda r: (-1)**r * Q(3*r*r + r) * (1 - q**(2*r+1)) / (1 - q)),
 "B(4)": (q**2, lambda n: q**n/poch(q, n),      lambda r: (-1)**r * (Q((3*r+2)*(r-1)) * (1 - q**r) + Q((3*r+5)*r) * (1 - q**(r+1))) / (1 - q)),
}
for name, (x, beta, alpha) in rows.items():
    ok = True
    for n in range(9):
        rhs = sum((Fr(1) if r == 0 else alpha(r)) / (poch(x, n + r) * poch(q, n - r)) for r in range(n + 1))
        ok &= (rhs == beta(n))
    print(name, "x =", "q" if x == q else "q^2", "pair holds exactly for n <= 8:", ok)
# Our pair (Part III v2 / addendum v294 (B3); DS15 Example 1 at x = q), relative to a = q:
ours = lambda r: (-1)**r * q**(r*(3*r+1)//2) * (1 - q**(2*r+1)) / (1 - q)
print("ours == Slater B(3) alpha for r <= 8:", all(ours(r) == rows["B(3)"][2](r) for r in range(1, 9)))
