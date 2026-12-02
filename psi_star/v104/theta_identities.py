"""Addendum v104, Corollary 8 and Observation M14: the eight theta identities, from products and theta series only.

With  P(a,b) = (Q^a, Q^{10-a}, Q^10; Q^10)_inf (Q^b, Q^{20-b}; Q^20)_inf   ((Q)_inf times Rogers' series, up to Q^{e/4}),
      N(r,s) = sum_n (Q^{35n^2+(7r-5s)n} - Q^{35n^2+(7r+5s)n+rs}),
      f(a)   = sum_s (-1)^s Q^{(35s^2+as)/2},
Theorem 111, Theorem 112 and Rogers' identities give (Q)_inf^2 A* and (Q)_inf^2 B* as P N - Q^e P N, and Observation M14
of v103 says that these are (Q)_inf times combinations of f. The eight identities are printed by the script.

The left sides are assembled from Theorem 111 (the signs and powers of Q), Theorem 112 (N) and Rogers' products (P).

python3 theta_identities.py [order]     (default 3000; under a minute)
"""
import sys
from flint import fmpz_series, ctx
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
ctx.cap = ORD + 9
W = ORD + 8
def ser(d):
    co = [0]*(W + 1)
    for e, c in d.items():
        if 0 <= e <= W: co[e] += c
    return fmpz_series(co)
def mono(e): return ser({e: 1})
def triple(a, m):          # (Q^a, Q^{m-a}, Q^m; Q^m)_inf = sum_n (-1)^n Q^{m n(n-1)/2 + a n}
    return ser({m*n*(n - 1)//2 + a*n: (-1)**(n % 2) for n in range(-200, 201) if 0 <= m*n*(n - 1)//2 + a*n <= W})
def euler(m):              # (Q^m; Q^m)_inf
    return ser({m*n*(3*n - 1)//2: (-1)**(n % 2) for n in range(-200, 201) if m*n*(3*n - 1)//2 <= W})
def P(a, b): return triple(a, 10)*triple(b, 20)/euler(20)
def N(r, s):
    d = {}
    for n in range(-40, 41):
        d[35*n*n + (7*r - 5*s)*n] = d.get(35*n*n + (7*r - 5*s)*n, 0) + 1
        d[35*n*n + (7*r + 5*s)*n + r*s] = d.get(35*n*n + (7*r + 5*s)*n + r*s, 0) - 1
    return ser(d)
def f(a):
    return ser({(35*s*s + a*s)//2: (-1)**(s % 2) for s in range(-60, 61)})
E = euler(1)
# Rogers: (Q)_inf Z_{chi,eps} = Q^{e4/4} P(.,.) with e4 = eps(1+2chi) mod 4
ROG = {(0, 0): (0, (2, 6)), (0, 1): (1, (3, 4)), (1, 0): (0, (1, 8)), (1, 1): (3, (4, 2))}
# Theorem 112: (Q)_inf S = Q^{e4/4} Q^pw N(r,s);  keys (f3, sequence, parity)
PAIR = {(False, "a", 0): (1, 0, (1, 1)), (False, "a", 1): (0, 4, (4, 1)), (False, "b", 0): (1, 1, (3, 1)), (False, "b", 1): (0, 0, (2, 1)),
        (True, "a", 0): (1, 2, (1, 3)), (True, "a", 1): (0, 3, (1, 4)), (True, "b", 0): (1, 1, (2, 4)), (True, "b", 1): (0, 1, (2, 3))}
# Observation M14 (v103): (Q)_inf A* etc. as (shift, series): the series is Q^shift times the claimed theta combination
M14 = {(False, 1, "a"): (0, f(1) + mono(3)*f(29)), (False, 1, "b"): (0, -1*f(15)),
       (False, 2, "a"): (0, -1*mono(1)*f(15)),      (False, 2, "b"): (0, f(13) - mono(2)*f(27)),
       (True, 1, "a"): (0, -1*f(11) + mono(3)*f(31)), (True, 1, "b"): (1, mono(2)*f(25)),
       (True, 2, "a"): (0, mono(2)*f(25)),           (True, 2, "b"): (1, -1*f(3) + mono(1)*f(17))}
worst = True
for f3 in (False, True):
    for l in (1, 2):
        chi = l - 1
        for nm in ("a", "b"):
            # (-1)^chi Q^{-(1-chi)^2/4 (-2)} [Z_{chi,chi} S_+ - Z_{chi,1-chi} S_-], times (Q)_inf^2, in quarter powers
            terms = []
            for sgn, eps, par in ((1, chi, 0), (-1, 1 - chi, 1)):
                e4z, ab = ROG[chi, eps]; e4s, pw, rs = PAIR[f3, nm, par]
                q4 = e4z + e4s - (1 - chi)**2 - (8 if f3 else 0) + 4*pw
                assert q4 % 4 == 0
                terms.append((sgn, q4//4, ab, rs))
            sh, rhs = M14[f3, l, nm]
            low = min(t[1] for t in terms) + sh
            assert low >= 0, low
            lhs = sum((t[0]*mono(t[1] + sh)*P(*t[2])*N(*t[3]) for t in terms), ser({}))
            if (chi + (1 if f3 else 0)) % 2: lhs = -1*lhs
            d = (lhs - E*rhs).coeffs()
            first = next((i for i, v in enumerate(d[:ORD + 1]) if v != 0), None)
            worst = worst and first is None
            desc = " ".join("%sQ^%d P(%d,%d) N(%d,%d)" % ("+" if t[0]*(-1 if (chi + (1 if f3 else 0)) % 2 else 1) > 0 else "-", t[1] + sh, t[2][0], t[2][1], t[3][0], t[3][1]) for t in terms)
            print("%s, l=%d, %s*: %s = (Q)_inf * [Q^%d * claim of M14]: %s" % ("F_3" if f3 else "F_1", l, nm.upper(), desc, sh, "equal to Q^%d" % ORD if first is None else "DIFFER at Q^%d" % first))
print("all eight hold to Q^%d" % ORD if worst else "SOME FAIL")
