"""Addendum v107: the finite identities behind Rogers' four identities and Schur's polynomial identities, checked exactly.

[L; m] is the Gaussian binomial coefficient in Q, computed from the product formula (not from Pascal's rule); zero unless 0 <= m <= L.

 1. Lemma P87 (a):  P(N) = sum_lam (-1)^lam Q^{lam(3lam+1)/2} [N; floor((N-3lam)/2)] = 1,  N <= NMAX;
    the four residual identities of its proof (exact polynomials), for all j <= J and all m in a range.
 2. Lemma P87 (b):  (R00) 1   = sum_n Q^{6n^2-n}[2j; j-3n]      - Q^{6n^2+5n+1}[2j; j-3n-1]
                    (R01) 1   = sum_n Q^{6n^2-n}[2j+1; j-3n+1]  - Q^{6n^2+5n+1}[2j+1; j-3n-1]
                    (R10) Q^j = sum_n Q^{6n^2+2n}([2j; j-3n] - [2j; j-3n-1])
                    (R11) Q^j = sum_n Q^{6n^2-4n}[2j+1; j-3n+1] - Q^{6n^2+8n+2}[2j+1; j-3n-1],   j <= NMAX/2.
 3. Lemma P88 (Schur's polynomial identities): with y_{k+2} = y_{k+1} + Q^k y_k, e_0 = 1, e_1 = 0, D_0 = 0, D_1 = 1:
       D_k = sum_n (-1)^n Q^{n(5n+1)/2} [k-1; floor((k-1-5n)/2)],   e_k = sum_n (-1)^n Q^{n(5n-3)/2} [k-1; floor((k-1-5n)/2)+1],
    k <= NMAX; and the residual identities of the proof (cases A, B; s = 0, 1) for j <= J and m in a range.
 4. Theorem 118 (Rogers' identities as theta series): (Q)_inf z = T_a to Q^ORD, and Cauchy's summation
       sum_n Q^{n(n+N)}/((Q)_n (Q)_{n+N}) = 1/(Q)_inf for N <= 12, to Q^ORD.

python3 finite.py [NMAX] [ORD]      (default 80 3000; under a minute; needs python-flint)
"""
import sys
from flint import fmpz_poly, fmpz_series, ctx
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 80
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
J = 14
X = fmpz_poly([0, 1]); ONE = fmpz_poly([1]); ZERO = fmpz_poly([0])
def mono(e):
    assert e >= 0, e
    return X**e
_po = {0: ONE}
def poch(n):
    if n not in _po: _po[n] = poch(n - 1)*(ONE - mono(n))
    return _po[n]
_g = {}
def G(L, m):
    if m < 0 or m > L or L < 0: return ZERO
    if (L, m) not in _g:
        q, r = divmod(poch(L), poch(m)*poch(L - m))
        assert r == ZERO
        _g[L, m] = q
    return _g[L, m]
def fl(a, b): return a // b            # floor division, also for negative a

ok_all = True
def report(name, ok):
    global ok_all
    ok_all = ok_all and ok
    print("   %-78s %s" % (name, "holds" if ok else "FAILS"))

print("1. Lemma P87 (a)")
def P(N): return sum(((-1)**(lam % 2)*mono(lam*(3*lam + 1)//2)*G(N, fl(N - 3*lam, 2)) for lam in range(-N - 2, N + 3)), ZERO)
report("P(N) = 1 for N <= %d" % NMAX, all(P(N) == ONE for N in range(NMAX + 1)))
ok = True
for j in range(0, J + 1):
    for m in range(-j - 2, j + 3):
        # N = 2j -> 2j+1
        ok = ok and G(2*j + 1, j - 3*m) - G(2*j, j - 3*m) == mono(j + 3*m + 1)*G(2*j, j - 3*m - 1) if j + 3*m + 1 >= 0 else ok and G(2*j + 1, j - 3*m) == G(2*j, j - 3*m) and G(2*j, j - 3*m - 1) == ZERO
        ok = ok and (G(2*j + 1, j - 3*m - 1) - G(2*j, j - 3*m - 2) == mono(j - 3*m - 1)*G(2*j, j - 3*m - 1) if j - 3*m - 1 >= 0 else G(2*j + 1, j - 3*m - 1) == ZERO and G(2*j, j - 3*m - 2) == ZERO)
        # N = 2j+1 -> 2j+2
        ok = ok and (G(2*j + 2, j + 1 - 3*m) - G(2*j + 1, j - 3*m) == mono(j + 1 - 3*m)*G(2*j + 1, j + 1 - 3*m) if j + 1 - 3*m >= 0 else G(2*j + 2, j + 1 - 3*m) == ZERO and G(2*j + 1, j - 3*m) == ZERO)
        ok = ok and (G(2*j + 2, j - 3*m - 1) - G(2*j + 1, j - 3*m - 1) == mono(j + 3*m + 3)*G(2*j + 1, j - 3*m - 2) if j + 3*m + 3 >= 0 else G(2*j + 2, j - 3*m - 1) == G(2*j + 1, j - 3*m - 1) and G(2*j + 1, j - 3*m - 2) == ZERO)
        # exponents: (6m^2+m) + (j+3m+1) = (6m^2+7m+2) + (j-3m-1);  (6m^2+m) + (j+1-3m) = [6(m-1)^2+7(m-1)+2] + [j+3(m-1)+3]
        ok = ok and 6*m*m + m + j + 3*m + 1 == 6*m*m + 7*m + 2 + j - 3*m - 1 and 6*m*m + m + j + 1 - 3*m == 6*(m - 1)**2 + 7*(m - 1) + 2 + j + 3*(m - 1) + 3
report("the residual identities of the proof, j <= %d" % J, ok)

print("2. Lemma P87 (b)")
R = range(-NMAX, NMAX + 1)
def lau(e, poly, j):       # Q^e * poly with e possibly negative only when poly = 0
    return ZERO if poly == ZERO else mono(e)*poly
report("(R00), j <= %d" % (NMAX//2), all(sum((lau(6*n*n - n, G(2*j, j - 3*n), j) - lau(6*n*n + 5*n + 1, G(2*j, j - 3*n - 1), j) for n in range(-j - 1, j + 2)), ZERO) == ONE for j in range(NMAX//2 + 1)))
report("(R01)", all(sum((lau(6*n*n - n, G(2*j + 1, j - 3*n + 1), j) - lau(6*n*n + 5*n + 1, G(2*j + 1, j - 3*n - 1), j) for n in range(-j - 2, j + 3)), ZERO) == ONE for j in range(NMAX//2 + 1)))
report("(R10)", all(sum((lau(6*n*n + 2*n, G(2*j, j - 3*n) - G(2*j, j - 3*n - 1), j) for n in range(-j - 2, j + 3)), ZERO) == mono(j) for j in range(NMAX//2 + 1)))
report("(R11)", all(sum((lau(6*n*n - 4*n, G(2*j + 1, j - 3*n + 1), j) - lau(6*n*n + 8*n + 2, G(2*j + 1, j - 3*n - 1), j) for n in range(-j - 2, j + 3)), ZERO) == mono(j) for j in range(NMAX//2 + 1)))

print("3. Lemma P88 (Schur's polynomial identities)")
e = {0: ONE, 1: ZERO}; D = {0: ZERO, 1: ONE}
for k in range(NMAX): e[k + 2] = e[k + 1] + mono(k)*e[k]; D[k + 2] = D[k + 1] + mono(k)*D[k]
def Xs(L, s): return sum(((-1)**(n % 2)*lau(n*(5*n + 1)//2 - 2*s*n, G(L, fl(L - 5*n, 2) + s), 0) for n in range(-L - 3, L + 4)), ZERO)
report("D_k = the sum, 1 <= k <= %d" % NMAX, all(D[k] == Xs(k - 1, 0) for k in range(1, NMAX + 1)))
report("e_k = the sum, 1 <= k <= %d" % NMAX, all(e[k] == Xs(k - 1, 1) for k in range(1, NMAX + 1)))
c = lambda n, s: n*(5*n + 1)//2 - 2*s*n
ok = True
for s in (0, 1):
    for j in range(1, J + 1):
        for m in range(-j - 2, j + 3):
            a = j - 5*m + s; b = j - 5*m - 3 + s
            # case A: tops 2j+1, 2j, 2j-1
            lhs = G(2*j + 1, a) - G(2*j, a) - mono(2*j)*G(2*j - 1, a - 1)
            ok = ok and lhs == (mono(2*j + 1 - a)*G(2*j - 1, a - 2) if G(2*j - 1, a - 2) != ZERO else ZERO)
            lhs = G(2*j + 1, b + 1) - G(2*j, b) - mono(2*j)*G(2*j - 1, b)
            ok = ok and lhs == (mono(b + 1)*G(2*j - 1, b + 1) if G(2*j - 1, b + 1) != ZERO else ZERO)
            ok = ok and a - 2 == b + 1 and c(2*m, s) + 2*j + 1 - a == c(2*m + 1, s) + b + 1
            # case B: tops 2j+2, 2j+1, 2j
            a = j - 5*m + s; b = j - 5*m - 2 + s
            lhs = G(2*j + 2, a + 1) - G(2*j + 1, a) - mono(2*j + 1)*G(2*j, a)
            ok = ok and lhs == (mono(a + 1)*G(2*j, a + 1) if G(2*j, a + 1) != ZERO else ZERO)
            lhs = G(2*j + 2, b) - G(2*j + 1, b) - mono(2*j + 1)*G(2*j, b - 1)
            ok = ok and lhs == (mono(2*j + 2 - b)*G(2*j, b - 2) if G(2*j, b - 2) != ZERO else ZERO)
            # second residual at m-1 against the first at m
            b1 = j - 5*(m - 1) - 2 + s
            ok = ok and b1 - 2 == a + 1 and c(2*m, s) + a + 1 == c(2*m - 1, s) + 2*j + 2 - b1
report("the residual identities of the proof (cases A, B; s = 0, 1), j <= %d" % J, ok)

print("4. Theorem 118 and Cauchy's summation, to Q^%d" % ORD)
ctx.cap = ORD + 1
def ser(d):
    co = [0]*(ORD + 1)
    for ex, cf in d.items():
        if 0 <= ex <= ORD: co[ex] += cf
    return fmpz_series(co)
one = ser({0: 1})
sp = [one]
while len(sp) <= 2*int(ORD**0.5) + 40: sp.append(sp[-1]*(one - ser({len(sp): 1})))
isp = {}
def ip(n):
    if n not in isp: isp[n] = one/sp[n]
    return isp[n]
E = ser({n*(3*n - 1)//2: (-1)**(n % 2) for n in range(-60, 61)})
def T(a):
    d = {}
    for n in range(-20, 21):
        d[15*n*n + (5 - 3*a)*n] = d.get(15*n*n + (5 - 3*a)*n, 0) + 1
        d[15*n*n + (5 + 3*a)*n + a] = d.get(15*n*n + (5 + 3*a)*n + a, 0) - 1
    return ser(d)
def z(i, j):
    tot = ser({}); n = 0
    while n*n + (i + j)*n <= ORD:
        tot = tot + ser({n*n + (i + j)*n: 1})*ip(2*n + j); n += 1
    return tot
eq = lambda x, y: list(x.coeffs()) == list(y.coeffs())
for a, (i, j) in ((2, (0, 0)), (3, (0, 1)), (1, (1, 0)), (4, (1, 1))):
    report("(Q)_inf z_%d%d = T_%d" % (i, j, a), eq(E*z(i, j), T(a)))
okc = True
for N in range(0, 13):
    tot = ser({}); n = 0
    while n*(n + N) <= ORD:
        tot = tot + ser({n*(n + N): 1})*ip(n)*ip(n + N); n += 1
    okc = okc and eq(E*tot, one)
report("Cauchy: sum_n Q^{n(n+N)}/((Q)_n (Q)_{n+N}) = 1/(Q)_inf, N <= 12", okc)
print("all hold" if ok_all else "FAILURE")
