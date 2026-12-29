#!/usr/bin/env python3
"""Exact checks for 'A two-variable family containing the fifth-order mock
theta functions, III: the other side of the real axis'.

Standard library only; run without arguments (a few seconds).

Part A.  The finite identities (4.1), (4.3), (4.4), the last statement of
         Lemma 4.4, and (8.2), in the ring Z[zeta], zeta = exp(2 pi i/240),
         realised as Z[X]/(Phi_240(X)); every identity is cleared of
         denominators and of the square roots in denominators, and the
         difference of the two sides is reduced to 0.
Part B.  Power series with integer coefficients, to the order q^N (N = 400):
         the two series of Remark 9.2 (c) against 2 - A(q) and B(q);
         the first terms of A and B (Section 2.2);
         the identity (13.1) of Remark 13.4 (which the paper does not prove).
"""
import sys

# ---------------------------------------------------------------- Part A
M = 240


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def polydiv_exact(a, b):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c, rem = divmod(a[i + len(b) - 1], b[-1])
        assert rem == 0
        q[i] = c
        for j, y in enumerate(b):
            a[i + j] -= c * y
    assert not any(a)
    return q


def cyclotomic(n):
    # Phi_n = (X^n - 1) / prod_{d | n, d < n} Phi_d
    cache = {}
    for d in sorted(k for k in range(1, n + 1) if n % k == 0):
        p = [-1] + [0] * (d - 1) + [1]
        for e in sorted(cache):
            if d % e == 0:
                p = polydiv_exact(p, cache[e])
        cache[d] = p
    return cache[n]


PHI = cyclotomic(M)
DEG = len(PHI) - 1
assert DEG == 64 and PHI[-1] == 1


def reduce_(v):
    """v: dict exponent -> integer coefficient; returns the residue mod Phi_240."""
    a = [0] * M
    for e, c in v.items():
        a[e % M] += c
    for i in range(M - 1, DEG - 1, -1):
        c = a[i]
        if c:
            for j in range(DEG + 1):
                a[i - DEG + j] -= c * PHI[j]
    return a[:DEG]


class Z:
    """element of Z[zeta] as a sparse polynomial in zeta"""

    def __init__(self, d=None):
        self.d = {e % M: c for e, c in (d or {}).items() if c}

    def __add__(self, o):
        o = o if isinstance(o, Z) else Z({0: o})
        r = dict(self.d)
        for e, c in o.d.items():
            r[e] = r.get(e, 0) + c
        return Z(r)

    __radd__ = __add__

    def __neg__(self):
        return Z({e: -c for e, c in self.d.items()})

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Z) else Z({0: o})))

    def __mul__(self, o):
        o = o if isinstance(o, Z) else Z({0: o})
        r = {}
        for e, c in self.d.items():
            for f, g in o.d.items():
                k = (e + f) % M
                r[k] = r.get(k, 0) + c * g
        return Z(r)

    __rmul__ = __mul__

    def is_zero(self):
        return not any(reduce_(self.d))


def zeta(k):
    return Z({k: 1})


I_ = zeta(60)
SQRT5 = zeta(48) - zeta(96) - zeta(144) + zeta(192)
SQRT3 = zeta(20) + zeta(-20)
SQRT2 = zeta(30) + zeta(-30)
assert (SQRT5 * SQRT5 - 5).is_zero() and (SQRT3 * SQRT3 - 3).is_zero()
assert (SQRT2 * SQRT2 - 2).is_zero() and (I_ * I_ + 1).is_zero()
# S' = i sqrt5 * S, with 2 i sin(pi/5) = zeta^24 - zeta^-24, 2 i sin(2pi/5) = zeta^48 - zeta^-48
TS1 = zeta(24) - zeta(-24)
TS2 = zeta(48) - zeta(-48)
SP = [[TS2, TS1], [TS1, -TS2]]


def matvec(A, v):
    return [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]]


def chi_A(n):
    return {1: 1, 11: 1, 19: 1, 29: 1, 31: -1, 41: -1, 49: -1, 59: -1}.get(n % 60, 0)


def chi_B(n):
    return {7: 1, 13: 1, 17: 1, 23: 1, 37: -1, 43: -1, 47: -1, 53: -1}.get(n % 60, 0)


def chi_1(n):
    n %= 120
    if n > 60:
        return -chi_1(120 - n)
    return {1: 1, 59: 1, 11: -1, 19: -1, 29: -1, 31: -1, 41: -1, 49: -1}.get(n, 0)


def chi_7(n):
    n %= 120
    if n > 60:
        return -chi_7(120 - n)
    return {7: 1, 17: 1, 23: 1, 37: 1, 43: 1, 53: 1, 13: -1, 47: -1}.get(n, 0)


def chihat(n):
    return [chi_1(n), -chi_7(n)]


def chiAB(n):
    return [chi_A(n), -chi_B(n)]


results = []


def report(name, ok):
    results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name)


# the characters of Section 2.2
ok = all(chi_1(n) == -chi_1(-n) and chi_7(n) == -chi_7(-n) and chi_A(n) == -chi_A(-n)
         and chi_B(n) == -chi_B(-n) for n in range(240))
ok = ok and all((chi_A(n) == 0 or (n * n - 1) % 120 == 0) and (chi_B(n) == 0 or (n * n - 49) % 120 == 0)
                for n in range(240))
ok = ok and all(chi_1(n) == chi_A(n) * (-1) ** ((n * n - 1) // 120) for n in range(240) if chi_A(n))
ok = ok and all(chi_7(n) == chi_B(n) * (-1) ** ((n * n - 49) // 120) for n in range(240) if chi_B(n))
ok = ok and all((chi_1(n) != 0) == (chi_A(n) != 0) and (chi_7(n) != 0) == (chi_B(n) != 0) for n in range(240))
report('Section 2.2: the characters are odd; chi_1, chi_7 are the twists of chi_A, chi_B', ok)

# S^2 = 1 and J0 S = -S J0, in the form S'^2 = -5, J0 S' + S' J0 = 0
S2 = [[SP[0][0] * SP[0][0] + SP[0][1] * SP[1][0], SP[0][0] * SP[0][1] + SP[0][1] * SP[1][1]],
      [SP[1][0] * SP[0][0] + SP[1][1] * SP[1][0], SP[1][0] * SP[0][1] + SP[1][1] * SP[1][1]]]
ok = (S2[0][0] + 5).is_zero() and (S2[1][1] + 5).is_zero() and S2[0][1].is_zero() and S2[1][0].is_zero()
# J0 = [[0,-1],[1,0]]: J0 S' = [[-S'10, -S'11],[S'00, S'01]], S' J0 = [[S'01, -S'00],[S'11, -S'10]]
ok = ok and (-SP[1][0] + SP[0][1]).is_zero() and (-SP[1][1] - SP[0][0]).is_zero()
report('S^2 = 1 and J0 S = -S J0 (Sections 2.1, 8)', ok)

# (4.1): (-i/sqrt120) sum_a chihat(a) zeta^(2ma) = -S chihat(m).
# times i sqrt5 sqrt120:  sqrt5 * sum + 2 sqrt2 sqrt3 sqrt5 * S' chihat(m) = 0
ok = True
for m in range(120):
    sums = [Z(), Z()]
    for a in range(120):
        c = chihat(a)
        for k in (0, 1):
            if c[k]:
                sums[k] = sums[k] + c[k] * zeta(2 * m * a)
    rhs = matvec(SP, [Z({0: c}) for c in chihat(m)])
    for k in (0, 1):
        ok = ok and (SQRT5 * sums[k] + 2 * SQRT2 * SQRT3 * SQRT5 * rhs[k]).is_zero()
report('(4.1): the finite Fourier transform of chihat is -S chihat, all m mod 120', ok)

# (4.3), (4.4).  2 v(n) = (eps4 + eps1, eps7 + eps2) * 2, 2 cos(pi k n/15) = zeta^(8kn) + zeta^(-8kn)
D = [zeta(-44), zeta(4)]
D1 = [zeta(1), zeta(49)]


def two_v(n):
    if n % 2 == 0:
        return [Z(), Z()]
    sg = (-1) ** ((n - 1) // 2)
    e = lambda k: sg * (zeta(8 * k * n) + zeta(-8 * k * n))
    return [e(4) + e(1), e(7) + e(2)]


okA = okB = okC = True
for n in range(240):
    v2 = two_v(n)
    ch = chihat(n)
    # (4.3) times 2 (i sqrt5)^2 = -10:  S' D1 S' D (2v) zeta^(n^2) + 5 sqrt3 sqrt5 zeta^(-30) chihat = 0
    w = [D[0] * v2[0], D[1] * v2[1]]
    w = matvec(SP, w)
    w = [D1[0] * w[0], D1[1] * w[1]]
    w = matvec(SP, w)
    for k in (0, 1):
        okA = okA and (w[k] * zeta(n * n) + 5 * SQRT3 * SQRT5 * zeta(-30) * ch[k]).is_zero()
    # (4.4) times 2 i sqrt5:  D1 S' (2v) zeta^(-n^2) - 5 i sqrt3 chihat = 0
    w = matvec(SP, v2)
    w = [D1[0] * w[0], D1[1] * w[1]]
    for k in (0, 1):
        okB = okB and (w[k] * zeta(-n * n) - 5 * I_ * SQRT3 * ch[k]).is_zero()
    # D1^{-1} zeta^(n^2) chihat(n) = chiAB(n)
    ab = chiAB(n)
    okC = okC and (zeta(n * n - 1) * ch[0] - ab[0]).is_zero() and (zeta(n * n - 49) * ch[1] - ab[1]).is_zero()
report('(4.3): S D1 S D v(n) e^{pi i n^2/120} = (sqrt15/2) e^{-pi i/4} chihat(n), all n mod 240', okA)
report('(4.4): D1 S v(n) e^{-pi i n^2/120} = (sqrt15/2) chihat(n), all n mod 240', okB)
report('Lemma 4.4, last statement: D1^{-1} e^{pi i n^2/120} chihat(n) = chiAB(n), all n mod 240', okC)

# (8.2): (-i/sqrt60) sum_{a mod 60} chiAB(a) zeta^(4ma) = S J0 chiAB(m).
# times i sqrt5 sqrt60:  sqrt5 * sum - 2 sqrt3 sqrt5 * S' J0 chiAB(m) = 0
ok = True
for m in range(60):
    sums = [Z(), Z()]
    for a in range(60):
        c = chiAB(a)
        for k in (0, 1):
            if c[k]:
                sums[k] = sums[k] + c[k] * zeta(4 * m * a)
    c = chiAB(m)
    j0c = [Z({0: -c[1]}), Z({0: c[0]})]
    rhs = matvec(SP, j0c)
    for k in (0, 1):
        ok = ok and (SQRT5 * sums[k] - 2 * SQRT3 * SQRT5 * rhs[k]).is_zero()
report('(8.2): the finite Fourier transform of chiAB mod 60 is S J0 chiAB, all m mod 60', ok)

# ---------------------------------------------------------------- Part B
N = 400


def smul(a, b):
    r = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                y = b[j]
                if y:
                    r[i + j] += x * y
    return r


def sinv(a):
    assert a[0] == 1
    r = [0] * N
    r[0] = 1
    for n in range(1, N):
        r[n] = -sum(a[k] * r[n - k] for k in range(1, n + 1))
    return r


def one_minus(e):
    r = [0] * N
    r[0] = 1
    if e < N:
        r[e] -= 1
    return r


def monomial(e, c=1):
    r = [0] * N
    if e < N:
        r[e] = c
    return r


def poch(start, step, count):
    """prod_{i<count} (1 - q^(start + i step))"""
    r = monomial(0)
    for i in range(count):
        e = start + i * step
        if e >= N:
            break
        r = smul(r, one_minus(e))
    return r


A = [0] * N
B = [0] * N
for n in range(1, 2 * int((120 * N) ** 0.5) + 60):
    if chi_A(n) and (n * n - 1) // 120 < N:
        A[(n * n - 1) // 120] += chi_A(n)
    if chi_B(n) and (n * n - 49) // 120 < N:
        B[(n * n - 49) // 120] += chi_B(n)
report('Section 2.2: A = 1 + q + q^3 + q^7 - q^8 - ..., B = 1 + q + q^2 + q^4 - q^11 - ...',
       A[:9] == [1, 1, 0, 1, 0, 0, 0, 1, -1] and B[:12] == [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1])

# Remark 9.2 (c): sum (-1)^n q^{n(3n-1)/2}/(q^{n+1};q)_n = 2 - A,  sum (-1)^n q^{3n(n+1)/2}/(q^{n+1};q)_{n+1} = B
s0 = [0] * N
s1 = [0] * N
n = 0
while n * (3 * n - 1) // 2 < N:
    t0 = smul(monomial(n * (3 * n - 1) // 2, (-1) ** n), sinv(poch(n + 1, 1, n)))
    s0 = [x + y for x, y in zip(s0, t0)]
    if 3 * n * (n + 1) // 2 < N:
        t1 = smul(monomial(3 * n * (n + 1) // 2, (-1) ** n), sinv(poch(n + 1, 1, n + 1)))
        s1 = [x + y for x, y in zip(s1, t1)]
    n += 1
two_minus_A = [-x for x in A]
two_minus_A[0] += 2
report('Remark 9.2 (c): the two series are 2 - A(q) and B(q), to q^%d' % N, s0 == two_minus_A and s1 == B)

# (13.1): sum_k q^{2k^2+2k}/((q^2;q^2)_k (1 - q^{2k+1})) = (1/2) [H(q^2) A(q) + G(q^2) B(q)]
lhs = [0] * N
k = 0
while 2 * k * k + 2 * k < N:
    den = smul(poch(2, 2, k), one_minus(2 * k + 1))
    t = smul(monomial(2 * k * k + 2 * k), sinv(den))
    lhs = [x + y for x, y in zip(lhs, t)]
    k += 1
G2 = [0] * N
H2 = [0] * N
k = 0
while 2 * k * k < N:
    inv = sinv(poch(2, 2, k))
    G2 = [x + y for x, y in zip(G2, smul(monomial(2 * k * k), inv))]
    if 2 * k * k + 2 * k < N:
        H2 = [x + y for x, y in zip(H2, smul(monomial(2 * k * k + 2 * k), inv))]
    k += 1
rhs2 = [x + y for x, y in zip(smul(H2, A), smul(G2, B))]
report('(13.1) (not proved in the paper): 2 * left side = H(q^2) A(q) + G(q^2) B(q), to q^%d' % N,
       [2 * x for x in lhs] == rhs2 and lhs[:7] == [1, 1, 1, 1, 2, 1, 2])

print('%d checks, %d passed' % (len(results), sum(results)))
sys.exit(0 if all(results) else 1)
