#!/usr/bin/env python3
"""Addendum v158: three loose ends (Lemmas P153, P154, Theorem 152, Corollary 31).

1. Lemma P153: Theta''(z) R(z) = (Q)_inf^3 as formal series, with Theta'' = sum_c (-1)^c Q^(c(c+1)/2) w^c, w = z^2,
   R = sum_m r_m w^m, r_(-m) = h(m) = sum_{n>=0} (-1)^n Q^(n(n+1)/2 + n m) (m >= 0), r_m = h(-m) = -sum_{n>=1} (-1)^n Q^(n(n-1)/2 + n m) (m >= 1).
   The relation Q^m r_m + Q r_(m-1) = Q^m, the product coefficient by coefficient, and the constant term against Jacobi's series.
2. Lemma P154: the telescoping identity t_i(n) + Q^(3i+3) t_(i+1)(n) = G(n+1) - G(n) (rational functions of Q), the sums sigma_i,
   and the weights w_i = (-1)^i Q^(i(i+1)/2) sigma_i = Q^(-i(i+1)) (P_i/(Q)_inf - 1); the partial fractions of 1/((sz)_(n+1)(s/z)_(n+1)).
3. Theorem 152: the kernel calX_(1,rho) for k = 2 and k = 3 in closed form: the products Theta'' * candidate = N coefficient by coefficient,
   and the candidates against the kernel coefficients computed by the division of v156.
Exact arithmetic (python-flint).  Argument: [ORD]  (default 120).
"""
import sys, time
from fractions import Fraction as Fr
from flint import fmpz_poly as Z, fmpq_poly as QQ
T0 = time.time()
ORD = int(sys.argv[1]) if len(sys.argv) > 1 else 120
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-132s %s" % (name, "ok" if cond else "FAIL"))
def mul(a, c, n=None):
    n = n or ORD
    r = (Z(a) * Z(c)).coeffs()[:n]
    return [int(v) for v in r] + [0] * (n - len(r))
def div1(a, i):
    out = a[:]
    for j in range(i, len(out)):
        out[j] += out[j - i]
    return out
def mul1(a, i):
    out = a[:]
    for j in range(len(out) - 1, i - 1, -1):
        out[j] -= out[j - i]
    return out
def poch_inf(n):
    out = [1] + [0] * (n - 1)
    for i in range(1, n):
        out = mul1(out, i)
    return out
def inv_poch(m, n):
    out = [1] + [0] * (n - 1)
    for i in range(1, min(m, n - 1) + 1):
        out = div1(out, i)
    return out
PINF = poch_inf(ORD)

# ---------------------------------------------------------------- 1. Lemma P153
def h(m, n_=ORD):
    out = [0] * n_
    if m >= 0:
        n = 0
        while n * (n + 1) // 2 + n * m < n_:
            out[n * (n + 1) // 2 + n * m] += (-1) ** (n % 2)
            n += 1
    else:
        n = 1
        while n * (n - 1) // 2 + n * (-m) < n_:
            out[n * (n - 1) // 2 + n * (-m)] -= (-1) ** (n % 2)
            n += 1
    return out
def r(m):
    return h(-m)
ok = True
for m in range(-30, 31):
    # Q^m r_m + Q r_(m-1) = Q^m, multiplied by Q^30 to keep the exponents non-negative
    sh = 30
    lhs = [0] * (ORD + 62)
    for e, v in enumerate(r(m)):
        if v:
            lhs[e + m + sh] += v
    for e, v in enumerate(r(m - 1)):
        if v:
            lhs[e + 1 + sh] += v
    rhs = [0] * (ORD + 62)
    rhs[m + sh] = 1
    ok = ok and lhs[:ORD - 2] == rhs[:ORD - 2]
check("1. Lemma P153: Q^m r_m + Q r_(m-1) = Q^m for |m| <= 30, below Q^%d" % (ORD - 32), ok)
ok = True
P3 = mul(mul(PINF, PINF), PINF)
for N in range(-12, 13):
    tot = [0] * ORD
    c = -int((2 * ORD) ** 0.5) - 3
    while c <= int((2 * ORD) ** 0.5) + 3:
        e = c * (c + 1) // 2
        if e < ORD:
            for q, v in enumerate(r(N - c)):
                if v and q + e < ORD:
                    tot[q + e] += (-1) ** (c % 2) * v
        c += 1
    ok = ok and tot == (P3 if N == 0 else [0] * ORD)
check("   the coefficient of w^N in Theta'' R is (Q)_inf^3 for N = 0 and 0 otherwise, |N| <= 12, below Q^%d" % ORD, ok)
jac = [0] * ORD
n = 0
while n * (n + 1) // 2 < ORD:
    jac[n * (n + 1) // 2] += (-1) ** (n % 2) * (2 * n + 1)
    n += 1
check("   Jacobi: (Q)_inf^3 = sum_{n>=0} (-1)^n (2n+1) Q^(n(n+1)/2), below Q^%d" % ORD, P3 == jac)

# ---------------------------------------------------------------- 2. Lemma P154
x = QQ([0, 1])
def poch(n):
    out = QQ([1])
    for i in range(1, n + 1):
        out = out * (1 - x ** i)
    return out
def frac(num, den):
    """a rational function as a pair, reduced by cross-multiplication when compared"""
    return (num, den)
def feq(a, c):
    return a[0] * c[1] == c[0] * a[1]
def fadd(a, c, sg=1):
    return (a[0] * c[1] + sg * c[0] * a[1], a[1] * c[1])
def t(i, n):
    if n < i:
        return (QQ([0]), QQ([1]))
    return (poch(n) * x ** (n + 1), poch(n - i) * poch(n + i + 1))
def G(i, n):
    if n - i - 1 < 0:
        return (QQ([0]), QQ([1]))
    return (poch(n) * x ** (i + 1) * (1 + x ** (i + 1)), poch(n - i - 1) * poch(n + i + 1))
ok = True
for i in range(0, 7):
    for n in range(i, i + 12):
        ti1 = t(i + 1, n)
        lhs = fadd(t(i, n), (x ** (3 * i + 3) * ti1[0], ti1[1]))
        rhs = fadd(G(i, n + 1), G(i, n), -1)
        ok = ok and feq(lhs, rhs)
check("2. Lemma P154: t_i(n) + Q^(3i+3) t_(i+1)(n) = G_i(n+1) - G_i(n), 0 <= i <= 6, i <= n < i+12, as rational functions of Q", ok)
def sigma(i, n_):
    out = [0] * n_
    for m in range(0, n_):
        e = m + i + 1
        if e >= n_:
            break
        # (Q)_(m+i) Q^(m+i+1)/((Q)_m (Q)_(m+2i+1))
        num = [1] + [0] * (n_ - 1)
        for j in range(m + 1, m + i + 1):
            num = mul1(num, j)
        tt = mul(num, inv_poch(m + 2 * i + 1, n_), n_)
        out = [u + v for u, v in zip(out, ([0] * e + tt)[:n_])]
    return out
ok = True
BIG = ORD + 200
PB = poch_inf(BIG)
PBI = [1] + [0] * (BIG - 1)
for j in range(1, BIG):
    PBI = div1(PBI, j)
WS = []
for i in range(0, 8):
    sg = sigma(i, BIG)
    pent = [0] * BIG
    for m in range(-i, i + 1):
        e = m * (3 * m - 1) // 2
        if e < BIG:
            pent[e] += (-1) ** (m % 2)
    tt = mul(pent, PBI, BIG)
    tt[0] -= 1                                               # P_i/(Q)_inf - 1
    sh = 3 * i * (i + 1) // 2
    assert all(v == 0 for v in tt[:sh])
    cand = [(-1) ** (i % 2) * v for v in tt[sh:sh + ORD]]   # (-1)^i Q^(-3i(i+1)/2) (P_i/(Q)_inf - 1)
    ok = ok and cand == sg[:ORD]
    WS.append([(-1) ** (i % 2) * v for v in ([0] * (i * (i + 1) // 2) + sg)[:ORD]])
check("   sigma_i = (-1)^i Q^(-3i(i+1)/2) (P_i/(Q)_inf - 1), from the definition of sigma_i, i <= 7, below Q^%d" % ORD, ok)
# partial fractions: coefficient of z^N in 1/((sz)_(n+1)(s/z)_(n+1)) is s^|N| sum_j [n+|N|+j; n][n+j; n] Q^j = s^|N| sum_i A_(n,i) Q^(i|N|)
xz = Z([0, 1])
QPZ = [Z([1])]
for j in range(1, 60):
    QPZ.append(QPZ[-1] * (1 - xz ** j))
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QPZ[A] // (QPZ[B] * QPZ[A - B])
ok = True
M = 40
for n in range(0, 5):
    for N in range(0, 6):
        direct = [0] * M
        for j in range(0, M):
            c = [int(v) for v in (gb(n + N + j, n) * gb(n + j, n) * xz ** j).coeffs()[:M]]
            direct = [u + v for u, v in zip(direct, c + [0] * (M - len(c)))]
        pf = [0] * M
        for i in range(0, n + 1):
            a = [0] * M
            e = i * (i + 1) // 2 + i * N
            if e < M:
                a[e] = (-1) ** (i % 2)
            a = mul(mul(a, inv_poch(n - i, M), M), inv_poch(n + i + 1, M), M)
            pf = [u + v for u, v in zip(pf, a)]
        ok = ok and direct == pf
check("   the partial fractions: sum_j [n+N+j; n][n+j; n] Q^j = sum_{i<=n} A_(n,i) Q^(iN), n <= 4, N <= 5, below Q^%d" % M, ok)

# ---------------------------------------------------------------- 3. Theorem 152
def Ncoef(k, rho, n):
    out = {}
    J = int(((n + 60) / (k + 1)) ** 0.5) + 3
    for j in range(-J, J + 1):
        e = (k + 1) * j * j - rho * j
        for d, c in ((rho - 1 - 2 * (k + 1) * j, 1), (-rho - 1 + 2 * (k + 1) * j, -1)):
            out.setdefault(d, {})
            out[d][e] = out[d].get(e, 0) + c
    return out, J
def kernel(k, rho, D, n):
    N, J = Ncoef(k, rho, n)
    BIGD = 2 * (k + 1) * J + rho + 3
    acc = {0: [0] * n, 1: [0] * n}
    N1 = {}
    for d in range(BIGD, -BIGD - 1, -1):
        lst = [0] * n
        for e, c in N.get(d, {}).items():
            if 0 <= e < n:
                lst[e] += c
        acc[d % 2] = [u + v for u, v in zip(acc[d % 2], lst)]
        N1[d] = acc[d % 2][:]
    pinv = inv_poch(n, n)
    lam = {}
    for m in range(0, n):
        out = [0] * n
        bb = 0
        while m + 2 * bb < n:
            tt = mul(inv_poch(m + bb, n), inv_poch(bb, n), n)
            e = m + 2 * bb
            out = [u + v for u, v in zip(out, ([0] * e + tt)[:n])]
            bb += 1
        lam[m] = mul(out, pinv, n)
    X = {}
    for d in range(-D, D + 1):
        tot = [0] * n
        for m in range(-n + 1, n):
            e = d - 2 * m
            if abs(e) <= BIGD and any(N1[e]):
                tot = [u + v for u, v in zip(tot, mul(lam[abs(m)], N1[e], n))]
        X[d] = tot
    return X
n3 = min(ORD, 80)
P80 = poch_inf(n3)
I80 = inv_poch(n3, n3)
# the products (-s; Q)_inf and (s; Q)_inf as series in s, their even and odd parts as series in Q
S2 = 2 * n3 + 2
plus = [1] + [0] * (S2 - 1)
e = 1
while e < S2:
    for j in range(S2 - 1, e - 1, -1):
        plus[j] += plus[j - e]
    e += 2
even = [plus[2 * j] for j in range(n3)]                      # ((-s)_inf + (s)_inf)/2
oddp = [plus[2 * j + 1] for j in range(n3)]                  # ((-s)_inf - (s)_inf)/(2s)
mq = [1] + [0] * (n3 - 1)                                    # (-Q; Q)_inf
for e in range(1, n3):
    for j in range(n3 - 1, e - 1, -1):
        mq[j] += mq[j - e]
cand = {}
# k = 2: xi_(rho-1+2n) = Q^(n^2 + (rho-1) n)/(Q)_inf
for rho in (1, 2):
    cand[(2, rho)] = {rho - 1 + 2 * n: ([0] * (n * n + (rho - 1) * n) + I80)[:n3] for n in range(-8, 9)}
# k = 3: xi_(d0+4n) = Q^(2n^2 + d0 n) xi_d0
def spread(base):
    out = {}
    for d0, v in base.items():
        for n in range(-6, 7):
            w = 2 * n * n + d0 * n
            if w >= 0:
                out[d0 + 4 * n] = ([0] * w + v)[:n3]
            else:                                           # d0 = 3, n = -1: xi_(-1) = Q^-1 xi_3
                assert all(c == 0 for c in v[:-w])
                out[d0 + 4 * n] = v[-w:] + [0] * (-w)
    return out
cand[(3, 1)] = spread({0: mul(even, I80, n3), 2: mul([0] + oddp[:-1], I80, n3)})       # xi_0 = chi_(1,1)/(Q)_inf, xi_2 = Q chi_(1,3)/(Q)_inf
cand[(3, 2)] = spread({1: mul(mq, I80, n3), 3: mul([0] + mq[:-1], I80, n3)})           # xi_1 = (-Q)_inf/(Q)_inf, xi_3 = Q xi_1
cand[(3, 3)] = spread({0: mul(oddp, I80, n3), 2: mul(even, I80, n3)})                  # xi_0 = chi_(1,3)/(Q)_inf, xi_2 = chi_(1,1)/(Q)_inf
ok1, ok2, cases = True, True, 0
for (k, rho), C in cand.items():
    X = kernel(k, rho, 12, n3)
    N, J = Ncoef(k, rho, n3)
    for d in range(-12, 13):
        if d in C:
            ok1 = ok1 and C[d][:n3 - 2] == X[d][:n3 - 2]
            cases += 1
        else:
            ok1 = ok1 and not any(X[d])
    for d in range(-10, 11):                                # Theta'' * candidate = N, coefficient of z^d
        tot = [0] * n3
        c = -14
        while c <= 14:
            e = c * (c + 1) // 2
            dd = d - 2 * c
            if e < n3 and dd in C:
                tot = [u + (-1) ** (c % 2) * v for u, v in zip(tot, ([0] * e + C[dd])[:n3])]
            c += 1
        want = [0] * n3
        for e, v in N.get(d, {}).items():
            if e < n3:
                want[e] += v
        lim = n3 - 30                                       # the candidates are listed for |d| <= 24 only
        ok2 = ok2 and tot[:lim] == want[:lim]
check("3. Theorem 152: the closed forms for k = 2 (rho = 1, 2) and k = 3 (rho = 1, 2, 3) against the kernel from the division of v156, |d| <= 12 (%d nonzero coefficients), below Q^%d" % (cases, n3 - 2), ok1)
check("   Theta'' * (closed form) = N, coefficient of z^d for |d| <= 10, below Q^%d" % (n3 - 30), ok2)

# the products against the characters of M(3,4) in the form of Rocha-Caridi: chi_(r,s) (Q)_inf = sum_n (Q^(n(12n+4r-3s)) - Q^((3n+r)(4n+s)))
def rocha(rr, ss):
    out = [0] * n3
    for n in range(-12, 13):
        for e, c in ((n * (12 * n + 4 * rr - 3 * ss), 1), ((3 * n + rr) * (4 * n + ss), -1)):
            if 0 <= e < n3:
                out[e] += c
    return out
check("   chi_+ = ((-s)_inf + (s)_inf)/2, chi_- = ((-s)_inf - (s)_inf)/(2s) and (-Q)_inf are the characters chi_(1,1), chi_(1,3), chi_(1,2) of M(3,4) without their powers of Q, below Q^%d" % n3,
      mul(even, P80, n3) == rocha(1, 1) and mul(oddp, P80, n3) == rocha(1, 3) and mul(mq, P80, n3) == rocha(1, 2))

print("\nall checks passed: %s   [%.0f s]" % (OK, time.time() - T0))
sys.exit(0 if OK else 1)
