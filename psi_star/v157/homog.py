#!/usr/bin/env python3
"""Addendum v157: the homogeneous parts of the row sums for every k (Theorem 151; Observation M31 of v145).

a_kappa, b_kappa: the solutions of x_(kappa+2) = Q^(kappa+2) x_kappa + Q x_(kappa+1) with (a_0, a_1) = (1, 0), (b_0, b_1) = (0, 1).
calA(z) = sum_j Q^(10j^2+2j) (z^(-10j) - z^(-10j-2)) + s^3 sum_j Q^(10j^2+8j) (z^(-10j-3) - z^(-10j-5)),
calB(z) = sum_j Q^(10j^2+6j) (z^(-10j-2) - z^(-10j-4)) + s^-1 sum_j Q^(10j^2+4j) (z^(-10j-1) - z^(-10j-3));
alpha(d), beta(d): the coefficients of z^(-d) in calA, calB.
N_(r,rho)[x] = sum_kappa s^(-kappa) Y_kappa(r,rho) x_kappa/(Q)_kappa;  xi_d: the coefficients of calX_(1,rho) (v156).

1. Lemma P151: a_kappa = s^kappa CT[calA H_kappa], b_kappa = s^kappa CT[calB H_kappa]  (Lemma P82 of v104 in this form), as polynomials.
2. Theorem 151 (i): N_(r,rho)[a] = sum_d xi^(r,rho)_d alpha(d) and the same for b; the left side from the definition, with the cut in kappa
   chosen by Corollary 30 (d) of v156.
3. Theorem 151 (ii): the decomposition N_(r,rho)[a] = sum_(d0 mod 2(k-1)) xi_d0 * (theta series), k >= 2.
4. Observation M38: the size of the coefficients of (Q)_inf^p xi_d0, p = 0, 1, 2, 3.
5. The size of the coefficients of (Q)_inf^2 N_(r,rho)[x] and (Q)_inf^3 N_(r,rho)[x].
6. Lemma P152: (Q)_inf^3 xi_d as a double sum of Hecke type.
Exact arithmetic (python-flint).  Arguments: [KMAX] [ORD]  (default 5 40).
"""
import sys, time
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 40
XORD = ORD + 30                                             # the kernel coefficients are computed below Q^XORD
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-132s %s" % (name, "ok" if cond else "FAIL"))
x = Z([0, 1])
def mul(a, c, n):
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
def inv_poch(m, n):
    out = [1] + [0] * (n - 1)
    for i in range(1, min(m, n - 1) + 1):
        out = div1(out, i)
    return out
def order(lst):
    for e, v in enumerate(lst):
        if v:
            return e
    return None
QP = [Z([1])]
for j in range(1, 140):
    QP.append(QP[-1] * (1 - x ** j))
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QP[A] // (QP[B] * QP[A - B])

# ---------------------------------------------------------------- alpha, beta: (sign, twice the exponent of Q) or None
def alpha(d):
    m = d % 10
    if m == 0:
        j = d // 10; return (1, 2 * (10 * j * j + 2 * j))
    if m == 2:
        j = (d - 2) // 10; return (-1, 2 * (10 * j * j + 2 * j))
    if m == 3:
        j = (d - 3) // 10; return (1, 2 * (10 * j * j + 8 * j) + 3)
    if m == 5:
        j = (d - 5) // 10; return (-1, 2 * (10 * j * j + 8 * j) + 3)
    return None
def beta(d):
    m = d % 10
    if m == 2:
        j = (d - 2) // 10; return (1, 2 * (10 * j * j + 6 * j))
    if m == 4:
        j = (d - 4) // 10; return (-1, 2 * (10 * j * j + 6 * j))
    if m == 1:
        j = (d - 1) // 10; return (1, 2 * (10 * j * j + 4 * j) - 1)
    if m == 3:
        j = (d - 3) // 10; return (-1, 2 * (10 * j * j + 4 * j) - 1)
    return None

# ---------------------------------------------------------------- 1. Lemma P151
KAPMAX = 60
a = [Z([1]), Z([0])]
b = [Z([0]), Z([1])]
for kap in range(0, KAPMAX):
    a.append(x ** (kap + 2) * a[kap] + x * a[kap + 1])
    b.append(x ** (kap + 2) * b[kap] + x * b[kap + 1])
ok = True
for kap in range(0, KAPMAX + 1):
    for seq, fn in ((a, alpha), (b, beta)):
        tot = {}                                            # twice the exponent of Q -> polynomial
        for m in range(kap + 1):
            d = kap - 2 * m                                 # CT[z^(-d) H_kappa] = [kappa; m]
            t = fn(d)
            if t:
                tot[t[1]] = tot.get(t[1], Z([0])) + t[0] * gb(kap, m)
        res = Z([0])
        for e2, p in tot.items():
            e = e2 + kap                                    # times s^kappa
            assert e % 2 == 0 and e >= 0
            res = res + x ** (e // 2) * p
        ok = ok and res == seq[kap]
check("1. Lemma P151: a_kappa = s^kappa CT[calA H_kappa] and b_kappa = s^kappa CT[calB H_kappa], kappa <= %d, as polynomials" % KAPMAX, ok)

# ---------------------------------------------------------------- the kernel coefficients xi_d (as in psi_star/v156/theta.py)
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
    """xi_d for |d| <= D below Q^n: calX = Lambda * N', N' = N/(1 - z^-2), Lambda = 1/((Q)_inf (Q z^2)_inf (Q z^-2)_inf)"""
    N, J = Ncoef(k, rho, n)
    BIG = 2 * (k + 1) * J + rho + 3
    acc = {0: [0] * n, 1: [0] * n}
    N1 = {}
    for d in range(BIG, -BIG - 1, -1):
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
            t = mul(inv_poch(m + bb, n), inv_poch(bb, n), n)
            e = m + 2 * bb
            out = [u + v for u, v in zip(out, ([0] * e + t)[:n])]
            bb += 1
        lam[m] = mul(out, pinv, n)
    X = {}
    for d in range(-D, D + 1):
        tot = [0] * n
        for m in range(-n + 1, n):
            e = d - 2 * m
            if abs(e) <= BIG and any(N1[e]):
                tot = [u + v for u, v in zip(tot, mul(lam[abs(m)], N1[e], n))]
        X[d] = tot
    return X
def Ypol(k, L, r, rho, n):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e, tm, sg in (((k + 1) * j * j - rho * j, L - r + rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, L - r - rho - 2 * (k + 1) * j, -1)):
            if tm % 2 == 0 and e < n:
                out = out + sg * x ** e * gb(L, tm // 2)
    c = [int(v) for v in out.coeffs()[:n]]
    return c + [0] * (n - len(c))
def from_definition(k, r, rho, seq, K):
    """sum_{kappa <= K} s^(-kappa) Y_kappa(r,rho) x_kappa/(Q)_kappa as {twice the exponent: coefficient}, exponents below ORD"""
    tot = {}
    n = ORD + K + 4
    for kap in range(0, K + 1):
        if (kap - r - rho) % 2:
            continue
        xs = [int(v) for v in seq[kap].coeffs()[:n]]
        xs = xs + [0] * (n - len(xs))
        t = mul(Ypol(k, kap, r, rho, n), xs, n)
        for i in range(1, kap + 1):
            t = div1(t, i)
        for e, v in enumerate(t):
            if v and 2 * e - kap < 2 * ORD:
                tot[2 * e - kap] = tot.get(2 * e - kap, 0) + v
    return {e: v for e, v in tot.items() if v}
def from_kernel(k, r, X, fn):
    """sum_d xi^(r,rho)_d fn(d), xi^(r,rho)_d = sum_{i<r} xi_(d-(r-1)+2i)"""
    tot = {}
    D = max(X)
    for d in range(-D + r, D - r + 1):
        t = fn(d)
        if t is None:
            continue
        for i in range(r):
            xd = X[d - (r - 1) + 2 * i]
            for e, v in enumerate(xd):
                if v and 2 * e + t[1] < 2 * ORD:
                    tot[2 * e + t[1]] = tot.get(2 * e + t[1], 0) + t[0] * v
    return {e: v for e, v in tot.items() if v}

# ---------------------------------------------------------------- 2., 3. Theorem 151
ok2, ok3, cases, nonzero = True, True, 0, 0
XI = {}
for k in range(1, KMAX + 1):
    # |d| needed: alpha(d), beta(d) have exponent about d^2/10 - 1; with ord xi >= 0 it suffices that d^2/10 - 2 > ORD
    D = int((10 * (ORD + 3)) ** 0.5) + 2 + k + 2
    for rho in range(1, k + 1):
        X = kernel(k, rho, D, XORD)
        XI[(k, rho)] = X
        if k >= 2:
            C = max(d0 * d0 / (4.0 * (k - 1)) - order(X[d0]) for d0 in range(0, 2 * k - 2) if order(X[d0]) is not None)
        for r in range(1, k + 2):
            if k >= 2:
                # Corollary 30 (d): ord Y_kappa >= (kappa-r+1)^2/(4(k-1)) - C; the factor s^(-kappa) x_kappa has order >= -1/2
                K = r - 1 + int((4 * (k - 1) * (ORD + C + 1)) ** 0.5) + 2
            else:
                K = r + 2
            assert K <= KAPMAX
            for seq, fn in ((a, alpha), (b, beta)):
                lhs = from_definition(k, r, rho, seq, K)
                rhs = from_kernel(k, r, X, fn)
                ok2 = ok2 and lhs == rhs
                cases += 1
                nonzero += 1 if lhs else 0
                if k >= 2:                                  # the decomposition over the residues d0
                    tot = {}
                    for d0 in range(0, 2 * k - 2):
                        base = X[d0]
                        if not any(base):
                            continue
                        n = -D
                        for n in range(-D, D + 1):
                            dd = d0 + 2 * (k - 1) * n
                            w = (k - 1) * n * n + d0 * n   # xi_dd = Q^w xi_d0
                            for i in range(r):
                                t = fn(dd + (r - 1) - 2 * i)
                                if t is None:
                                    continue
                                for e, v in enumerate(base):
                                    ex = 2 * (e + w) + t[1]
                                    if v and ex < 2 * ORD:
                                        tot[ex] = tot.get(ex, 0) + t[0] * v
                    ok3 = ok3 and {e: v for e, v in tot.items() if v} == lhs
    print("   k = %d done   [%.0f s]" % (k, time.time() - T0))
check("2. Theorem 151 (i): N_(r,rho)[a] = sum_d xi^(r,rho)_d alpha(d), N_(r,rho)[b] = sum_d xi^(r,rho)_d beta(d); k <= %d, 1 <= r <= k+1, every rho: %d series (%d nonzero), below Q^%d" % (KMAX, cases, nonzero, ORD), ok2)
check("3. Theorem 151 (ii): the same series as sum over d0 mod 2(k-1) of xi_d0 times a theta series, 2 <= k <= %d" % KMAX, ok3)

# ---------------------------------------------------------------- 4. Observation M38
PINF = [1] + [0] * (XORD - 1)
for i in range(1, XORD):
    PINF = mul1(PINF, i)
print("4. Observation M38: the largest absolute value of a coefficient below Q^%d of xi_d0, (Q)_inf xi_d0, (Q)_inf^2 xi_d0, (Q)_inf^3 xi_d0 (maximum over rho and d0)" % XORD)
okm = True
for k in range(2, KMAX + 1):
    mx = [0, 0, 0, 0]
    for rho in range(1, k + 1):
        for d0 in range(0, k):
            v = XI[(k, rho)][d0]
            if not any(v):
                continue
            for p in range(4):
                mx[p] = max(mx[p], max(abs(c) for c in v))
                v = mul(v, PINF, XORD)
    print("   k = %d: %d, %d, %d, %d" % (k, mx[0], mx[1], mx[2], mx[3]))
    if k == 2:
        okm = okm and mx[1] == 1
    if k <= 5:
        okm = okm and mx[2] == 1
    else:
        okm = okm and mx[2] > 100
    okm = okm and mx[3] <= 4
check("   k = 2: (Q)_inf xi_d0 has coefficients 0, +-1;  k <= 5: (Q)_inf^2 xi_d0 has coefficients 0, +-1;  k >= 6: not;  every k: |coefficients of (Q)_inf^3 xi_d0| <= 4", okm)

# ---------------------------------------------------------------- 5. the homogeneous parts themselves
P40 = PINF[:ORD]
print("5. the largest absolute value of a coefficient below Q^%d of (Q)_inf^2 N_(r,rho)[x] and of (Q)_inf^3 N_(r,rho)[x], x = a, b (maximum over r, rho)" % ORD)
okh = True
for k in range(2, KMAX + 1):
    m2, m3 = 0, 0
    for rho in range(1, k + 1):
        for r in range(1, k + 2):
            for fn in (alpha, beta):
                dct = from_kernel(k, r, XI[(k, rho)], fn)
                if not dct:
                    continue
                par = min(dct) % 2
                lo = min(min(dct), 0)
                lst = [0] * ORD
                for e, v in dct.items():
                    assert e % 2 == par
                    q = (e - par) // 2 - (lo - par) // 2 if lo < 0 else (e - par) // 2
                    if 0 <= q < ORD:
                        lst[q] += v
                v2 = mul(mul(lst, P40, ORD), P40, ORD)
                v3 = mul(v2, P40, ORD)
                m2 = max(m2, max(abs(c) for c in v2))
                m3 = max(m3, max(abs(c) for c in v3))
    print("   k = %d: %d, %d" % (k, m2, m3))
    if k <= 5:
        okh = okh and m2 <= 4
check("   k <= 5: the coefficients of (Q)_inf^2 N_(r,rho)[x] have absolute value <= 4 (Observation M31 (b) of v145)", okh)

# ---------------------------------------------------------------- 6. the kernel coefficients as sums of Hecke type
# (Q)_inf^3 xi_d = sum_j Q^((k+1)j^2 - rho j) (h((rho-1-2(k+1)j - d)/2) - h((-rho-1+2(k+1)j - d)/2)),
# h(m) = sum_{n >= 0} (-1)^n Q^(n(n+1)/2 + n m) for m >= 0,  h(m) = -sum_{n >= 1} (-1)^n Q^(n(n-1)/2 + n|m|) for m < 0.
def hecke(m, n_):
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
ok, cases = True, 0
for (k, rho), X in XI.items():
    J = int((XORD / (k + 1)) ** 0.5) + 3
    for d in range(-(2 * k + 2), 2 * k + 3):
        if (d - rho + 1) % 2:
            continue
        tot = [0] * XORD
        for j in range(-J, J + 1):
            e0 = (k + 1) * j * j - rho * j
            if e0 >= XORD:
                continue
            for e, sg in ((rho - 1 - 2 * (k + 1) * j, 1), (-rho - 1 + 2 * (k + 1) * j, -1)):
                hh = hecke((e - d) // 2, XORD)
                for q, v in enumerate(hh):
                    if v and q + e0 < XORD:
                        tot[q + e0] += sg * v
        lhs = mul(mul(mul(X[d], PINF, XORD), PINF, XORD), PINF, XORD)
        ok = ok and lhs == tot
        cases += 1
check("6. Lemma P152: (Q)_inf^3 xi_d as a double sum of Hecke type, k <= %d, every rho, |d| <= 2k+2 (%d cases), below Q^%d" % (KMAX, cases, XORD), ok)

print("\nall checks passed: %s   [%.0f s]" % (OK, time.time() - T0))
sys.exit(0 if OK else 1)
