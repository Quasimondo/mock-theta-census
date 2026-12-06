#!/usr/bin/env python3
"""Addendum v156: Observation M36 (a) of v151 for every k (Theorem 150): the first row of the kernel consists of theta functions.

calX = calX_{1,rho}(z) = sum_kappa Y_kappa(1,rho) H_kappa(z)/(Q)_kappa = sum_d xi_d z^d;  Theta'' calX = N,
Theta''(z) = sum_c (-1)^c Q^(c(c+1)/2) z^(2c) = (Q)_inf (Q z^2)_inf (z^-2)_inf,
N(z) = z^-1 (vartheta_rho(z) - vartheta_rho(1/z)) = sum_j Q^((k+1)j^2 - rho j) (z^(rho-1-2(k+1)j) - z^(-rho-1+2(k+1)j)).

1. Lemma P149 (ii): N(s^m) = 0 for |m| <= 3 (the terms cancel in pairs).
2. Lemma P149 (i), (iii): the divisions N' = N/(1 - z^-2), N2 = N'/((1 - Q z^2)(1 - Q/z^2)) by the formula of the lemma; the products back; the orders of the coefficients of N2.
3. calX = Lambda2 * N2 with Lambda2 = 1/((Q)_inf (Q^2 z^2)_inf (Q^2/z^2)_inf), against calX = Lambda * N' (one factor less) and, for small k,
   against the definition with the polynomials Y_kappa (to the order that the bound of Lemma P135 (iv) of v151 covers).
4. Lemma P150: ord xi_d >= |d| - C; the observed orders.
5. The two relations Theta''(sy) = Q^-1 y^-4 Theta''(y/s) and N(sy) = Q^-1 y^(-2(k+1)) N(y/s), coefficient by coefficient.
6. Theorem 150: xi_(d+2(k-1)) = Q^(d+k-1) xi_d, and xi_(-d) = xi_d.
7. Corollary 30 (d): the order of the polynomials Y_kappa(r, rho).
Exact arithmetic (python-flint).  Arguments: [KMAX] [ORD] [PERIODS]  (default 8 100 2).
"""
import sys, time
from flint import fmpz_poly as Z
T0 = time.time()
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 100
PER = int(sys.argv[3]) if len(sys.argv) > 3 else 2          # d runs over [-(PER+1)(k-1) - 3, (PER+1)(k-1) + 3]
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-134s %s" % (name, "ok" if cond else "FAIL"))
def mul(a, c, n=ORD):
    r = (Z(a) * Z(c)).coeffs()[:n]
    return [int(v) for v in r] + [0] * (n - len(r))
def div1(a, i):
    out = a[:]
    for j in range(i, len(out)):
        out[j] += out[j - i]
    return out
def inv_poch(m, n=ORD):
    out = [1] + [0] * (n - 1)
    for i in range(1, min(m, n - 1) + 1):
        out = div1(out, i)
    return out
def Ncoef(k, rho):
    """N as {d: {exponent of Q: coefficient}}, all terms with exponent < ORD + margin"""
    out = {}
    J = int(((ORD + 60) / (k + 1)) ** 0.5) + 3
    for j in range(-J, J + 1):
        e = (k + 1) * j * j - rho * j
        for d, c in ((rho - 1 - 2 * (k + 1) * j, 1), (-rho - 1 + 2 * (k + 1) * j, -1)):
            out.setdefault(d, {})
            out[d][e] = out[d].get(e, 0) + c
    return out, J
def as_list(dct, n=ORD):
    out = [0] * n
    for e, c in dct.items():
        if 0 <= e < n:
            out[e] += c
    return out
def order(lst):
    for e, v in enumerate(lst):
        if v:
            return e
    return None

# ---------------------------------------------------------------- 1. N(s^m) = 0
ok, cases = True, 0
for k in range(1, KMAX + 1):
    for rho in range(1, k + 1):
        for m in range(-3, 4):
            J1 = int((ORD / (k + 1)) ** 0.5) + 3 * abs(m) + 12
            tot = {}
            edge = None                                    # the smallest exponent of a term whose partner (j -> j - m) is outside the cut
            for j in range(-J1, J1 + 1):
                e = (k + 1) * j * j - rho * j
                for d, c in ((rho - 1 - 2 * (k + 1) * j, 1), (-rho - 1 + 2 * (k + 1) * j, -1)):
                    xs = 2 * e + m * d                     # exponent of s
                    tot[xs] = tot.get(xs, 0) + c
                    if abs(j) > J1 - abs(m):
                        edge = xs if edge is None else min(edge, xs)
            ok = ok and (edge is None or edge >= 2 * ORD) and all(c == 0 for xs, c in tot.items() if xs < 2 * ORD)
            cases += 1
check("1. Lemma P149 (ii): N(s^m) = 0 for |m| <= 3, k <= %d, every rho (%d cases), below Q^%d" % (KMAX, cases, ORD), ok)

# ---------------------------------------------------------------- 2. the divisions
def divide_all(k, rho, D):
    """coefficients of N' = N/(1 - z^-2) and of N2 = N'/((1 - Q z^2)(1 - Q z^-2)) for |d| <= D, as lists below Q^ORD"""
    N, J = Ncoef(k, rho)
    BIG = 2 * (k + 1) * J + rho + 3
    NL = {d: as_list(N.get(d, {})) for d in range(-BIG, BIG + 1)}
    zero = [0] * ORD
    N1 = {}
    acc = {0: zero[:], 1: zero[:]}
    for d in range(BIG, -BIG - 1, -1):                     # N'_d = sum_{n >= 0} N_{d+2n}
        acc[d % 2] = [u + v for u, v in zip(acc[d % 2], NL[d])]
        N1[d] = acc[d % 2][:]
    A = {}                                                 # A = N'/(1 - Q z^2): A_d = sum_{n >= 0} Q^n N'_{d-2n}
    prev = {0: zero[:], 1: zero[:]}
    for d in range(-BIG, BIG + 1):
        cur = [u + v for u, v in zip(N1[d], [0] + prev[d % 2][:-1])]
        A[d] = cur
        prev[d % 2] = cur
    N2 = {}                                                # N2 = A/(1 - Q z^-2): N2_d = sum_{n >= 0} Q^n A_{d+2n}
    prev = {0: zero[:], 1: zero[:]}
    for d in range(BIG, -BIG - 1, -1):
        cur = [u + v for u, v in zip(A[d], [0] + prev[d % 2][:-1])]
        N2[d] = cur
        prev[d % 2] = cur
    return NL, N1, N2, BIG
ok, okg = True, True
worst = None
for k in range(1, KMAX + 1):
    for rho in range(1, k + 1):
        NL, N1, N2, BIG = divide_all(k, rho, 0)
        zero = [0] * ORD
        for d in range(-BIG + 4, BIG - 3):
            ok = ok and [u - v for u, v in zip(N1[d], N1[d + 2])] == NL[d]
            sh = lambda a: [0] + a[:-1]
            # (1 - Q z^2)(1 - Q z^-2) N2 = N':  N2_d (1 + Q^2) - Q N2_{d-2} - Q N2_{d+2}
            lhs = [u + v - w - x for u, v, w, x in zip(N2[d], sh(sh(N2[d])), sh(N2[d - 2]), sh(N2[d + 2]))]
            ok = ok and lhs == N1[d]
        for d in range(-BIG + 4, BIG - 3):
            o = order(N2[d])
            if o is not None:
                # the order of the coefficient of z^d in N is about d^2/(4(k+1)); N2 must keep this up to a term linear in d
                gap = o - (d * d) / (4.0 * (k + 1)) + abs(d)
                okg = okg and gap >= -k - 2
                worst = gap if worst is None else min(worst, gap)
check("2. Lemma P149 (i), (iii): (1 - z^-2) N' = N and (1 - Q z^2)(1 - Q z^-2) N2 = N', k <= %d, every rho, every d in the range, below Q^%d" % (KMAX, ORD), ok)
check("   ord (N2)_d >= d^2/(4(k+1)) - |d| - k - 2 for the nonzero coefficients below Q^%d (smallest difference %.2f)" % (ORD, worst), okg)

# ---------------------------------------------------------------- 3. calX
PINV = inv_poch(ORD)
def lam(m, shift):
    """coefficient of z^(2m) in 1/((Q)_inf (Q^shift z^2)_inf (Q^shift z^-2)_inf)"""
    m = abs(m)
    out = [0] * ORD
    b = 0
    while shift * (m + 2 * b) < ORD:
        t = mul(inv_poch(m + b), inv_poch(b))
        e = shift * (m + 2 * b)
        out = [u + v for u, v in zip(out, ([0] * e + t)[:ORD])]
        b += 1
    return mul(out, PINV)
LAM = {(m, sft): lam(m, sft) for sft in (1, 2) for m in range(0, ORD + 1) if sft * m < ORD}
def xis(k, rho, D):
    NL, N1, N2, BIG = divide_all(k, rho, D)
    X1, X2 = {}, {}
    for d in range(-D, D + 1):
        a, c = [0] * ORD, [0] * ORD
        for m in range(-ORD, ORD + 1):
            e = d - 2 * m
            if abs(e) > BIG:
                continue
            if abs(m) < ORD and any(N1[e]):
                a = [u + v for u, v in zip(a, mul(LAM[(abs(m), 1)], N1[e]))]
            if 2 * abs(m) < ORD and any(N2[e]):
                c = [u + v for u, v in zip(c, mul(LAM[(abs(m), 2)], N2[e]))]
        X1[d], X2[d] = a, c
    return X1, X2
XI = {}
ok = True
for k in range(1, KMAX + 1):
    D = (PER + 1) * max(k - 1, 1) + 3
    for rho in range(1, k + 1):
        X1, X2 = xis(k, rho, D)
        ok = ok and all(X1[d] == X2[d] for d in X1)
        XI[(k, rho)] = X2
    print("   k = %d done   [%.0f s]" % (k, time.time() - T0))
check("3. calX = Lambda2 N2 = Lambda N' (both products), k <= %d, every rho, |d| <= (%d+1)(k-1)+3, below Q^%d" % (KMAX, PER, ORD), ok)
x = Z([0, 1])
QP = [Z([1])]
for j in range(1, 80):
    QP.append(QP[-1] * (1 - x ** j))
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QP[A] // (QP[B] * QP[A - B])
OD = 12                                                    # the bound ord Y_kappa >= (kappa - 5k - 3)/2 covers the cut below Q^OD
def Ypol(k, L, r, rho):
    out = Z([0])
    J = (L + abs(r) + abs(rho)) // (k + 1) + 3
    for j in range(-J, J + 1):
        for e, tm, sg in (((k + 1) * j * j - rho * j, L - r + rho - 2 * (k + 1) * j, 1), ((k + 1) * j * j + rho * j, L - r - rho - 2 * (k + 1) * j, -1)):
            if tm % 2 == 0:
                out = out + sg * x ** e * gb(L, tm // 2)
    return out
ok, cases = True, 0
for k in range(1, min(KMAX, 4) + 1):
    KAP = 2 * OD + 5 * k + 3
    for rho in range(1, k + 1):
        for d in range(-6, 7):
            tot = [0] * OD
            for kap in range(abs(d), KAP + 1):
                if (kap - d) % 2 or (kap - 1 + rho) % 2:
                    continue
                t = [int(v) for v in (Ypol(k, kap, 1, rho) * gb(kap, (kap - d) // 2)).coeffs()[:OD]]
                t = t + [0] * (OD - len(t))
                for i in range(1, kap + 1):
                    t = div1(t, i)
                tot = [u + v for u, v in zip(tot, t)]
            ok = ok and tot == XI[(k, rho)][d][:OD]
            cases += 1
check("   the same coefficients from the definition, sum_kappa Y_kappa(1,rho) [kappa; (kappa-d)/2]/(Q)_kappa: k <= %d, |d| <= 6 (%d cases), below Q^%d" % (min(KMAX, 4), cases, OD), ok)

# ---------------------------------------------------------------- 4. the orders
ok, okq = True, True
for (k, rho), X in XI.items():
    for d, v in X.items():
        o = order(v)
        if (d - rho + 1) % 2:
            ok = ok and o is None
            continue
        if o is None:
            continue
        ok = ok and o >= abs(d) - 2 * k - 2
        if k >= 2:
            okq = okq and abs(o - d * d / (4.0 * (k - 1))) <= k
check("4. Lemma P150: xi_d = 0 for d = rho mod 2, and ord xi_d >= |d| - 2k - 2 for the coefficients that are nonzero below Q^%d" % ORD, ok)
check("   observed: |ord xi_d - d^2/(4(k-1))| <= k for these coefficients (k >= 2)", okq)

# ---------------------------------------------------------------- 5. the two relations, coefficient by coefficient
ok = True
for c in range(-40, 41):                                   # Theta''(sy): (-1)^c Q^(c(c+3)/2);  Q^-1 y^-4 Theta''(y/s): coefficient of y^(2c) is (-1)^(c+2) Q^((c+2)(c+1)/2 - 1)
    ok = ok and c * (c + 3) == (c + 2) * (c + 1) - 2
for k in range(1, KMAX + 1):
    for rho in range(1, k + 1):
        N, J = Ncoef(k, rho)
        for d, dct in N.items():                           # N(sy)_d = Q^(d/2) N_d;  [Q^-1 y^(-2(k+1)) N(y/s)]_d = Q^(-1 - (d+2k+2)/2) N_(d+2k+2)
            d2 = d + 2 * k + 2
            if d2 not in N or abs(d) > 2 * (k + 1) * (J - 2):
                continue
            left = {2 * e + d: c for e, c in dct.items() if c}
            right = {2 * e - 2 - d2: c for e, c in N[d2].items() if c}
            ok = ok and left == right
check("5. Theta''(sy) = Q^-1 y^-4 Theta''(y/s) and N(sy) = Q^-1 y^(-2(k+1)) N(y/s), coefficient by coefficient, k <= %d" % KMAX, ok)

# ---------------------------------------------------------------- 6. Theorem 150
ok, oks, cases, least = True, True, 0, None
for (k, rho), X in XI.items():
    D = max(X)
    for d in range(-D, D + 1):
        oks = oks and X[d] == X[-d]
        d2 = d + 2 * (k - 1)
        if d2 > D:
            continue
        e = d + k - 1
        if e >= 0:
            lhs, rhs = X[d2], ([0] * e + X[d])[:ORD]
            n = ORD
        else:
            lhs, rhs = ([0] * (-e) + X[d2])[:ORD], X[d]
            n = ORD
        ok = ok and lhs == rhs
        if any(lhs):
            cases += 1
            span = n - order(lhs)
            least = span if least is None else min(least, span)
check("6. Theorem 150: xi_(d+2(k-1)) = Q^(d+k-1) xi_d, k <= %d, every rho, every d in the range: %d cases with a nonzero side, each on >= %d orders of Q" % (KMAX, cases, least), ok and least >= 10)
check("   xi_(-d) = xi_d", oks)

# ---------------------------------------------------------------- 7. Corollary 30 (d): the order of Y_kappa(r, rho)
ok, cases, tight = True, 0, 0
for k in range(2, min(KMAX, 5) + 1):
    for rho in range(1, k + 1):
        X = XI[(k, rho)]
        # C = max over the residues d0 of d0^2/(4(k-1)) - ord xi_d0
        C = max(d0 * d0 / (4.0 * (k - 1)) - order(X[d0]) for d0 in range(0, 2 * k - 2) if order(X[d0]) is not None)
        for r in range(1, k + 2):
            for kap in range(r - 1, 41):
                if (kap - r - rho) % 2:
                    continue
                y = Ypol(k, kap, r, rho)
                if y == 0:
                    continue
                o = min(e for e, v in enumerate(y.coeffs()) if v)
                bound = (kap - r + 1) ** 2 / (4.0 * (k - 1)) - C
                ok = ok and o >= bound - 1e-9
                tight += 1 if o - bound < 0.01 else 0
                cases += 1
check("7. Corollary 30 (d): ord Y_kappa(r,rho) >= (kappa-r+1)^2/(4(k-1)) - C, 2 <= k <= %d, 1 <= r <= k+1, kappa <= 40: %d polynomials, equality in %d" % (min(KMAX, 5), cases, tight), ok)

print("\nall checks passed: %s   [%.0f s]" % (OK, time.time() - T0))
sys.exit(0 if OK else 1)
