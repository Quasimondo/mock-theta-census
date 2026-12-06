#!/usr/bin/env python3
"""Addendum v147: the dual sequences of the remainder c_kappa and of the lattice values u_{-kappa} of k = 1,
and the lattice values as q-Hermite moments of a convergent series (Observations M32, M33).

Dual sequence x^_r of a sequence x_kappa:   Q^(-floor(kappa/2)) x_kappa = sum_{0 <= r <= kappa, r = kappa mod 2} x^_r [kappa; (kappa-r)/2].

1. Observation M32 (a): c^_r against 2 Q^(ceil(r/2)-1) (Q)_inf sum_{j<=J} (-1)^j Q^(jr-(5j^2+7j)/2) (1 - Q^(2j+1)).
2. Observation M32 (b): the same for u^_r (power series).
3. Observation M33: u'_{-kappa} := Q^(kappa/2) CT[ Theta(z) E(z) S(z) H_kappa(z) / 2 ] = 2 u_{-kappa} + pi_kappa.
Exact arithmetic (python-flint).  Arguments: [N] [ORD] [KMAX] [M] [R]  (default 60 320 40 240 40).
"""
from fractions import Fraction as Fr
from flint import fmpz_poly as Z, fmpq_poly as QQ, fmpq
import sys, time
T0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60       # c^_r for r <= 2N+1
ORD = int(sys.argv[2]) if len(sys.argv) > 2 else 320    # order of the power series in part 2
KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 40    # u^_r for r <= KMAX
M = int(sys.argv[4]) if len(sys.argv) > 4 else 240      # order in s = Q^(1/2) in part 3
R = int(sys.argv[5]) if len(sys.argv) > 5 else 40       # powers of z kept in part 3
OK = True
def check(name, cond):
    global OK
    OK = OK and bool(cond)
    print("%-118s %s" % (name, "ok" if cond else "FAIL"))

x = Z([0, 1])
QP = [Z([1])]
for j in range(1, 2 * N + 4):
    QP.append(QP[-1] * (1 - x ** j))
def gb(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QP[A] // (QP[B] * QP[A - B])
def base(r, j):
    return j * r - (5 * j * j + 7 * j) // 2
def pentagonal(n):
    d = [0] * n
    m = 0
    while m * (3 * m - 1) // 2 < n:
        d[m * (3 * m - 1) // 2] += (-1) ** m
        if m > 0 and m * (3 * m + 1) // 2 < n:
            d[m * (3 * m + 1) // 2] += (-1) ** m
        m += 1
    return d
def model(r, J, n):
    """2 (Q)_inf sum_{j<=J} (-1)^j Q^(base(r,j)) (1 - Q^(2j+1)), below Q^n"""
    pe = pentagonal(n)
    out = [0] * n
    for j in range(J + 1):
        for shf, sg in ((0, 1), (2 * j + 1, -1)):
            b = base(r, j) + shf
            for e, v in enumerate(pe):
                if v and 0 <= b + e < n:
                    out[b + e] += 2 * (-1) ** j * sg * v
    return out

# ---------------------------------------------------------------- 1. the remainder
c = [Z([0]), Z([0])]
for k in range(2, 2 * N + 3):
    c.append(x ** k * c[k - 2] + x * c[k - 1] - x ** k)
chat = {}
for kap in range(0, 2 * N + 2):
    t = c[kap] // (x ** (kap // 2))
    for r in range(kap % 2, kap, 2):
        t = t - chat[r] * gb(kap, (kap - r) // 2)
    chat[kap] = t
print("c^_2, c^_4, c^_6, c^_8:", [str(chat[r]) for r in (2, 4, 6, 8)])
ok, cases, worst = True, 0, 0
for r in range(12, 2 * N + 2):
    co = [int(t) for t in chat[r].coeffs()]
    lo = (r + 1) // 2 - 1
    ok = ok and all(v == 0 for v in co[:lo])
    g = co[lo:]
    Jmax = (2 * r - 7) // 10 - 1
    for J in range(0, Jmax + 1):
        n = base(r, J + 1)
        m = model(r, J, n)
        ok = ok and all((g[e] if e < len(g) else 0) == m[e] for e in range(n))
        cases += 1
    worst = max(worst, Jmax)
check("1. M32 (a): c^_r = 2Q^(ceil(r/2)-1)(Q)_inf sum_{j<=J}(-1)^j Q^(jr-(5j^2+7j)/2)(1-Q^(2j+1)) below the term j = J+1, 12 <= r <= %d, all J <= (2r-7)/10 - 1: %d cases" % (2 * N + 1, cases), ok)
ok = True
for rho in range(6, N + 1, 3):
    r = 2 * rho
    co = [int(t) for t in chat[r].coeffs()]
    n = r // 3 - 1
    ok = ok and len(co) - 1 == (rho - 1) + 1 + n * (3 * n + 1) // 2 and co[-1] == 2 * (-1) ** (n + 1)
check("   the top term of c^_r for r = 0 mod 6 is the term j = 0, second part, n = -(r/3 - 1) of the model: degree r/2 + n(3n+1)/2, coefficient 2(-1)^(n+1)", ok)

# ---------------------------------------------------------------- 2. the lattice values
def tr(p, n=ORD):
    cc = p.coeffs()
    return QQ(cc[:n]) if len(cc) > n else p
def cone_neg(al, be, n):
    p, pp = 5, 3
    Qa = Fr(al * al, 8 * p) - Fr(be * be, 8 * pp)
    d = {}
    Rr = int((n * 4 * p * pp) ** 0.5 / (2 * pp)) + 6
    for v in range(-Rr, Rr + 1):
        Y = 2 * pp * v + be
        for nn in range(-Rr, Rr + 1):
            X = 2 * p * nn + al
            if abs(X) > abs(Y):
                continue
            e = Fr(Y * Y, 8 * pp) - Fr(X * X, 8 * p) + Qa
            if e < n:
                d[int(e)] = d.get(int(e), 0) + (Fr(1) if abs(X) < abs(Y) else Fr(1, 2)) * (1 if (nn + v) % 2 == 0 else -1)
    return [d.get(e, Fr(0)) for e in range(n)]
P1, P3 = cone_neg(3, 1, ORD), cone_neg(1, 1, ORD)
xq = QQ([0, 1])
def topoly(lst):
    return QQ([fmpq(v.numerator, v.denominator) for v in lst])
U = {0: -1 * topoly(P1), -1: tr(-1 * xq * topoly(P3))}
j = 0
while j - 2 >= -(KMAX + 2):
    U[j - 2] = tr(xq ** (2 - j) * (U[j] - 1) + xq * U[j - 1])
    j -= 1
QPq = [QQ([1])]
for jj in range(1, KMAX + 3):
    QPq.append(QPq[-1] * (1 - xq ** jj))
def gbq(A, B):
    if B < 0 or B > A:
        return QQ([0])
    return QPq[A] / (QPq[B] * QPq[A - B])
uhat = {}
for kap in range(0, KMAX + 1):
    co = U[-kap].coeffs()
    lo = kap // 2
    assert all(v == 0 for v in co[:lo])
    t = QQ(co[lo:])
    for r in range(kap % 2, kap, 2):
        t = t - tr(uhat[r] * gbq(kap, (kap - r) // 2))
    uhat[kap] = tr(t)
VALID = ORD - KMAX * KMAX // 8 - 20
ok, cases = True, 0
for r in range(12, KMAX + 1):
    co = [Fr(int(t.p), int(t.q)) for t in uhat[r].coeffs()] + [Fr(0)] * ORD
    lo = (r + 1) // 2 - 1
    ok = ok and all(v == 0 for v in co[:lo])
    g = co[lo:]
    Jmax = (2 * r - 7) // 10 - 1
    for J in range(0, Jmax + 1):
        n = min(base(r, J + 1), VALID - lo)
        m = model(r, J, n)
        ok = ok and all(g[e] == m[e] for e in range(n))
        cases += 1
check("2. M32 (b): the same for the dual sequence u^_r of the lattice values, 12 <= r <= %d: %d cases" % (KMAX, cases), ok)

# ---------------------------------------------------------------- 3. q-Hermite moments
s = Z([0, 1])
def trs(p):
    cc = p.coeffs()
    return Z(cc[:M]) if len(cc) > M else p
def lmul(A, B):
    out = {}
    for a, pa in A.items():
        for b, pb in B.items():
            rr = a + b
            if abs(rr) > R:
                continue
            t = trs(pa * pb)
            out[rr] = out[rr] + t if rr in out else t
    return {rr: p for rr, p in out.items() if p != 0}
def geom(e, sign):
    out, k = {}, 0
    while k * e < M and k <= 2 * R:
        out[sign * k] = s ** (k * e)
        k += 1
    return out
S = {}
T = lmul(lmul({0: s ** 2}, geom(1, 1)), geom(1, -1))
n = 0
while T:
    for rr, p in T.items():
        S[rr] = S.get(rr, Z([0])) + p
    n += 1
    if 2 * (n + 1) >= M:
        break
    T = lmul(T, {0: (1 - s ** (2 * n)) * s ** 2})
    T = lmul(lmul(T, geom(2 * n + 1, 1)), geom(2 * n + 1, -1))
E = {0: Z([1])}
i = 0
while 2 * i + 1 < M:
    E = lmul(lmul(E, geom(2 * i + 1, 1)), geom(2 * i + 1, -1))
    i += 1
Th = {}
m = 0
while m * (m - 1) < M:
    for mm in {m, -m}:
        e = mm * (mm - 1)
        if abs(2 * mm) <= R:
            Th[2 * mm] = trs((-1 if mm % 2 else 1) * (s ** e + s ** (e + 2 * mm)))
    m += 1
G = lmul(lmul(Th, E), S)                       # Theta E S; the dual generating function is G/2
QPs = [Z([1])]
for jj in range(1, R + 3):
    QPs.append(trs(QPs[-1] * (1 - s ** (2 * jj))))
def gbs(A, B):
    if B < 0 or B > A:
        return Z([0])
    return QPs[A] // (QPs[B] * QPs[A - B])
KM = 12
VAL3 = min(R - 4, 40)
up = {}
ok = True
for kap in range(0, KM + 1):
    t = Z([0])
    for rr in range(-kap, kap + 1, 2):
        t = t + trs(G.get(rr, Z([0])) * gbs(kap, (kap - rr) // 2))
    t = trs(t * s ** kap)
    cc = [int(v) for v in t.coeffs()] + [0] * M
    ok = ok and all(v == 0 for v in cc[1:2 * VAL3:2]) and all(v % 2 == 0 for v in cc[0:2 * VAL3:2])
    up[kap] = [v // 2 for v in cc[0:2 * VAL3:2]]          # u'_{-kappa} below Q^VAL3
check("3. M33: CT[Theta E S H_kappa/2] Q^(kappa/2) is a power series in Q with integer coefficients, kappa <= %d, below Q^%d" % (KM, VAL3), ok)
p = {0: Z([0]), 1: x}
for kap in range(0, KM - 1):
    hs = sum((gb(kap, mm) * x ** mm for mm in range(kap + 1)), Z([0]))
    p[kap + 2] = x ** (kap + 2) * p[kap] + x * p[kap + 1] + x ** (kap + 2) * (1 + hs)
ok = True
for kap in range(0, KM + 1):
    u = [Fr(int(t.p), int(t.q)) for t in U[-kap].coeffs()] + [Fr(0)] * VAL3
    pc = [int(t) for t in p[kap].coeffs()] + [0] * VAL3
    ok = ok and all(up[kap][e] == 2 * u[e] + pc[e] for e in range(VAL3))
check("   u'_{-kappa} = 2 u_{-kappa} + pi_kappa, pi_0 = 0, pi_1 = Q, pi_{k+2} = Q^(k+2) pi_k + Q pi_{k+1} + Q^(k+2)(1 + sum_m [k;m] Q^m): kappa <= %d, below Q^%d" % (KM, VAL3), ok)
print("   pi_2 .. pi_5:", [str(p[k]) for k in range(2, 6)])
print("   pi_kappa(1) =", [int(p[k](1)) for k in range(0, KM + 1)])
print()
print("ALL CHECKS PASS" if OK else "SOME CHECK FAILED")
print("time %.1f s" % (time.time() - T0))
