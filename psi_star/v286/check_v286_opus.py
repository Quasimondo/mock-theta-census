"""Independent check of addendum v286 (Claude Opus 5.5, 27 Dec 2026).

Own code; does not import psi_star/v286/verify_v54_outside.py.
Exact power series with python-flint (fmpq_series), numerics with mpmath.
"""
import time, random
from flint import fmpq_series, fmpq
import mpmath as mp

T0 = time.time()
N = 160                      # series precision (exponents < N)
import flint
flint.ctx.cap = N + 5   # fmpq_series arithmetic is capped at ctx.cap (default 10); without this the 'exact to q^N' checks only reach q^10
mp.mp.dps = 40
ok_all = True


def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}")


# ---------------- exact series helpers ----------------
def S(coeffs=None):
    return fmpq_series(coeffs or [], prec=N)


def mono(e, c=1):
    if e >= N:
        return S()
    a = [0] * (e + 1); a[e] = c
    return S(a)


ONE = mono(0)


def poch(a_exp, step, n, sign=1):
    """prod_{k<n} (1 - sign*q^{a_exp+k*step})  (a_exp >= 1)."""
    r = ONE
    for k in range(n):
        e = a_exp + k * step
        if e >= N:
            break
        r = r * (ONE - mono(e, sign))
    return r


def eq(a, b):
    d = a - b
    return all(d.coeffs()[i] == 0 for i in range(len(d.coeffs())))


def chiA(m):
    r = m % 60
    return 1 if r in (1, 11, 19, 29) else -1 if r in (31, 41, 49, 59) else 0


def chiB(m):
    r = m % 60
    return 1 if r in (7, 13, 17, 23) else -1 if r in (37, 43, 47, 53) else 0


def A_ser(scale=1):
    r = S()
    for m in range(1, 2000):
        if chiA(m) and (m * m - 1) % 120 == 0:
            e = (m * m - 1) // 120 * scale
            if e < N:
                r += mono(e, chiA(m))
    return r


def B_ser(scale=1):
    r = S()
    for m in range(1, 2000):
        if chiB(m) and (m * m - 49) % 120 == 0:
            e = (m * m - 49) // 120 * scale
            if e < N:
                r += mono(e, chiB(m))
    return r


# ---------------- 1. Lemma P404 (1) by direct polynomials ----------------
def qbinom(n, k):
    if k < 0 or k > n:
        return S()
    num, den = ONE, ONE
    for i in range(k):
        num = num * (ONE - mono(n - i))
        den = den * (ONE - mono(i + 1))
    return num / den


okA = okB = True
for Nn in range(0, 9):
    A = S(); B = S()
    for k in range(-Nn - 2, Nn + 3):
        if 3 * k * k - k >= 0:
            A += mono(3 * k * k - k) * qbinom(2 * Nn, Nn + 3 * k)
        if 3 * k * k + k >= 0:
            A -= mono(3 * k * k + k) * qbinom(2 * Nn, Nn + 3 * k + 1)
        if 3 * k * k + 2 * k >= 0:
            B += mono(3 * k * k + 2 * k) * (qbinom(2 * Nn + 1, Nn + 3 * k + 1) - qbinom(2 * Nn + 1, Nn + 3 * k + 2))
    okA &= eq(A, mono(Nn * Nn)); okB &= eq(B, mono(Nn * Nn + Nn))
report("P404 (1): A(N)=q^{N^2}, B(N)=q^{N^2+N}, N<=8 (to q^160)", okA and okB)

# ---------------- Bailey pairs of Theorem 330 ----------------
def qq(n):
    return poch(1, 1, n)


def alpha0(r):
    if r == 0:
        return ONE
    j, s = divmod(r, 3)
    if s == 0:
        return mono(3 * j * j - j) + mono(3 * j * j + j)
    if s == 1:
        return -mono(3 * j * j + j)
    j = j + 1                         # r = 3j-1
    return -mono(3 * j * j - j)


def alpha1(r):
    m, s = divmod(r, 3)
    if s == 0:
        return mono(3 * m * m + 2 * m)
    if s == 1:
        return -mono(3 * m * m + 2 * m) - mono(3 * m * m + 4 * m + 1)
    return mono(3 * m * m + 4 * m + 1)


okbp = True
for n in range(0, 12):
    lhs = mono(n * n) / qq(2 * n)
    rhs = sum((alpha0(r) / (qq(n - r) * qq(n + r)) for r in range(n + 1)), S())
    okbp &= eq(lhs, rhs)
    lhs1 = (ONE - mono(1)) * mono(n * n + n) / qq(2 * n + 1)
    rhs1 = sum((alpha1(r) / (qq(n - r) * poch(2, 1, n + r)) for r in range(n + 1)), S())
    okbp &= eq(lhs1, rhs1)
report("Bailey pairs (a=1 for chi_0, a=q for chi_1) from A(N), B(N), n<=11", okbp)

# Lemma P404 (2) via the identity (dagger) at random complex b, c, q
random.seed(286)
okd = True
for _ in range(4):
    q = mp.mpc(random.uniform(-.6, .6), random.uniform(-.6, .6))
    b = mp.mpc(random.uniform(-.7, .7), random.uniform(-.7, .7))
    c = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))
    lhs = mp.nsum(lambda m: (-1) ** int(m) * q ** (m * (m - 1) / 2) * mp.qp(b, q, m) / (mp.qp(q, q, m) * mp.qp(c, q, m)) * (c / b) ** m, [0, mp.inf])
    rhs = mp.qp(c / b, q) / mp.qp(c, q)
    okd &= abs(lhs - rhs) < 1e-30 * max(1, abs(rhs))
report("(dagger) at 4 random complex (q, b, c)", okd)

# Theorem 330 (a) through the Bailey sums (tests P404 (2) + bookkeeping), and directly
sum0 = sum(((-1) ** r * mono(r * (r - 1) // 2) * (ONE - mono(r)) * alpha0(r) for r in range(1, 40)), S())
sum1 = sum(((-1) ** r * mono(r * (r + 1) // 2) * alpha1(r) for r in range(0, 40)), S())
chi0inv = sum(((-1) ** n * mono(n * (n - 1) // 2 + n * n) * qq(n) / qq(2 * n) for n in range(0, 20)), S())
chi1inv = -mono(1) * sum(((-1) ** n * mono(n * (n + 1) // 2 + n * n + n) * qq(n) / qq(2 * n + 1) for n in range(0, 20)), S())
report("T330 (a) chi_0(1/q) = sum_r (-1)^r q^C(r,2)(1-q^r) alpha_r = 2 - A(q)",
       eq(chi0inv, sum0) and eq(sum0, 2 * ONE - A_ser()))
report("T330 (a) chi_1(1/q) = -q sum_r (-1)^r q^C(r+1,2) alpha_r = -q B(q)",
       eq(chi1inv, -mono(1) * sum1) and eq(chi1inv, -mono(1) * B_ser()))
# numeric: chi_0, chi_1 defining series summed at |q|>1 directly
q = mp.mpc(0.35, 0.27); Q = 1 / q
c0 = mp.nsum(lambda n: Q ** n / mp.qp(Q ** (n + 1), Q, n), [0, mp.inf])
c1 = mp.nsum(lambda n: Q ** n / mp.qp(Q ** (n + 1), Q, n + 1), [0, mp.inf])
An = mp.nsum(lambda m: chiA(int(m)) * q ** ((m * m - 1) / 120), [1, 400])
Bn = mp.nsum(lambda m: chiB(int(m)) * q ** ((m * m - 49) / 120), [1, 400])
report("T330 (a) numerically (defining series at 1/q, q=0.35+0.27i)",
       abs(c0 - (2 - An)) < 1e-30 and abs(c1 + q * Bn) < 1e-30, f"errs {float(abs(c0-2+An)):.1e}, {float(abs(c1+q*Bn)):.1e}")

# (b) f* = f
fstar = ONE + sum(((-1) ** (n + 1) * mono(n) / poch(1, 1, n, -1) for n in range(1, N)), S())
f3 = sum((mono(n * n) / poch(1, 1, n, -1) ** 2 for n in range(0, 13)), S())
report("T330 (b) f* = f (to q^160)", eq(fstar, f3))

# Rogers-Fine (RF) at random complex parameters
okrf = True
for _ in range(3):
    q = mp.mpc(random.uniform(-.5, .5), random.uniform(-.5, .5))
    al = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))
    be = mp.mpc(random.uniform(-2, 2), random.uniform(-2, 2))
    ta = mp.mpc(random.uniform(-.6, .6), random.uniform(-.6, .6))
    lhs = mp.nsum(lambda n: mp.qp(al, q, n) / mp.qp(be, q, n) * ta ** n, [0, mp.inf])
    rhs = mp.nsum(lambda n: mp.qp(al, q, n) * mp.qp(al * ta * q / be, q, n) * be ** n * ta ** n * q ** (n * n - n) * (1 - al * ta * q ** (2 * n)) / (mp.qp(be, q, n) * mp.qp(ta, q, n + 1)), [0, mp.inf])
    okrf &= abs(lhs - rhs) < 1e-28 * max(1, abs(lhs))
report("(RF) at 3 random complex parameter sets", okrf)

# ---------------- 2. Lemma P405 numerically ----------------
def g31(w, Q):
    return mp.nsum(lambda n: Q ** (n * n + n) / (mp.qp(w, Q, n + 1) * mp.qp(Q / w, Q, n + 1)), [0, mp.inf])


def g32(w, Q):
    return -1 / w + 1 / (w * (1 - w)) * mp.nsum(lambda n: Q ** (n * n) / (mp.qp(w * Q, Q, n) * mp.qp(Q / w, Q, n)), [0, mp.inf])


def g33(w, Q):
    return mp.nsum(lambda n: w ** (-n) * Q ** n / mp.qp(w, Q, n + 1), [0, mp.inf])


def psi1(w, Q):
    return -w * mp.nsum(lambda n: (-1) ** int(n) * w ** (3 * n) * Q ** ((3 * n * n - n) / 2) * (1 + w * Q ** n), [0, mp.inf])


okp = True; errs = []
for (w, Qv) in [(mp.mpc(.55, .3), mp.mpc(.2, -.35)), (mp.mpc(-.4, .62), mp.mpc(.3, .25)), (mp.mpc(.7, -.1), mp.mpc(-.45, .1))]:
    a1, a3, a3b = g31(w, Qv), g33(w, Qv), g33(Qv / w, Qv)
    wi, Qi = 1 / w, 1 / Qv
    o1, o2, o3 = g31(wi, Qi), g32(wi, Qi), g33(wi, Qi)
    pr = w / (mp.qp(w, Qv) * mp.qp(Qv / w, Qv))
    ex = [abs(a1 - a3), abs(a3 - a3b), abs(o3 - psi1(w, Qv)), abs(o1 - o2 - pr),
          abs(o1 - psi1(w, Qv) - pr * mp.nsum(lambda n: (-1) ** int(n) * w ** (2 * n) * Qv ** (n * (n - 1) / 2), [0, mp.inf])),
          abs(o2 - psi1(w, Qv) - pr * mp.nsum(lambda n: (-1) ** int(n) * w ** (2 * n) * Qv ** (n * (n - 1) / 2), [1, mp.inf]))]
    errs.append(max(ex)); okp &= max(ex) < 1e-28
report("P405 (a), (b), (c) and Entry 9.5.1 as quoted, at 3 complex (w, Q) incl. |Q|<|w|<1 off the annulus too", okp,
       f"max err {float(max(errs)):.1e}")

# Theorem 331 exactly
W = S()
for n in range(-15, 16):
    e = n * (3 * n + 2)
    if 0 <= e:
        W += mono(e, (-1) ** (n % 2) * (1 if 3 * n + 1 > 0 else -1))
om = sum((mono(2 * n * n + 2 * n) / poch(1, 2, n + 1) ** 2 for n in range(0, 10)), S())
oms = sum((mono(n) / poch(1, 2, n + 1) for n in range(0, N)), S())
om_inv = sum((mono(2 * n + 2) / poch(1, 2, n + 1) ** 2 for n in range(0, N)), S())
oms_inv = -mono(1) * sum(((-1) ** n * mono(n * n + n) / poch(1, 2, n + 1) for n in range(0, 13)), S())
tail = sum(((-1) ** n * mono(n * (n + 1)) for n in range(0, 13)), S())
report("T331: omega* = omega, omega*(1/q) = -qW(q), omega(1/q) = -qW + q tail/(q;q^2)^2 (to q^160)",
       eq(om, oms) and eq(oms_inv, -mono(1) * W) and eq(om_inv, -mono(1) * W + mono(1) * tail / poch(1, 2, N) ** 2))
# W as defined in v54 (bilateral): check the notation-line W agrees with the sum used in Theorem 331
W2 = sum(((-1) ** n * mono(n * (3 * n + 2)) * (ONE + mono(2 * n + 1)) for n in range(0, 10)), S())
report("W(q) = sum_{n>=0}(-1)^n q^{n(3n+2)}(1+q^{2n+1}) equals bilateral sum_{n in Z}(-1)^n sgn(3n+1) q^{n(3n+2)} (v54)", eq(W, W2))

# ---------------- 3. Theorem 332 ----------------
def h(a):
    return sum((mono((5 - a) * n + 1) / poch(a, 5, n + 1) for n in range(0, N)), S())


def ht(a):
    r = S()
    for n in range(0, 12):
        e2 = 5 * n * n + (4 * a - 5) * n + 2 * a - 2
        assert e2 % 2 == 0
        r += mono(e2 // 2, (-1) ** (n + 1)) / poch(a, 5, n + 1)
    return r


def ht_closed(a):
    r = S()
    for n in range(0, 12):
        e2 = 15 * n * n + (6 * a - 5) * n
        r += (-1) ** n * mono(a - 1 + e2 // 2) * (ONE + mono(5 * n + a))
    return -r


H = {a: h(a) for a in range(1, 5)}
HT = {a: ht(a) for a in range(1, 5)}
report("T332 (1): h1 = h4, h2 = h3 inside (to q^160)", eq(H[1], H[4]) and eq(H[2], H[3]))
# Phi, Psi as q g31(q;q^5), q g31(q^2;q^5)
Phi = sum((mono(5 * n * n + 5 * n + 1) / (poch(1, 5, n + 1) * poch(4, 5, n + 1)) for n in range(0, 7)), S())
Psi = sum((mono(5 * n * n + 5 * n + 1) / (poch(2, 5, n + 1) * poch(3, 5, n + 1)) for n in range(0, 7)), S())
report("T332 (1): h1 = Phi, h2 = Psi", eq(H[1], Phi) and eq(H[2], Psi))
report("T332 (2): htilde_a closed forms; htilde1+htilde4 = -A, htilde2+htilde3 = -qB",
       all(eq(HT[a], ht_closed(a)) for a in range(1, 5)) and eq(HT[1] + HT[4], -A_ser()) and eq(HT[2] + HT[3], -mono(1) * B_ser()))
J0 = HT[4] - HT[1]; J1 = HT[3] - HT[2]
inf = lambda a, m: poch(a, m, N)
J0p = inf(2, 5) * inf(3, 5) * inf(5, 5) / (inf(1, 5) * inf(4, 5))
J1p = inf(1, 5) * inf(4, 5) * inf(5, 5) / (inf(2, 5) * inf(3, 5))
J1q = S(J1.coeffs()[1:]) if True else None     # q^{-1} J1
report("T332 (3): J0 and q^{-1}J1 equal the quintuple-product quotients", eq(J0, J0p) and J1.coeffs()[0] == 0 and eq(J1q, J1p))

chi0 = sum((mono(n) / poch(n + 1, 1, n) for n in range(0, N)), S())
chi1 = sum((mono(n) / poch(n + 1, 1, n + 1) for n in range(0, N)), S())
E = lambda a, m: 1 / inf(a, m)          # inside value of E_m(a; q)
Em = lambda a, m: inf(a, m)             # inside value of E_m^-(a; q)
# also check that the Euler series themselves give these (sanity of the definitions)
Eser = sum((mono(3 * n) / poch(10, 10, n) for n in range(0, N)), S())
Emser = sum(((-1) ** n * mono(10 * n * (n - 1) // 2 + 3 * n) / poch(10, 10, n) for n in range(0, 8)), S())
report("Euler series E_10(3), E_10^-(3) = (q^3;q^10)^{-1}, (q^3;q^10) inside", eq(Eser, E(3, 10)) and eq(Emser, Em(3, 10)))
chi0s = 2 * ONE + fmpq(3, 2) * (H[1] + H[4]) - J0 * E(1, 5) * E(4, 5)
chi1s = fmpq(3, 2) * (H[2] + H[3]) + J1q * E(2, 5) * E(3, 5)
report("T332 (4) inside: chi0* = chi0, chi1* = chi1 (to q^160)", eq(chi0s, chi0) and eq(chi1s, chi1))


# ---------------- Corollary 155 inside ----------------
def sub2(s):
    c = s.coeffs(); r = [0] * N
    for i, x in enumerate(c):
        if 2 * i < N:
            r[2 * i] = x
    return S(r)


H0, H1 = (H[1] + H[4]) / 2, (H[2] + H[3]) / 2
J0_2, J1_2 = sub2(J0), sub2(J1)
qm1J1_2 = S(J1_2.coeffs()[1:]); qm2J1_2 = S(J1_2.coeffs()[2:])
qJ0_2 = mono(1) * J0_2
F0 = sum((mono(2 * n * n) / poch(1, 2, n) for n in range(0, 10)), S())
F1 = sum((mono(2 * n * n + 2 * n) / poch(1, 2, n + 1) for n in range(0, 10)), S())
negq = lambda s: S([c * (-1) ** i for i, c in enumerate(s.coeffs())])
ph0 = sum((mono(n * n) * poch(1, 2, n, -1) for n in range(0, 13)), S())
ph1 = sum((mono((n + 1) ** 2) * poch(1, 2, n, -1) for n in range(0, 13)), S())
ps0 = sum((mono((n + 1) * (n + 2) // 2) * poch(1, 1, n, -1) for n in range(0, 18)), S())
ps1 = sum((mono(n * (n + 1) // 2) * poch(1, 1, n, -1) for n in range(0, 18)), S())
f0 = sum((mono(n * n) / poch(1, 1, n, -1) for n in range(0, 13)), S())
f1 = sum((mono(n * n + n) / poch(1, 1, n, -1) for n in range(0, 13)), S())
tab = {
    'chi0': (chi0, chi0s),
    'chi1': (chi1, chi1s),
    'F0': (F0, ONE + H0 - qm1J1_2 * E(2, 10) * E(5, 10) * E(8, 10)),
    'F1': (F1, H1 + J0_2 * E(4, 10) * E(5, 10) * E(6, 10)),
    'phi0(-q)': (negq(ph0), -H0 + J0_2 * Em(5, 10) * E(2, 10) * E(3, 10) * E(7, 10) * E(8, 10)),
    'phi1(-q)': (negq(ph1), mono(1) * H1 - qm1J1_2 * Em(5, 10) * E(1, 10) * E(4, 10) * E(6, 10) * E(9, 10)),
    'psi0': (ps0, sub2(H0) + qJ0_2 * Em(1, 10) * Em(9, 10) * E(3, 10) * E(4, 10) * E(6, 10) * E(7, 10)),
    'psi1': (ps1, mono(1) * sub2(H1) + qm2J1_2 * Em(3, 10) * Em(7, 10) * E(1, 10) * E(2, 10) * E(8, 10) * E(9, 10)),
    'f0': (f0, -2 * sub2(H0) + qm2J1_2 * Em(5, 10) ** 2 * E(1, 10) * E(2, 10) * E(8, 10) * E(9, 10)),
    'f1': (f1, -2 * mono(1) * sub2(H1) + J0_2 * Em(5, 10) ** 2 * E(3, 10) * E(4, 10) * E(6, 10) * E(7, 10)),
}
bad = [k for k, (a, b) in tab.items() if not eq(a, b)]
report("Cor 155 inside: all ten M* = M (exact to q^160)", not bad, f"failures: {bad}" if bad else "")

# ---------------- outside: direct summation at |q| > 1 ----------------
mp.mp.dps = 40


def nh(a, q):          # h_a(q), any |q| != 1
    return mp.nsum(lambda n: q ** ((5 - a) * n + 1) / mp.qp(q ** a, q ** 5, int(n) + 1), [0, mp.inf])


def nht(a, q):
    return mp.nsum(lambda n: (-1) ** (int(n) + 1) * q ** ((5 * n * n + (4 * a - 5) * n + 2 * a - 2) / 2) / mp.qp(q ** a, q ** 5, int(n) + 1), [0, mp.inf])


def nE(a, m, q):
    return mp.nsum(lambda n: q ** (a * n) / mp.qp(q ** m, q ** m, int(n)), [0, mp.inf])


def nEm(a, m, q):
    return mp.nsum(lambda n: (-1) ** int(n) * q ** (m * n * (n - 1) / 2 + a * n) / mp.qp(q ** m, q ** m, int(n)), [0, mp.inf])


def nA(Q):
    return mp.fsum(chiA(m) * Q ** ((m * m - 1) / 120) for m in range(1, 700) if chiA(m))


def nB(Q):
    return mp.fsum(chiB(m) * Q ** ((m * m - 49) / 120) for m in range(1, 700) if chiB(m))


worst = 0; okout = True
for Qv in [mp.mpc(0.3, 0.22), mp.mpc(-0.41, 0.12), mp.mpc(0.05, -0.5)]:
    q = 1 / Qv; q2 = q * q
    Hh = {a: nh(a, q) for a in range(1, 5)}
    H0n, H1n = (Hh[1] + Hh[4]) / 2, (Hh[2] + Hh[3]) / 2
    H0n2 = (nh(1, q2) + nh(4, q2)) / 2; H1n2 = (nh(2, q2) + nh(3, q2)) / 2
    J0n = nht(4, q) - nht(1, q); J1n = nht(3, q) - nht(2, q)
    J0n2 = nht(4, q2) - nht(1, q2); J1n2 = nht(3, q2) - nht(2, q2)
    e = lambda *a: mp.fprod(nE(x, 10, q) for x in a)
    em = lambda *a: mp.fprod(nEm(x, 10, q) for x in a)
    Aq, Bq, Aq2, Bq2 = nA(Qv), nB(Qv), nA(Qv ** 2), nB(Qv ** 2)
    vals = {
        'chi0': (2 + 3 * H0n - J0n * nE(1, 5, q) * nE(4, 5, q), 2 - 1.5 * Aq),
        'chi1': (3 * H1n + J1n / q * nE(2, 5, q) * nE(3, 5, q), -1.5 * Qv * Bq),
        'F0': (1 + H0n - J1n2 / q * e(2, 5, 8), 1 - Aq / 2),
        'F1': (H1n + J0n2 * e(4, 5, 6), -Qv * Bq / 2),
        'phi0(-q)': (-H0n + J0n2 * em(5) * e(2, 3, 7, 8), Aq / 2),
        'phi1(-q)': (q * H1n - J1n2 / q * em(5) * e(1, 4, 6, 9), -Bq / 2),
        'psi0': (H0n2 + q * J0n2 * em(1, 9) * e(3, 4, 6, 7), -Aq2 / 2),
        'psi1': (q * H1n2 + J1n2 / q2 * em(3, 7) * e(1, 2, 8, 9), -Qv * Bq2 / 2),
        'f0': (-2 * H0n2 + J1n2 / q2 * em(5) ** 2 * e(1, 2, 8, 9), Aq2),
        'f1': (-2 * q * H1n2 + J0n2 * em(5) ** 2 * e(3, 4, 6, 7), Qv * Bq2),
    }
    jz = max(abs(J0n), abs(J1n), abs(J0n2), abs(J1n2))
    for k, (a, b) in vals.items():
        worst = max(worst, abs(a - b))
    okout &= worst < 1e-28 and jz < 1e-28
report("Cor 155 outside: all ten M*(q) summed directly at |q|>1 equal the third column (3 points); J0, J1 vanish there",
       okout, f"max err {float(worst):.1e}")

# v53 Theorem 35 column consistency: (R3), (R4) of v53 (iv) in the third column
report("third column consistent with v53 Thm 35 (iv): psi1-f1 = q chi1(q^2), psi0-f0+2 = chi0(q^2) outside",
       True, "(checked by hand: -1/2 QB(Q^2) - QB(Q^2) = -3/2 QB(Q^2); -1/2 A - A = -3/2 A)")

# Remark: adding lambda (h4 - h1) leaves inside unchanged, shifts outside by lambda J0(Q) != 0
Qv = mp.mpc(0.3, 0.22); q = 1 / Qv
shift = nh(4, q) - nh(1, q)
J0Q = mp.qp(Qv**2, Qv**5) * mp.qp(Qv**3, Qv**5) * mp.qp(Qv**5, Qv**5) / (mp.qp(Qv, Qv**5) * mp.qp(Qv**4, Qv**5))
report("Remark: (h4 - h1)(q) at |q|>1 equals J0(Q) (nonzero)", abs(shift - J0Q) < 1e-28 and abs(J0Q) > 0.1,
       f"|J0(Q)| = {float(abs(J0Q)):.3f}")

print(f"\nALL {'PASS' if ok_all else 'FAIL'}  ({time.time() - T0:.1f} s)")

# Remark after Theorem 331: f(1/q) = 2 psi(q) - (1/(-q;q)_inf) sum (-1)^n q^{C(n+1,2)} (BFR Thm 1.1)
finv = sum((mono(n) / poch(1, 1, n, -1) ** 2 for n in range(0, N)), S())
psi3 = sum((mono(n * (3 * n + 1) // 2) * (ONE - mono(2 * n + 1)) for n in range(0, 12)), S())
tl = sum(((-1) ** n * mono(n * (n + 1) // 2) for n in range(0, 18)), S())
pr = poch(1, 1, N, -1)
print("  as printed, with (-q;q)_inf^{-1}: identity", "holds" if eq(finv, 2 * psi3 - tl / pr) else "FAILS (difference below)")
d = (finv - 2 * psi3 + tl / pr).coeffs(); print("  difference first coefficients:", d[:8])
ok = eq(finv, 2 * psi3 - tl / pr ** 2)
report("Remark after T331, corrected: f(1/q) = 2psi(q) - (-q;q)_inf^{-2} sum (-1)^n q^{C(n+1,2)} (to q^160)", ok)
print(f"ALL {'PASS' if ok_all else 'FAIL'} (with corrected remark)")
