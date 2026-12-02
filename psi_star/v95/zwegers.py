"""Addendum v95: the two Maass forms of the member y = q (Zwegers' functions for the form
Q(r) = (5 r1^2 - 3 r2^2)/2, cosets a = (3/10, 1/6) and (-1/10, 1/6), character b = (1/10, 1/6)).

A. The halves: positive cone sums against q^{11/60} G(-1; q), q^{59/60} G(-q; q);
   negative cone sums (weights 1, 1/2) against Q^{-11/60} P1, Q^{1/60} P3 of v85, v93.
B. The matrix of S from the transformation formula of Zwegers as quoted by Bringmann, Lovejoy, Rolen
   (15 terms, reduced by the elliptic relations and the two reflections) against N.
C. The Maass forms themselves (K-Bessel series): U(-1/tau) = N U(tau), U(tau + 1) = diag U(tau).
D. The period function F(x) - N F(-1/x)/x continues across the positive real axis
   (F = positive halves above, MINUS negative halves below): contour integrals around x = 1.
   Control: with PLUS the negative halves the integrals do not vanish.

python3 zwegers.py        (about one minute)
"""
from fractions import Fraction as Fr
import numpy as np
from mpmath import mp, mpf, mpc, qp, besselk, exp, pi, sin, sqrt, matrix

mp.dps = 30
A2 = Fr(1, 6)
COSETS = {1: Fr(3, 10), 3: Fr(-1, 10)}
KAPPA = {1: Fr(11, 60), 3: Fr(59, 60)}


def lattice(a1, cut, R):
    """(coefficient, Q(r)) for r = (n + a1, nu + 1/6): weight rho_A for Q > 0 (|r1| > |r2|),
    rho_A^perp for Q < 0 (|5 r1| < |3 r2|, 1/2 on equality), character (-1)^(n + nu)."""
    pos, neg = [], []
    for n in range(-R, R + 1):
        x = n + a1
        for v in range(-R, R + 1):
            y = v + A2
            Qr = (5 * x * x - 3 * y * y) / 2
            if abs(Qr) > cut:
                continue
            s = -1 if (n + v) % 2 else 1
            if abs(x) > abs(y):
                pos.append((s, Qr))
            else:
                d = abs(5 * x) - abs(3 * y)
                if d < 0:
                    neg.append((Fr(s), -Qr))
                elif d == 0:
                    neg.append((Fr(s, 2), -Qr))
    return pos, neg


print("A. The halves (q = Q = 0.37)")
q = mpf("0.37")


def G(z):
    return sum(z ** n * q ** (mpf(n * (n + 1)) / 2) * qp(q, q, n) for n in range(0, 90))


def P(lin, shift, R=40, cut=70):
    s = mpf(0)
    for n in range(-R, R + 1):
        for v in range(-R, R + 1):
            d = abs(10 * n + shift) - abs(6 * v + 1)
            if d > 0:
                continue
            e = Fr(3 * v * v + v, 2) - Fr(5 * n * n + lin * n, 2)
            if e < cut:
                s += (1 if d < 0 else mpf(1) / 2) * (-1) ** (n + v) * q ** int(e)   # e is an integer
    return s


LAT = {j: lattice(COSETS[j], 70, 40) for j in (1, 3)}


def ser(lst, base):
    return sum(mpf(c.numerator) / c.denominator * base ** (mpf(e.numerator) / e.denominator) if isinstance(c, Fr)
               else c * base ** (mpf(e.numerator) / e.denominator) for c, e in lst)


print("  positive, coset 3/10 : %.1e" % abs(ser(LAT[1][0], q) - q ** (mpf(11) / 60) * G(-1)))
print("  positive, coset -1/10: %.1e" % abs(ser(LAT[3][0], q) - q ** (mpf(59) / 60) * G(-q)))
print("  negative, coset 3/10 : %.1e" % abs(ser(LAT[1][1], q) - q ** (-mpf(11) / 60) * P(3, 3)))
print("  negative, coset -1/10: %.1e" % abs(ser(LAT[3][1], q) - q ** (mpf(1) / 60) * P(1, 1)))

s1, s2 = sin(pi / 5), sin(2 * pi / 5)
N = matrix([[-s2, s1], [s1, s2]]) * 2 / sqrt(5)
print("  N^2 - 1: %.1e" % max(abs(v) for v in (N * N - matrix([[1, 0], [0, 1]]))))

print("B. The matrix of S from the quoted formula")
e = lambda t: exp(2j * pi * (mpf(t.numerator) / t.denominator))
B = lambda r, s: 5 * r[0] * s[0] - 3 * r[1] * s[1]
b = (Fr(1, 10), Fr(1, 6))


def reduce(a):
    """u_a = sign * u_class; u_{a + lambda} = (-1)^(l1 + l2) u_a, u is even in a1 and in a2."""
    sign, out = 1, []
    for t in a:
        k = round(t)
        if abs(t - k) == Fr(1, 2):
            return 0, None
        sign *= -1 if k % 2 else 1
        out.append(abs(t - k))
    return sign, {(Fr(3, 10), Fr(1, 6)): 0, (Fr(1, 10), Fr(1, 6)): 1}[tuple(out)]


rows = []
for j in (1, 3):
    a = (COSETS[j], A2)
    mu = (a[0] - b[0], a[1] - b[1])               # in A^{-1} Z^2 = Z/5 x Z/3
    row = [mpc(0), mpc(0)]
    zero = 0
    for jj in range(5):
        for ll in range(3):
            ap = (-b[0] + Fr(jj, 5), -b[1] + Fr(ll, 3))
            sign, cls = reduce(ap)
            if sign == 0:
                zero += 1
                continue
            # Phi^_{a', a} = e(B(a', mu)) Phi^_{a', b} = e(B(a', mu)) e((a'_1 - a'_2)/2) u_{a'}
            row[cls] += sign * e(B(ap, mu)) * e((ap[0] - ap[1]) / 2)
    pref = e(B(a, b)) / sqrt(15) / e((a[0] - a[1]) / 2)
    rows.append([pref * row[0], pref * row[1]])
    print("  row for coset %s: %d of 15 terms vanish" % (COSETS[j], zero))
NS = matrix(rows)
print("  |S-matrix from the formula - N|: %.1e" % max(abs(v) for v in (NS - N)))

print("C. The Maass forms")
LATC = {j: lattice(COSETS[j], 24, 30) for j in (1, 3)}


def u(j, tau):
    x, y = tau.real, tau.imag
    pos, neg = LATC[j]
    f = lambda t: mpf(t.numerator) / t.denominator
    return sqrt(y) * (sum(c * besselk(0, 2 * pi * f(E) * y) * exp(2j * pi * f(E) * x) for c, E in pos)
                      + sum(f(c) * besselk(0, 2 * pi * f(E) * y) * exp(-2j * pi * f(E) * x) for c, E in neg))


for tau in (mpc("0.3", "0.8"), mpc("-0.45", "1.1"), mpc("0.17", "0.6")):
    U = matrix([u(1, tau), u(3, tau)])
    V = matrix([u(1, -1 / tau), u(3, -1 / tau)])
    D = V - N * U
    T = [abs(u(j, tau + 1) - e(KAPPA[j]) * u(j, tau)) for j in (1, 3)]
    print("  tau = %s: |U(-1/tau) - N U(tau)| = %.1e, |U(tau+1) - diag U(tau)| = %.1e, |U| = %.2f"
          % (tau, max(abs(D[0]), abs(D[1])), max(T), max(abs(U[0]), abs(U[1]))))

print("D. The period function across the positive real axis (double precision)")
LATD = {j: lattice(COSETS[j], 9000, 100) for j in (1, 3)}
ARR = {}
for j in (1, 3):
    for h in (0, 1):
        ARR[j, h] = (np.array([float(c) for c, _ in LATD[j][h]]), np.array([float(E) for _, E in LATD[j][h]]))
Nf = np.array([[float(N[0, 0]), float(N[0, 1])], [float(N[1, 0]), float(N[1, 1])]])


def F(x, lower_sign):
    """the vector F at x off the real axis: positive halves above, lower_sign * negative halves below"""
    if x.imag > 0:
        return np.array([np.sum(ARR[j, 0][0] * np.exp(2j * np.pi * ARR[j, 0][1] * x)) for j in (1, 3)])
    return lower_sign * np.array([np.sum(ARR[j, 1][0] * np.exp(-2j * np.pi * ARR[j, 1][1] * x)) for j in (1, 3)])


def Psi(x, lower_sign):
    return F(x, lower_sign) - Nf @ F(-1 / x, lower_sign) / x


nodes, weights = np.polynomial.legendre.leggauss(30)
rad = 0.5
for lower_sign, name in ((-1, "F = minus the negative halves below"), (+1, "control: plus the negative halves")):
    tot = np.zeros((3, 2), dtype=complex)
    size = 0.0
    for lo, hi in ((0.0, np.pi), (-np.pi, 0.0)):
        for t, w in zip(nodes, weights):
            th = (hi - lo) / 2 * t + (hi + lo) / 2
            x = 1 + rad * np.exp(1j * th)
            val = Psi(x, lower_sign)
            size = max(size, np.max(np.abs(val)))
            for k in range(3):
                tot[k] += w * (hi - lo) / 2 * val * (x - 1) ** k * 1j * rad * np.exp(1j * th)
    print("  %s: max |contour integral of Psi (x-1)^k|, k = 0, 1, 2: %.1e   (max |Psi| on the circle %.2f; smallest |Im x| %.4f)"
          % (name, np.max(np.abs(tot)), size, rad * np.sin(np.pi * (1 - nodes[-1]) / 2)))
