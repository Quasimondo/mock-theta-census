"""Round 13a, Priority 3: Theorem 119 of v108 (Observation M16), own code from the text of v99, v106, v108.
m(z) is built from the DEFINITION (not from the simplification m = C theta/eta of the proof): for the six components a = (alpha, beta)
of k = 2 (F1(2,l) -> (5, beta), A3(2,l) -> (3, beta), F3(2,l) -> (1, beta), beta = 3 for l = 1, 1 for l = 2),
  m_{a,(3,1)} = -eps_a e((Q1(3,1) - Q2(a)) z) A*_a(Q),  m_{a,(1,1)} = -eps_a e((Q1(1,1) + 1 - Q2(a)) z) B*_a(Q),
with (Q)_inf A*, (Q)_inf B* the theta series f(a) of the tables of v106 (Theorems 116, 117), eps_a = -1 for alpha = 5, +1 otherwise,
Q_k(a) = alpha^2/(8p) - beta^2/(8p'), p = 2k + 3, p' = 2k + 1, W_k = (4/sqrt(p p')) cos(pi alpha alpha'/(2p)) cos(pi beta beta'/(2p')),
D_k = diag(e(-Q_k(a))). (Q)_inf = prod (1 - Q^n) directly (not the pentagonal series).
 a: |m(z) W1 - W2 m(-1/z)| and |m(z+1) - D2 m(z) D1^{-1}| (largest entry, and relative to the largest entry of m) at six new points,
    two with Im z <= 0.1, one with |Re z| > 3; 40 digits (50 at the points near the axis); controls: W2 with two rows exchanged,
    eps_a omitted
 b: the two classical formulas of the proof: eta(-1/z) = sqrt(z/i) eta(z) and theta_a(-1/z) = sqrt(z/i) sum_k S_ak theta_k(z),
    S_ak = (2/sqrt35) cos(pi a k/70), for all 17 odd a < 35, at two points; S^2 = 1"""
import sys
import time
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()
I, PI = mp.mpc(0, 1), mp.pi


def el():
    return "[%d s]" % (time.time() - T0)


def e(x):
    return mp.exp(2 * PI * I * x)


def Qk(k, a):
    p, pp = 2 * k + 3, 2 * k + 1
    return Fr(a[0] ** 2, 8 * p) - Fr(a[1] ** 2, 8 * pp)


def W(k, comps):
    p, pp = 2 * k + 3, 2 * k + 1
    n = len(comps)
    M = mp.matrix(n, n)
    for i, (al, be) in enumerate(comps):
        for j, (al2, be2) in enumerate(comps):
            M[i, j] = 4 / mp.sqrt(p * pp) * mp.cos(PI * al * al2 / (2 * p)) * mp.cos(PI * be * be2 / (2 * pp))
    return M


C1 = [(3, 1), (1, 1)]
C2 = [(5, 3), (5, 1), (3, 3), (3, 1), (1, 3), (1, 1)]
# (Q)_inf A*, (Q)_inf B*: lists of (sign, shift, a) for f(a)
TAB = {(5, 3): ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]),          # F1 l=1
       (5, 1): ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),          # F1 l=2
       (1, 3): ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]),           # F3 l=1
       (1, 1): ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)]),           # F3 l=2
       (3, 3): ([(1, 0, 9), (1, 1, 19)], [(-1, -1, 5)]),            # A3 l=1 (Theorem 117)
       (3, 1): ([(-1, 0, 5)], [(1, 1, 23), (1, 3, 33)])}            # A3 l=2


def fser(a, Q):
    s, n = mp.mpc(0), 0
    while True:
        t = mp.mpc(0)
        for ss in ((0,) if n == 0 else (n, -n)):
            t += (-1) ** (ss % 2) * Q ** ((35 * ss * ss + a * ss) // 2)
        s += t
        if n > 2 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        n += 1


def poch_inf(Q):
    p, n = mp.mpc(1), 1
    while True:
        t = Q ** n
        p *= 1 - t
        if abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return p
        n += 1


def mmat(z, eps=True):
    Q = e(z)
    qi = poch_inf(Q)
    M = mp.matrix(6, 2)
    for i, a in enumerate(C2):
        ea = (-1 if a[0] == 5 else 1) if eps else 1
        for j, (col, extra) in enumerate(((C1[0], 0), (C1[1], 1))):
            val = mp.mpc(0)
            for sg, shf, aa in TAB[a][j]:
                val += sg * Q ** shf * fser(aa, Q)
            val /= qi
            x = Qk(1, col) + extra - Qk(2, a)
            M[i, j] = -ea * e(mp.mpf(x.numerator) / x.denominator * z) * val
    return M


def maxabs(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def mats():
    W1, W2 = W(1, C1), W(2, C2)
    D1 = mp.diag([e(-mp.mpf(Qk(1, a).numerator) / Qk(1, a).denominator) for a in C1])
    D2 = mp.diag([e(-mp.mpf(Qk(2, a).numerator) / Qk(2, a).denominator) for a in C2])
    W2p = W2.copy()
    for j in range(6):
        W2p[2, j], W2p[3, j] = W2[3, j], W2[2, j]
    return W1, W2, D1, D2, W2p


def part_a():
    mp.mp.dps = 50
    W1, W2, D1, D2, W2p = mats()
    print("(a) Theorem 119: largest entry of m(z) W1 - W2 m(-1/z) and of m(z+1) - D2 m(z) D1^-1, relative to the largest entry of m")
    print("    |W1^2 - 1| = %s, |W2^2 - 1| = %s (50 digits)" % (mp.nstr(maxabs(W1 * W1 - mp.eye(2)), 3), mp.nstr(maxabs(W2 * W2 - mp.eye(6)), 3)))
    for z, dps in ((mp.mpc(0.37, 0.05), 50), (mp.mpc(-0.81, 0.08), 50), (mp.mpc(3.4, 0.6), 40), (mp.mpc(-0.12, 1.3), 40),
                   (mp.mpc(0.55, 0.3), 40), (mp.mpc(-0.4, 0.45), 40)):
        mp.mp.dps = dps
        W1, W2, D1, D2, W2p = mats()
        z = mp.mpc(z)
        m0, m1, mT = mmat(z), mmat(-1 / z), mmat(z + 1)
        size = maxabs(m0)
        S = maxabs(m0 * W1 - W2 * m1) / size
        Tt = maxabs(mT - D2 * m0 * D1 ** -1) / size
        c1 = maxabs(m0 * W1 - W2p * m1) / size
        c2 = maxabs(mmat(z, False) * W1 - W2 * mmat(-1 / z, False)) / maxabs(mmat(z, False))
        print("   z = %-15s (Im z = %s, Im(-1/z) = %s, %d digits): S %s, T %s; |m| = %s; controls: W2 rows (3,3),(3,1) exchanged %s, "
              "without eps_a %s %s" % (mp.nstr(z, 3), mp.nstr(mp.im(z), 2), mp.nstr(mp.im(-1 / z), 2), dps, mp.nstr(S, 3), mp.nstr(Tt, 3),
                                       mp.nstr(size, 3), mp.nstr(c1, 3), mp.nstr(c2, 3), el()))
        sys.stdout.flush()


def theta_a(a, z):
    s, n = mp.mpc(0), 0
    while True:
        t = mp.mpc(0)
        for ss in ((0,) if n == 0 else (n, -n)):
            t += (-1) ** (ss % 2) * e(z * mp.mpf((70 * ss + a) ** 2) / 280)
        s += t
        if n > 2 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        n += 1


def eta(z):
    return e(z / 24) * poch_inf(e(z))


def part_b():
    mp.mp.dps = 40
    print("\n(b) the classical formulas of the proof (40 digits)")
    S = mp.matrix(17, 17)
    ks = list(range(1, 35, 2))
    for i, a in enumerate(ks):
        for j, k in enumerate(ks):
            S[i, j] = 2 / mp.sqrt(35) * mp.cos(PI * a * k / 70)
    print("   |S^2 - 1| = %s" % mp.nstr(maxabs(S * S - mp.eye(17)), 3))
    for z in (mp.mpc(0.31, 0.22), mp.mpc(-1.7, 0.4)):
        r = mp.sqrt(z / I)
        de = abs(eta(-1 / z) - r * eta(z)) / abs(eta(z))
        th = [theta_a(k, z) for k in ks]
        worst = mp.mpf(0)
        for i, a in enumerate(ks):
            lhs = theta_a(a, -1 / z)
            rhs = r * sum(S[i, j] * th[j] for j in range(17))
            worst = max(worst, abs(lhs - rhs))
        worst /= max(abs(t) for t in th)
        print("   z = %s: eta(-1/z) vs sqrt(z/i) eta(z): %s; theta_a(-1/z) vs sqrt(z/i) S theta(z), worst of 17 relative to max |theta_k(z)|: %s %s" % (mp.nstr(z, 3),
              mp.nstr(de, 3), mp.nstr(worst, 3), el()))


if __name__ == "__main__":
    {"a": part_a, "b": part_b}[sys.argv[1]]()
