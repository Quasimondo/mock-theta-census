"""Round 13c, Priority 1: Theorem 108 of v99 (the vector U_k of Maass forms) for k = 2 and k = 3, and Lemma P79, own code from the
text of v99 (notation there): p = 2k + 3, p' = 2k + 1, components (alpha, beta), alpha odd in [1, 2k+1], beta odd in [1, 2k-1];
X = 2p n + alpha, Y = 2p' nu + beta, Q = X^2/(8p) - Y^2/(8p'),
  u_{alpha,beta}(tau) = sqrt(v) sum w(X, Y) (-1)^{n+nu} K0(2 pi |Q| v) e(Q u),
  w = 1 for p'|X| > p|Y| (there Q > 0), w = 1, 1/2 for |X| <, = |Y| (there Q < 0), w = 0 otherwise.
 a: U(tau + 1) = D U(tau), U(-1/tau) = W U(tau) at five random tau (seed 1305; one with |Re tau| near 1/2, one with Im tau near 0.5),
    relative to the largest entry; W^2 = 1, W symmetric; controls: W with sin in place of cos, D with the sign of beta^2 flipped,
    the boundary weight 1/2 replaced by 1
 b: the eigenvalue 1/4: -v^2 (u_xx + u_yy) / u by a 9-point difference (h = 1e-3, 50 digits) at two points, one component each
 c: Lemma P79 (ii) on random a (the series without completion, with the rho weights of (i)): u_{a + lambda} = (-1)^{l1+l2} u_a,
    u_{-a} = u_a, u_{a*} = u_a (a* = (a1, -a2)), and u_a = 0 for a1 or a2 in 1/2 + Z"""
import sys
import time
import random
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()
I, PI = mp.mpc(0, 1), mp.pi


def el():
    return "[%d s]" % (time.time() - T0)


def comps(k):
    return [(al, be) for al in range(1, 2 * k + 2, 2) for be in range(1, 2 * k, 2)]


def terms(k, al, be, qmax, half=Fr(1, 2)):
    """list of (Q as Fraction, coefficient) with |Q| <= qmax, coefficient = sum of w (-1)^{n+nu} over the lattice points"""
    p, pp = 2 * k + 3, 2 * k + 1
    co = {}
    Xmax = int(2 * p * (qmax ** 0.5)) + 2 * p
    Ymax = int(2 * (p * pp * qmax) ** 0.5) + 2 * pp + 2 * int(p * (qmax ** 0.5))
    for n in range(-(Xmax // (2 * p)) - 2, Xmax // (2 * p) + 3):
        X = 2 * p * n + al
        for nu in range(-(Ymax // (2 * pp)) - 2, Ymax // (2 * pp) + 3):
            Y = 2 * pp * nu + be
            if pp * abs(X) > p * abs(Y):
                w = Fr(1)
            elif abs(X) < abs(Y):
                w = Fr(1)
            elif abs(X) == abs(Y):
                w = half
            else:
                continue
            Q = Fr(X * X, 8 * p) - Fr(Y * Y, 8 * pp)
            if Q == 0 or abs(Q) > qmax:
                continue
            co[Q] = co.get(Q, 0) + w * (-1) ** ((n + nu) % 2)
    return [(Q, c) for Q, c in co.items() if c != 0]


class Vec:
    def __init__(self, k, qmax=40, half=Fr(1, 2)):
        self.k = k
        self.C = comps(k)
        self.T = {c: terms(k, c[0], c[1], qmax, half) for c in self.C}

    def __call__(self, tau):
        u, v = mp.re(tau), mp.im(tau)
        out = []
        for c in self.C:
            s = mp.mpc(0)
            for Q, co in self.T[c]:
                q = mp.mpf(Q.numerator) / Q.denominator
                s += mp.mpf(co.numerator) / co.denominator * mp.besselk(0, 2 * PI * abs(q) * v) * mp.exp(2 * PI * I * q * u)
            out.append(mp.sqrt(v) * s)
        return mp.matrix(out)


def WD(k, trig=mp.cos, flip=1):
    p, pp = 2 * k + 3, 2 * k + 1
    C = comps(k)
    n = len(C)
    W = mp.matrix(n, n)
    for i, (a, b) in enumerate(C):
        for j, (a2, b2) in enumerate(C):
            W[i, j] = 4 / mp.sqrt(p * pp) * trig(PI * a * a2 / (2 * p)) * trig(PI * b * b2 / (2 * pp))
    D = mp.diag([mp.exp(2 * PI * I * (mp.mpf(a * a) / (8 * p) - flip * mp.mpf(b * b) / (8 * pp))) for a, b in C])
    return W, D


def mx(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def part_a():
    mp.mp.dps = 30
    rng = random.Random(1305)
    taus = [mp.mpc(0.49, 0.92), mp.mpc(0.13, 0.5)]
    while len(taus) < 5:
        ph = rng.uniform(0.5, 2.6)
        r = rng.uniform(0.85, 1.2)
        taus.append(mp.mpc(r * mp.cos(ph), r * mp.sin(ph)))
    print("(a) Theorem 108: |U(-1/tau) - W U(tau)| and |U(tau+1) - D U(tau)| relative to max |u|; 30 digits, |Q| <= 40")
    for k in (2, 3):
        V = Vec(k)
        Vh = Vec(k, half=Fr(1))
        W, D = WD(k)
        Ws, _ = WD(k, trig=mp.sin)
        _, Df = WD(k, flip=-1)
        n = W.rows
        print("   k = %d: %d components, %s lattice coefficients; |W^2 - 1| = %s, |W - W^T| = %s" % (k, n, sum(len(t) for t in V.T.values()),
              mp.nstr(mx(W * W - mp.eye(n)), 3), mp.nstr(mx(W - W.T), 3)))
        nb = sum(1 for c in V.C for Q, co in V.T[c] if co.denominator == 2)
        print("        coefficients with a half weight from the boundary |X| = |Y| present: %d" % nb)
        for tau in taus:
            U0, U1, UT = V(tau), V(-1 / tau), V(tau + 1)
            sz = mx(U0)
            print("   k = %d, tau = %-15s (Im tau %s, Im(-1/tau) %s): S %s, T %s (max |u| %s); controls: sin %s, D flipped %s, weight 1 on "
                  "the boundary %s %s" % (k, mp.nstr(tau, 3), mp.nstr(mp.im(tau), 2), mp.nstr(mp.im(-1 / tau), 2),
                                          mp.nstr(mx(U1 - W * U0) / sz, 3), mp.nstr(mx(UT - D * U0) / sz, 3), mp.nstr(sz, 3),
                                          mp.nstr(mx(U1 - Ws * U0) / sz, 3), mp.nstr(mx(UT - Df * U0) / sz, 3),
                                          mp.nstr(mx(Vh(-1 / tau) - W * Vh(tau)) / sz, 3), el()))
            sys.stdout.flush()


def part_b():
    mp.mp.dps = 50
    print("\n(b) eigenvalue: -v^2 (u_xx + u_yy)/u by central differences of order 8 (h = 1e-3), 50 digits")
    c8 = [mp.mpf(-205) / 72, mp.mpf(8) / 5, mp.mpf(-1) / 5, mp.mpf(8) / 315, mp.mpf(-1) / 560]
    for k, tau, idx in ((2, mp.mpc(0.21, 0.83), 1), (3, mp.mpc(-0.37, 1.1), 4)):
        V = Vec(k, qmax=60)
        h = mp.mpf("1e-3")

        def f(t):
            return V(t)[idx]
        lap = c8[0] * 2 * f(tau)
        for j in range(1, 5):
            lap += c8[j] * (f(tau + j * h) + f(tau - j * h) + f(tau + I * j * h) + f(tau - I * j * h))
        lap /= h * h
        lam = -mp.im(tau) ** 2 * lap / f(tau)
        print("   k = %d, component %s, tau = %s: eigenvalue %s (1/4 = 0.25) %s" % (k, V.C[idx], mp.nstr(tau, 3), mp.nstr(lam, 15), el()))


def u_general(k, a1, a2, tau, R=30):
    """e(-(a1 - a2)/2) Phi_{a,b}(tau) with the rho weights of Lemma P79 (i), b = (1/(2p), 1/(2p')), exact rational a"""
    p, pp = 2 * k + 3, 2 * k + 1
    u, v = mp.re(tau), mp.im(tau)
    b = (Fr(1, 2 * p), Fr(1, 2 * pp))
    s = mp.mpc(0)
    for n in range(-R, R + 1):
        for nu in range(-R, R + 1):
            r1, r2 = n + a1, nu + a2
            Q = Fr(p, 2) * r1 * r1 - Fr(pp, 2) * r2 * r2
            if Q == 0:
                continue
            if Q > 0:
                w = 1 if abs(r1) > abs(r2) else 0
            else:
                w = Fr(1) if abs(p * r1) < abs(pp * r2) else (Fr(1, 2) if abs(p * r1) == abs(pp * r2) else 0)
            if w == 0:
                continue
            B = p * r1 * b[0] - pp * r2 * b[1]
            ph = B - (a1 - a2) / 2
            q = mp.mpf(Q.numerator) / Q.denominator
            s += mp.mpf(Fr(w).numerator) / Fr(w).denominator * mp.exp(2 * PI * I * (mp.mpf(ph.numerator) / ph.denominator + q * u)) * \
                mp.besselk(0, 2 * PI * abs(q) * v)
    return mp.sqrt(v) * s


def part_c():
    mp.mp.dps = 25
    rng = random.Random(7)
    tau = mp.mpc(0.17, 1.05)
    print("\n(c) Lemma P79 (ii) for the uncompleted series at random rational a (k = 2, 3), tau = %s, lattice |n|, |nu| <= 30" % mp.nstr(tau, 3))
    for k in (2, 3):
        for _ in range(3):
            a1, a2 = Fr(rng.randint(1, 97), 101), Fr(rng.randint(1, 89), 103)
            base = u_general(k, a1, a2, tau)
            l1, l2 = rng.randint(-2, 2), rng.randint(-2, 2)
            sh = u_general(k, a1 + l1, a2 + l2, tau)
            neg = u_general(k, -a1, -a2, tau)
            star = u_general(k, a1, -a2, tau)
            print("   k = %d, a = (%s, %s): |u_{a+(%d,%d)} - (-1)^{..} u_a| %s, |u_{-a} - u_a| %s, |u_{a*} - u_a| %s (|u_a| %s) %s" %
                  (k, a1, a2, l1, l2, mp.nstr(abs(sh - (-1) ** ((l1 + l2) % 2) * base), 3), mp.nstr(abs(neg - base), 3),
                   mp.nstr(abs(star - base), 3), mp.nstr(abs(base), 3), el()))
        for a1, a2 in ((Fr(1, 2), Fr(1, 3)), (Fr(2, 7), Fr(1, 2)), (Fr(3, 2), Fr(5, 11))):
            print("   k = %d, a = (%s, %s): |u_a| = %s" % (k, a1, a2, mp.nstr(abs(u_general(k, a1, a2, tau)), 3)))


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c}[sys.argv[1]]()
