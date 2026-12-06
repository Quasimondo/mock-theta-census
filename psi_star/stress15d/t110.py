"""Round 15d, block 3: Kronecker's identity (as quoted in v102) at random arguments, and Theorem 110 (a):
u_j = (1/2 pi i) contour integral of Phi_j on |t| = r against the double sums of Lemma P80 / Theorem 94 (b), and the
residues of Phi_j at t = Q^{n+1}. Own code, mpmath 30 digits, seed 1502."""
import random
import mpmath as mp
mp.mp.dps = 30
I = mp.mpc(0, 1)
rnd = random.Random(1502)

def th(x, Q):
    return mp.qp(x, Q) * mp.qp(Q / x, Q)

worst = mp.mpf(0)
for _ in range(6):
    Q = mp.mpf(rnd.uniform(0.05, 0.6)) * mp.exp(I * rnd.uniform(-3, 3))
    aq = abs(Q)
    x = mp.mpf(rnd.uniform(aq ** 0.8, 0.85)) * mp.exp(I * rnd.uniform(-3, 3))
    y = mp.mpf(rnd.uniform(aq ** 0.8, 0.85)) * mp.exp(I * rnd.uniform(-3, 3))
    lhs = mp.mpc(0)
    for a in range(0, 1200):
        for B in range(0, 400):
            t = Q ** (a * B) * x ** a * y ** B
            lhs += t
            if abs(Q) ** (a * B) * abs(x) ** a * abs(y) ** B < mp.mpf(10) ** -35:
                break
        for B in range(1, 400):
            if a == 0:
                break
            t = Q ** (a * B) * x ** (-a) * y ** (-B)
            lhs -= t
            if abs(t) < mp.mpf(10) ** -35:
                break
        if abs(x) ** a * 1e-30 < 1e-300 and a > 50:
            pass
    rhs = mp.qp(Q) ** 2 * th(x * y, Q) / (th(x, Q) * th(y, Q))
    worst = max(worst, abs(lhs - rhs) / abs(rhs))
print("== 15d.3 Kronecker's identity, six random (Q, x, y), |Q| < |x|, |y| < 1: max rel. diff", mp.nstr(worst, 3))

def u_double(j, Q):
    qi = mp.qp(Q)
    s = mp.mpc(0)
    def ip(n):
        return 1 / mp.qp(Q, Q, n) if n >= 0 else 0
    for a in range(1, 120):
        for B in range(1, 400):
            t = Q ** (a * B) * ip(a + B - j - 1)
            s += t
            if abs(Q) ** (a * B) < mp.mpf(10) ** -35:
                break
    for a in range(0, -60, -1):
        for B in range(0, -60, -1):
            n = a + B - j - 1
            if n < 0:
                break
            s -= Q ** (a * B) * ip(n)
    return Q ** (-j) * qi * s / 2

w2 = mp.mpf(0); w3 = mp.mpf(0)
for Q in (mp.mpc("0.25", "0.15"), mp.mpc("-0.4", "0.2"), mp.mpf("0.55")):
    qi = mp.qp(Q)
    for j in (-3, -1, 0, 2):
        Phi = lambda t: -Q ** (-j) * qi ** 3 * t ** j * th(t * t, Q) / (2 * th(t, Q) ** 2 * mp.qp(t, Q))
        r = (abs(Q) + 1) / 2 if abs(Q) < 0.5 else 0.8
        integ = mp.quad(lambda ph: Phi(r * mp.exp(I * ph)) * r * mp.exp(I * ph), [0, mp.pi / 2, mp.pi, 3 * mp.pi / 2, 2 * mp.pi]) / (2 * mp.pi)
        ud = u_double(j, Q)
        w2 = max(w2, abs(integ - ud) / abs(ud))
        for n in (0, 1):
            p0 = Q ** (n + 1)
            if abs(p0) >= r:
                continue
            rr = abs(p0) * mp.mpf("0.05")
            res = mp.quad(lambda ph: Phi(p0 + rr * mp.exp(I * ph)) * rr * mp.exp(I * ph), [0, mp.pi, 2 * mp.pi]) / (2 * mp.pi)
            exp = Q ** (j * n) * Q ** (-n * (n + 1)) * mp.qp(Q, Q, n)
            w3 = max(w3, abs(res - exp) / abs(exp))
print("   Theorem 110 (a): contour integral vs double sums, 3 Q x 4 j: max rel. diff", mp.nstr(w2, 3))
print("   residues at t = Q^{n+1}, n = 0, 1: max rel. diff", mp.nstr(w3, 3))
print("15d.3 results:", worst < 1e-25 and w2 < 1e-20 and w3 < 1e-20)
