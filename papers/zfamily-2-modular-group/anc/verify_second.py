"""Checks for Section 9 of Part II (the second variable; lines that do not pass through 0), with mpmath (30 digits).

A point is P = (a, c0, x); kappa = c0 + x/2, a1 = a - c0, y = -q e^(2 pi i c0), w~ = e^(2 pi i c0/x),
T = e^(pi i (2a - 1)/x). The kernel integral J_k is taken over a line of direction e^(-i delta) and height h0 that
passes between the kernel poles s_(k-1) and s_k and above -c_b; among the directions with a wide window of heights
the program takes the one with the fastest decay and puts the line in the middle (uniform break points).
 1. Lemma 9.1 (i): for random kappa, x a line admissible for the strip k is found by the search exactly when
    kappa + k x is outside the sector Xi(x) (200 samples; samples closer than 0.02 to the boundary are skipped).
 2. Theorem 9.3, k = 0: c0 = 0.07 - 0.04 i (line through 0 admissible); kappa = 0 (y = -q^(1/2), the fixed point of
    the inversion); kappa = 1/2 (y = q^(1/2)); and c0 = 0.4 + 0.3 i.
 3. Theorem 9.3 with k = 1 and k = -1 at kappa = 0.2 + 0.1 i (the sums over n >= 1 and n >= -1).
 4. Proposition 9.4: at kappa = -1.1 x - 1, which lies in A_2 and not in A_1, the function J(P) defined with k = 2
    satisfies the formula (ii).
Usage: python3 verify_second.py        (about 1.5 minutes)
"""
import random
import mpmath as mp
mp.mp.dps = 30
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, err, tol=mp.mpf(10) ** -20):
    global fails
    ok = err < tol; fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + "  (largest error %s)" % mp.nstr(err, 3), flush=True)
class Setting:
    def __init__(self, x, delta):
        self.x = mp.mpc(x); self.b = mp.sqrt(self.x); self.delta = mp.mpf(delta)
        self.q = mp.exp(2 * pi * I1 * self.x); self.p = mp.exp(-pi * I1 / self.x); self.t = -2 * pi * I1 * self.x
        self.cb = I1 * (self.b + 1 / self.b) / 2
        self.P = mp.qp(-self.q, self.q) / (self.b * self.qpow(mp.mpf(1) / 8) * mp.qp(self.p, self.p ** 2))
        self.c = mp.exp(-pi * I1 / 4) / mp.sqrt(2) * self.qpow(-mp.mpf(1) / 24) * self.ppow(mp.mpf(1) / 12)
        assert 0 < self.delta < pi / 2 - mp.arg(self.b)
    def qpow(self, al): return mp.exp(2 * pi * I1 * self.x * al)
    def ppow(self, al): return mp.exp(-pi * I1 * al / self.x)
    def Phi(self, y):
        return mp.qp(-self.qpow(0.5) * mp.exp(2 * pi * self.b * y), self.q) / mp.qp(-self.p * mp.exp(2 * pi * y / self.b), self.p ** 2)
    def line(self, f, R=14):
        d = mp.exp(-I1 * self.delta)
        return d * mp.quad(lambda r: f(d * r), mp.linspace(-R, R, 29))
    def I(self, u): return self.line(lambda y: mp.exp(-pi * I1 * y * y + 2 * pi * u * y) / self.Phi(y))
    def J(self, u): return self.line(lambda y: mp.exp(-pi * I1 * y * y + 2 * pi * u * y) / (self.Phi(y) * (1 + mp.exp(2 * pi * y / self.b))))
    def D(self, u):
        tot = mp.mpc(0)
        for k in range(0, 60):
            tk = mp.exp(pi * I1 * u * self.b * k) * self.qpow(mp.mpf(k * k) / 4) / mp.qp(self.q, self.q, k)
            if abs(tk) < mp.mpf(10) ** -45 and k > 5: break
            for n in range(0, 60):
                tn = mp.exp(pi * I1 * u * n / self.b) * self.ppow(mp.mpf(n * n) / 2 + n) / mp.qp(self.p ** 2, self.p ** 2, n)
                tot += (-1) ** (k * n + n) * tk * tn
                if abs(tn) < mp.mpf(10) ** -45 and n > 5: break
        return tot
    def Iser(self, u): return self.c * mp.exp(-pi * I1 * u * u / 2) * self.D(u)
    def F(self, z): return mp.nsum(lambda n: z ** n * self.q ** (n * (n + 1) / 2) * mp.qp(-self.q, self.q, int(n)), [0, mp.inf])
    def Fc(self, v): return mp.nsum(lambda n: v ** n * self.q ** (n * n + n) / mp.qp(-self.q, self.q, int(n)), [0, mp.inf])
    def W(self, T): return mp.nsum(lambda k: (-T) ** k * self.p ** (k * k + k) * mp.qp(self.p, self.p ** 2, int(k)), [0, mp.inf])
    def G0(self, T): return mp.nsum(lambda k: T ** (-k) * self.p ** (2 * k * k + k) / mp.qp(self.p, self.p ** 2, int(k)), [0, mp.inf])
    def G1(self, T): return mp.nsum(lambda k: T ** (-k) * self.p ** (2 * k * k + 3 * k) / mp.qp(self.p, self.p ** 2, int(k) + 1), [0, mp.inf])
    def H(self, y, nome, quarter):                           # sum y^m nome^(m^2/4)/(nome; nome)_m, quarter = nome^(1/4)
        return mp.nsum(lambda m: y ** m * quarter ** (m * m) / mp.qp(nome, nome, int(m)), [0, mp.inf])
def Hq(S, y): return S.H(y, S.q, S.qpow(mp.mpf(1) / 4))                           # H(y; q), q^(1/4) = e^(pi i x/2)
def Hp(S, y): return S.H(y, S.p ** 2, S.ppow(mp.mpf(1) / 2))                      # H(y; p^2), (p^2)^(1/4) = p^(1/2)
def ev(f, y): return (f(y) + f(-y)) / 2
def od(f, y): return (f(y) - f(-y)) / 2
def frames(S, a):
    x, q, p = S.x, S.q, S.p
    ze = mp.exp(pi * I1 * a); z = ze ** 2; zt = mp.exp(pi * I1 * a / x); T = p * zt ** 2
    mu = S.qpow(-mp.mpf(3) / 4) / ze; qh = S.qpow(mp.mpf(1) / 2); ph = S.ppow(mp.mpf(1) / 2)
    J = mp.matrix([[1, S.F(z), S.F(z * q)], [0, Hq(S, ze), mu * Hq(S, ze * qh)], [0, Hq(S, -ze), -mu * Hq(S, -ze * qh)]])
    hp = lambda y: Hp(S, y)
    Jt = mp.matrix([[1, p * T * S.W(p * p * T), -S.W(T)],
                    [0, ev(hp, zt * p * p), od(hp, zt * p) / (zt * ph)],
                    [0, od(hp, zt * p * p), ev(hp, zt * p) / (zt * ph)]])
    delta = I1 * S.P * S.c * mp.exp(-pi * I1 * a - pi * I1 * a * a / (2 * x))
    return J, Jt, delta, mu, zt, ph
def Smat(S, a):
    x, b = S.x, S.b
    def col(aa):
        pre = I1 * S.P * mp.exp(-pi * I1 * aa)
        return pre * S.J(aa / b), pre * S.I(aa / b), pre * S.I((aa - 1) / b)
    c1 = col(a); c2 = col(a + x)
    return mp.matrix([[1, c1[0], c2[0]], [0, c1[1], c2[1]], [0, c1[2], c2[2]]])
def mdiff(A, B): return max(abs(A[i, j] - B[i, j]) for i in range(3) for j in range(3))

class SettingAny(Setting):
    """x in the cut plane, Im x != 0."""
    def __init__(self, x, delta):
        self.x = mp.mpc(x); self.b = mp.sqrt(self.x); self.delta = mp.mpf(delta)
        self.q = mp.exp(2 * pi * I1 * self.x); self.p = mp.exp(-pi * I1 / self.x)
        self.P = self.qpow(-mp.mpf(1) / 6) * self.ppow(-mp.mpf(1) / 24) / (mp.sqrt(2) * self.b)
        self.c = mp.exp(-pi * I1 / 4) / mp.sqrt(2) * self.qpow(-mp.mpf(1) / 24) * self.ppow(mp.mpf(1) / 12)
        assert 0 < self.delta < pi / 2 - abs(mp.arg(self.b)) and self.x.imag != 0
    def Phi(self, y):
        if self.x.imag > 0: return Setting.Phi(self, y)
        return mp.qp(-mp.exp(pi * I1 / self.x) * mp.exp(2 * pi * y / self.b), mp.exp(2 * pi * I1 / self.x)) / mp.qp(-mp.exp(-pi * I1 * self.x) * mp.exp(2 * pi * self.b * y), mp.exp(-2 * pi * I1 * self.x))

def Fy(z, y, q): return mp.nsum(lambda n: z ** n * q ** (n * (n + 1) / 2) * mp.qp(y, q, int(n)), [0, mp.inf])
def poch(y, q, n):
    if n >= 0: return mp.qp(y, q, n)
    return 1 / mp.fprod(1 - y * q ** j for j in range(n, 0))
class Point:
    def __init__(self, a, c0, x):
        self.a = mp.mpc(a); self.c0 = mp.mpc(c0); self.x = mp.mpc(x); x = self.x
        self.S = SettingAny(x, mp.mpf("0.3")) if abs(mp.arg(mp.sqrt(x))) < pi / 2 - mp.mpf("0.35") else SettingAny(x, mp.mpf("0.6") * (pi / 2 - abs(mp.arg(mp.sqrt(x)))))
        S = self.S; self.b = S.b; self.kappa = self.c0 + x / 2; self.a1 = self.a - self.c0
        self.q = S.q; self.p = S.p; self.z = mp.exp(2 * pi * I1 * self.a); self.y = -self.q * mp.exp(2 * pi * I1 * self.c0)
        self.wt = mp.exp(2 * pi * I1 * self.c0 / x); self.T = mp.exp(pi * I1 * (2 * self.a - 1) / x)
        self.nu = I1 * S.Phi(I1 * self.kappa / self.b) / (self.b * S.qpow(mp.mpf(1) / 8)) * mp.exp(-pi * I1 * self.a) * mp.exp(pi * I1 * self.c0 ** 2 / x - 2 * pi * I1 * self.a * self.c0 / x)
    def t(self, n): return self.z ** n * self.q ** (mp.mpf(n * (n + 1)) / 2) * poch(self.y, self.q, n)
def window(kappa, x, k, delta):
    b = mp.sqrt(x); h = lambda s: (s * mp.exp(I1 * delta)).imag
    cb = I1 * (b + 1 / b) / 2
    lo = max(h(I1 * (kappa + (k - 1) * x) / b), h(-cb)); hi = h(I1 * (kappa + k * x) / b)
    return lo, hi
def best_line(kappa, x, k, n=60):
    """(width, delta, h0) of a line admissible for the strip k, or None. Among the directions whose window of
    heights is at least half as wide as the widest one, the direction with the largest sin(2 delta) is taken:
    the integrand decays like exp(-pi sin(2 delta) r^2) along the line, and a very small delta makes the
    quadrature lose all digits."""
    beta = abs(mp.arg(mp.sqrt(x))); cand = []
    for i in range(1, n):
        delta = (pi / 2 - beta) * i / n
        lo, hi = window(kappa, x, k, delta)
        if hi > lo: cand.append((hi - lo, delta, (lo + hi) / 2))
    if not cand: return None
    wmax = max(c[0] for c in cand)
    return max((c for c in cand if c[0] >= wmax / 2), key=lambda c: mp.sin(2 * c[1]))
def Jk(Pt, k, v):
    S = Pt.S; width, delta, h0 = best_line(Pt.kappa, Pt.x, k)
    assert width > mp.mpf("0.05"), "window of heights too narrow"
    d = mp.exp(-I1 * delta); s0 = I1 * d * h0
    R = 14 * mp.sqrt(mp.sin(mp.mpf("0.6")) / mp.sin(2 * delta)) + abs(s0); n = int(2 * R) + 1
    f = lambda s: mp.exp(-pi * I1 * s * s + 2 * pi * v * s) / (S.Phi(s) * (1 + mp.exp(2 * pi * s / S.b) / Pt.wt))
    return d * mp.quad(lambda r: f(s0 + d * r), mp.linspace(-R, R, n + 1))
def rhs(Pt, k):
    S = Pt.S; b = Pt.b; p = Pt.p
    F1 = Fy(-Pt.T, Pt.wt * p, p * p); F2 = Fy(-p * p * Pt.T, Pt.wt * p, p * p)
    return Pt.nu * (Jk(Pt, k, Pt.a1 / b) - Pt.wt * S.I((Pt.a1 - 1) / b) * F1 + Pt.wt * p * Pt.T * S.I(Pt.a1 / b) * F2)
def lhs(Pt, k):
    full = Fy(Pt.z, Pt.y, Pt.q)
    if k >= 0: return full - sum(Pt.t(n) for n in range(0, k))
    return full + sum(Pt.t(n) for n in range(k, 0))

# ---- 1
random.seed(7); bad = 0; used = 0
for i in range(200):
    x = mp.mpc(random.uniform(-1, 1), random.uniform(0.1, 1.2)); kappa = mp.mpc(random.uniform(-3, 3), random.uniform(-3, 3)); k = random.randint(-1, 2)
    beta = mp.arg(mp.sqrt(x)); u = kappa + k * x + (x + 1) / 2
    phi = mp.arg(u) % (2 * pi); lo = pi / 2 + beta; hi = pi + beta + abs(beta)
    dist = min(abs(phi - lo), abs(phi - hi)) * abs(u)
    if dist < mp.mpf("0.02") or abs(u) < mp.mpf("0.02"): continue
    used += 1; inside = lo <= phi <= hi; found = best_line(kappa, x, k, 400) is not None
    bad += (found == inside)
report("1. Lemma 9.1 (i): a line exists exactly outside the sector (%d samples)" % used, mp.mpf(bad))

# ---- 2
x = mp.mpc("0.2", "0.6"); a = mp.mpc("0.3", "0.1"); e = mp.mpf(0)
for c0 in (mp.mpc("0.07", "-0.04"), -x / 2, mp.mpf(1) / 2 - x / 2, mp.mpc("0.4", "0.3")):
    Pt = Point(a, c0, x); d = abs(lhs(Pt, 0) - rhs(Pt, 0)); e = max(e, d)
    print("    c0 = %s  kappa = %s  difference %s" % (mp.nstr(c0, 4), mp.nstr(Pt.kappa, 4), mp.nstr(d, 3)), flush=True)
report("2. Theorem 9.3 with k = 0 at four values of the second variable", e)

# ---- 3
Pt = Point(a, mp.mpc("0.2", "0.1") - x / 2, x)
report("3. Theorem 9.3 with k = 1 and k = -1", max(abs(lhs(Pt, 1) - rhs(Pt, 1)), abs(lhs(Pt, -1) - rhs(Pt, -1))))

# ---- 4
kappa = -mp.mpf("1.1") * x - 1; Pt = Point(a, kappa - x / 2, x)
assert best_line(kappa, x, 0, 400) is None and best_line(kappa, x, 1, 400) is None and best_line(kappa, x, 2, 400) is not None
S = Pt.S; b = Pt.b; p = Pt.p
Jc = Pt.nu * Jk(Pt, 2, Pt.a1 / b) + Pt.t(0) + Pt.t(1)
F1 = Fy(-Pt.T, Pt.wt * p, p * p); F2 = Fy(-p * p * Pt.T, Pt.wt * p, p * p)
val = Jc - Pt.wt * F1 * Pt.nu * S.I((Pt.a1 - 1) / b) + Pt.wt * p * Pt.T * F2 * Pt.nu * S.I(Pt.a1 / b)
report("4. Proposition 9.4 (ii) at a point of A_2 outside A_1", abs(val - Fy(Pt.z, Pt.y, Pt.q)))
print("failures:", fails)
