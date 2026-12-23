"""Independent check of Section 11 of the z-family paper, Part I (Theorem 2.6, the classical
points), by Claude Opus 5.5.  Nothing is imported from anc/.

At two points x in the upper half-plane: every displayed identity of Section 11 from the
series; the state integrals I(0), I(1/b), I(b), I(b+1/b) and the kernel integrals J(1/b),
J(b+1/b) by quadrature along L with Phi_b from its products (not from Theorem 2.2); the four
laws (ii); the Mordell integrals (iii); Watson's relations, (11.x) R34 and the chi-law as
quoted; the matrix identity of Lemma 11.2 exactly over Q(omega) (sympy, cyclotomic reduction).
"""
import mpmath as mp, sympy as sp, sys
mp.mp.dps = 25
ok_all = True
def rep(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else "")); sys.stdout.flush()

def poch(a, q, n):
    r = mp.mpf(1)
    for k in range(n):
        r *= 1 - a * q ** k
    return r
def pinf(a, q, tol=mp.mpf(10) ** -30):
    r = mp.mpf(1); k = 0
    while True:
        term = a * q ** k
        r *= 1 - term
        if abs(term) < tol and k > 5:
            return r
        k += 1
def ssum(f, N=400):
    s = 0
    for n in range(N):
        t = f(n); s += t
        if n > 8 and abs(t) < mp.mpf(10) ** -30:
            break
    return s

G = lambda y: ssum(lambda n: y ** (n * n) / poch(y, y, n))
Hh = lambda y: ssum(lambda n: y ** (n * n + n) / poch(y, y, n))
phi0 = lambda y: ssum(lambda n: y ** (n * n) * poch(-y, y * y, n))
phi1 = lambda y: ssum(lambda n: y ** ((n + 1) ** 2) * poch(-y, y * y, n))
F0 = lambda y: ssum(lambda n: y ** (2 * n * n) / poch(y, y * y, n))
F1 = lambda y: ssum(lambda n: y ** (2 * n * n + 2 * n) / poch(y, y * y, n + 1))
f0 = lambda y: ssum(lambda n: y ** (n * n) / poch(-y, y, n))
f1 = lambda y: ssum(lambda n: y ** (n * n + n) / poch(-y, y, n))
psi0 = lambda y: ssum(lambda n: y ** ((n + 1) * (n + 2) // 2) * poch(-y, y, n))
psi1 = lambda y: ssum(lambda n: y ** (n * (n + 1) // 2) * poch(-y, y, n))
chi0 = lambda y: ssum(lambda n: y ** n / poch(y ** (n + 1), y, n))
chi1 = lambda y: ssum(lambda n: y ** n / poch(y ** (n + 1), y, n + 1))

# --- Lemma 11.2: the matrix identity, exactly
w = sp.symbols('w')
cyc = sp.cyclotomic_poly(60, w)
def red(e):
    return sp.rem(sp.expand(e), cyc, w)
I_ = w ** 15
s1 = (w ** 6 - w ** 54) / (2 * I_)        # w^-6 = w^54
s2 = (w ** 12 - w ** 48) / (2 * I_)
sq5 = 4 * s1 * s2
# work with 2/sqrt5 * M ; compare sqrt5^2 = 5 first
rep("Lemma 11.2: sqrt5 = 4 s1 s2 squares to 5 in Q(omega)", red(sp.cancel(sq5 ** 2 * (2 * I_) ** 4) - 5 * (2 * I_) ** 4) == 0)
T = sp.Matrix([[w ** 59, 0], [0, w ** 11]])
S0 = sp.Matrix([[s2, s1], [s1, -s2]])     # S = (2/sqrt5) S0
lhs = T * S0 * T ** 2 * S0                 # = (5/4) * T S T^2 S
rhs = sp.Matrix([[s1, s2 * w ** 54], [s2 * w ** 6, -s1]]) * sq5 / 2   # (5/4)*(2/sqrt5) = sqrt5/2
okm = all(red(sp.numer(sp.together(sp.expand(lhs[i, j] - rhs[i, j])))) == 0 for i in range(2) for j in range(2))
rep("Lemma 11.2: T S T^2 S = (2/sqrt5)[[s1, s2 w^-6],[s2 w^6, -s1]] exactly", okm)
S2 = S0 * S0
okS = all(red(sp.numer(sp.together(sp.expand(S2[i, j] * 4 - (sq5 ** 2 if i == j else 0))))) == 0 for i in range(2) for j in range(2))
rep("Lemma 11.2: S^2 = 1", okS)

def check_at(x):
    print("== x =", x)
    x = mp.mpc(x)
    q = mp.exp(2j * mp.pi * x); p = mp.exp(-1j * mp.pi / x); t = -2j * mp.pi * x
    b = mp.sqrt(x); r = mp.exp(-1j * mp.pi / (2 * x))
    qa = lambda al: mp.exp(2j * mp.pi * x * al)
    pa = lambda al: mp.exp(-1j * mp.pi * al / x)
    ra = lambda al: pa(al / 2)
    S1 = mp.sin(mp.pi / 5); S2v = mp.sin(2 * mp.pi / 5)
    cp = mp.sqrt(mp.pi * (5 + mp.sqrt(5)) / (10 * t)); cm = mp.sqrt(mp.pi * (5 - mp.sqrt(5)) / (10 * t))
    rep("c+ = (pi/t)^1/2 (2/sqrt5) s2, c- = ... s1",
        abs(cp - mp.sqrt(mp.pi / t) * 2 / mp.sqrt(5) * S2v) < 1e-20 and abs(cm - mp.sqrt(mp.pi / t) * 2 / mp.sqrt(5) * S1) < 1e-20)
    # dual series
    W = lambda T_: ssum(lambda k: (-T_) ** k * p ** (k * k + k) * poch(p, p * p, k))
    G0 = lambda T_: ssum(lambda k: T_ ** (-k) * p ** (2 * k * k + k) / poch(p, p * p, k))
    G1 = lambda T_: ssum(lambda k: T_ ** (-k) * p ** (2 * k * k + 3 * k) / poch(p, p * p, k + 1))
    d = max(abs(W(1 / p) - phi0(-p)), abs(p * W(p) + phi1(-p)), abs(G0(p) - F0(p)), abs(G1(p) - F1(p)))
    rep("(11.1) special values of the dual series", d < 1e-20)
    # Slater / Rogers identities at a test point y
    y = q
    ids = [
        (ssum(lambda n: y ** (n * n) / poch(y ** 4, y ** 4, n)), G(y) / pinf(-y ** 2, y ** 2)),
        (ssum(lambda n: y ** (n * n + 2 * n) / poch(y ** 4, y ** 4, n)), Hh(y) / pinf(-y ** 2, y ** 2)),
        (ssum(lambda m: y ** (m * m) / poch(y, y, 2 * m)), G(y ** 4) / pinf(y, y ** 2)),
        (ssum(lambda m: y ** (m * m + m) / poch(y, y, 2 * m + 1)), Hh(-y) / pinf(y, y ** 2)),
        (ssum(lambda m: y ** (m * m + m) / poch(y, y, 2 * m)), G(-y) / pinf(y, y ** 2)),
        (ssum(lambda m: y ** (m * m + 2 * m) / poch(y, y, 2 * m + 1)), Hh(y ** 4) / pinf(y, y ** 2)),
    ]
    rep("(11.2)-(11.4): the six Rogers identities", max(abs(u - v) for u, v in ids) < 1e-20)
    # Casoratian
    Q = p * p; Q4 = mp.exp(-1j * mp.pi / (2 * x))  # Q^{1/4} = p^{1/2}
    Hq = lambda yy: ssum(lambda m: yy ** m * Q4 ** (m * m) / poch(Q, Q, m))
    rep("Lemma 11.1 (Casoratian = 2)", abs(Hq(1) * Hq(-Q4 ** 2) + Hq(-1) * Hq(Q4 ** 2) - 2) < 1e-20)
    # (Q1) at tau = x
    om = mp.exp(2j * mp.pi / 60)
    gfr = lambda tau: mp.exp(-2j * mp.pi * tau / 60) * G(mp.exp(2j * mp.pi * tau))
    hfr = lambda tau: mp.exp(22j * mp.pi * tau / 60) * Hh(mp.exp(2j * mp.pi * tau))
    tau = mp.mpc(0.1, 0.9)
    d1 = abs(gfr(tau + 1) - gfr(tau) / om) + abs(hfr(tau + 1) - om ** 11 * hfr(tau))
    d2 = abs(gfr(-1 / tau) - 2 / mp.sqrt(5) * (S2v * gfr(tau) + S1 * hfr(tau))) + \
        abs(hfr(-1 / tau) - 2 / mp.sqrt(5) * (S1 * gfr(tau) - S2v * hfr(tau)))
    rep("(11.5) both rules of (Q1)", d1 < 1e-20 and d2 < 1e-20)
    # Lemma 11.2
    k = 2 / mp.sqrt(5)
    L1 = [G(q ** 4), qa(mp.mpf(1) / 15) * k * (S2v * ra(-mp.mpf(1) / 60) * G(r) + S1 * ra(mp.mpf(11) / 60) * Hh(r))]
    L2 = [Hh(q ** 4), qa(-mp.mpf(11) / 15) * k * (S1 * ra(-mp.mpf(1) / 60) * G(r) - S2v * ra(mp.mpf(11) / 60) * Hh(r))]
    L3 = [G(-q), qa(mp.mpf(1) / 60) * k * (S1 * ra(-mp.mpf(1) / 60) * G(-r) + S2v * ra(mp.mpf(11) / 60) * Hh(-r))]
    L4 = [Hh(-q), qa(-mp.mpf(11) / 60) * k * (S2v * ra(-mp.mpf(1) / 60) * G(-r) - S1 * ra(mp.mpf(11) / 60) * Hh(-r))]
    rep("Lemma 11.2: the four lines", max(abs(u - v) / abs(u) for u, v in [L1, L2, L3, L4]) < 1e-18,
        "%.1e" % max(abs(u - v) / abs(u) for u, v in [L1, L2, L3, L4]))
    # Lemma 11.3: D(u) from its double sum
    def D(u):
        s = 0
        for kk in range(60):
            for n in range(25):
                s += (-1) ** (kk * n + n) * mp.exp(1j * mp.pi * u * (b * kk + n / b)) * qa(mp.mpf(kk * kk) / 4) * \
                    pa(mp.mpf(n * n) / 2 + n) / (poch(q, q, kk) * poch(p * p, p * p, n))
        return s
    k2 = 2 * mp.sqrt(2) / mp.sqrt(5)
    Dv = {0: k2 * S2v * qa(mp.mpf(1) / 40) * pa(-mp.mpf(1) / 20), 1: k2 * S1 * qa(mp.mpf(1) / 40) * pa(mp.mpf(1) / 20),
          2: k2 * S1 * qa(-mp.mpf(1) / 40) * pa(-mp.mpf(1) / 20), 3: k2 * S2v * qa(-mp.mpf(1) / 40) * pa(mp.mpf(1) / 20)}
    us = {0: 0, 1: 1 / b, 2: b, 3: b + 1 / b}
    dd = max(abs(D(us[i]) / Dv[i] - 1) for i in range(4))
    rep("Lemma 11.3: the four values of D", dd < 1e-15, "%.1e" % dd)
    rep("(q;q^2)(p;p^2) = sqrt2 q^{1/24} p^{1/24}",
        abs(pinf(q, q * q) * pinf(p, p * p) - mp.sqrt(2) * qa(mp.mpf(1) / 24) * pa(mp.mpf(1) / 24)) < 1e-20)
    # state and kernel integrals by quadrature, Phi from the products
    def Phi(yy):
        return pinf(-mp.exp(1j * mp.pi * x) * mp.exp(2 * mp.pi * b * yy), q) / pinf(-p * mp.exp(2 * mp.pi * yy / b), p * p)
    delta = (mp.pi / 2 - mp.arg(b)) / 2
    e = mp.exp(-1j * delta)
    def integ(u, kern):
        f = lambda s: mp.exp(-1j * mp.pi * (s * e) ** 2 + 2 * mp.pi * u * s * e) / Phi(s * e) * \
            (1 / (1 + mp.exp(2 * mp.pi * s * e / b)) if kern else 1) * e
        return mp.quad(f, [-12, -6, -3, -1, 0, 1, 3, 6, 12])
    Iv = {i: integ(us[i], False) for i in range(4)}
    eps = mp.exp(-1j * mp.pi / 4)
    Ith = {0: eps * k * S2v * qa(-mp.mpf(1) / 60) * pa(mp.mpf(1) / 30), 1: eps * k * S1 * qa(-mp.mpf(1) / 60) * pa(mp.mpf(19) / 30),
           2: eps * k * S1 * qa(-mp.mpf(19) / 60) * pa(mp.mpf(1) / 30), 3: -eps * k * S2v * qa(-mp.mpf(19) / 60) * pa(mp.mpf(19) / 30)}
    di = max(abs(Iv[i] / Ith[i] - 1) for i in range(4))
    rep("Theorem 2.6 (i) against quadrature", di < 1e-12, "%.1e" % di)
    P = mp.exp(mp.pi ** 2 / (12 * t) + t / 6) / (mp.sqrt(2) * b)
    rep("P first form = second form", abs(pinf(-q, q) / (b * qa(mp.mpf(1) / 8) * pinf(p, p * p)) - P) < 1e-18)
    rep("P = 2^{-1/2} q^{-1/6} p^{-1/24}/b and 1/b = e^{-pi i/4}(2pi/t)^{1/2}",
        abs(P - qa(-mp.mpf(1) / 6) * pa(-mp.mpf(1) / 24) / (mp.sqrt(2) * b)) < 1e-18 and abs(1 / b - eps * mp.sqrt(2 * mp.pi / t)) < 1e-18)
    J1 = integ(1 / b, True); J0 = integ(b + 1 / b, True)
    M1 = 2j * qa(mp.mpf(11) / 60) * P * J1; M0 = 2j * qa(mp.mpf(29) / 60) * P * J0
    laws = [
        (qa(mp.mpf(11) / 60) * f1(q), M1 + 2 * cp * pa(-mp.mpf(1) / 120) * (F0(p) - 1) - 2 * cm * pa(mp.mpf(71) / 120) * F1(p)),
        (2 * qa(mp.mpf(11) / 60) * psi1(q), -M1 + 2 * cp * pa(-mp.mpf(1) / 120) * phi0(-p) + 2 * cm * pa(-mp.mpf(49) / 120) * phi1(-p)),
        (qa(-mp.mpf(1) / 60) * f0(q), M0 + 2 * cm * pa(-mp.mpf(1) / 120) * (F0(p) - 1) + 2 * cp * pa(mp.mpf(71) / 120) * F1(p)),
        (2 * qa(-mp.mpf(1) / 60) * psi0(q), -M0 + 2 * cm * pa(-mp.mpf(1) / 120) * phi0(-p) - 2 * cp * pa(-mp.mpf(49) / 120) * phi1(-p)),
    ]
    dl = max(abs(u - v) for u, v in laws)
    rep("Theorem 2.6 (ii): the four laws with M from quadrature", dl < 1e-12, "%.1e" % dl)
    # (iii)
    def Lmord(rr, al):
        f = lambda v: mp.exp(-3 * al * v * v / 2) * (mp.cosh((3 * rr - 2) * al * v) + mp.cosh((3 * rr - 1) * al * v)) / mp.cosh(3 * al * v / 2)
        return mp.quad(f, [0, 1, 3, mp.inf])
    m1 = mp.sqrt(60 * t / mp.pi) * Lmord(mp.mpf(2) / 5, 10 * t); m0 = mp.sqrt(60 * t / mp.pi) * Lmord(mp.mpf(1) / 5, 10 * t)
    rep("Theorem 2.6 (iii): M1, M0 = Mordell integrals", abs(M1 - m1) < 1e-12 and abs(M0 - m0) < 1e-12,
        "%.1e %.1e" % (abs(M1 - m1), abs(M0 - m0)))
    # Watson, R34, chi law
    yy = q
    wat = [phi0(-yy) + chi0(yy) - 2 * F0(yy), f0(-yy) + 2 * F0(yy ** 2) - 2 - phi0(-yy ** 2) - psi0(-yy),
           chi1(yy) - phi1(-yy) / yy - 2 * F1(yy), f1(-yy) - 2 * yy * F1(yy ** 2) - phi1(-yy ** 2) / yy - psi1(-yy)]
    rep("Watson's relations (four)", max(abs(v) for v in wat) < 1e-18)
    th4 = ssum(lambda n: (1 if n == 0 else 2) * (-1) ** n * yy ** (n * n))
    rep("Andrews-Garvan: right column equals theta4*G, theta4*H",
        abs(f0(-yy) + 2 * F0(yy ** 2) - 2 - th4 * G(yy)) < 1e-18 and abs(f1(-yy) - 2 * yy * F1(yy ** 2) - th4 * Hh(yy)) < 1e-18)
    rep("(11.R34)", abs(psi0(q) - f0(q) + 2 - chi0(q * q)) < 1e-18 and abs(psi1(q) - f1(q) - q * chi1(q * q)) < 1e-18)
    k135 = mp.sqrt(135 * t / mp.pi)
    c1 = qa(-mp.mpf(1) / 60) * (chi0(q * q) - 2) - (-cm * pa(-mp.mpf(1) / 120) * (chi0(p) - 2) - cp * pa(mp.mpf(71) / 120) * chi1(p) - k135 * Lmord(mp.mpf(1) / 5, 10 * t))
    c2 = qa(mp.mpf(71) / 60) * chi1(q * q) - (-cp * pa(-mp.mpf(1) / 120) * (chi0(p) - 2) + cm * pa(mp.mpf(71) / 120) * chi1(p) - k135 * Lmord(mp.mpf(2) / 5, 10 * t))
    rep("the chi-law as written in the proof of (iii)", abs(c1) < 1e-12 and abs(c2) < 1e-12, "%.1e %.1e" % (abs(c1), abs(c2)))
    # the two subtracted laws in the proof of (iii)
    s_1 = qa(mp.mpf(11) / 60) * (psi1(q) - f1(q)) - (-mp.mpf(3) / 2 * M1 - cp * pa(-mp.mpf(1) / 120) * (chi0(p) - 2) + cm * pa(mp.mpf(71) / 120) * chi1(p))
    s_0 = qa(-mp.mpf(1) / 60) * (psi0(q) - f0(q)) - (-mp.mpf(3) / 2 * M0 - cm * pa(-mp.mpf(1) / 120) * (chi0(p) - 2) - cp * pa(mp.mpf(71) / 120) * chi1(p))
    rep("proof of (iii): the two subtracted laws", abs(s_1) < 1e-12 and abs(s_0) < 1e-12, "%.1e %.1e" % (abs(s_1), abs(s_0)))
    # Remark 11.5: J(u) + J(u+1/b) = I(u) at u = 0
    J00 = integ(0, True)
    rep("J(0) + J(1/b) = I(0)", abs(J00 + J1 - Iv[0]) < 1e-12)

check_at(mp.mpc(0.15, 0.35))
check_at(mp.mpc(-0.3, 0.5))
print("ALL PASS" if ok_all else "SOME FAILED")
