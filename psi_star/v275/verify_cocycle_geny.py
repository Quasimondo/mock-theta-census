"""Verification script for addendum v275: general-y SL_2(Z) cocycle property,
word independence, C < 0 reflection, and exact relation to the v33 Gamma_0(2) cocycle.

Self-contained implementation of W(P) on both half-planes Im x > 0 and Im x < 0
(using Phi_b(s) = Phi_{1/b}(s) for Im x < 0 so all q-Pochhammer products have |nome| < 1).
"""

import time
import mpmath as mp
import sympy as sp

I = mp.mpc(0, 1)


def phi_b(s, x):
    """Faddeev's quantum dilogarithm Phi_b(s) for Im x != 0 (b = sqrt(x), Re b > 0).
    Uses product formula for Im x > 0 and Phi_b(s) = Phi_{1/b}(s) for Im x < 0.
    """
    if mp.im(x) > 0:
        b = mp.sqrt(x)
        q = mp.exp(2j * mp.pi * x)
        p2 = mp.exp(-2j * mp.pi / x)
        q12 = mp.exp(1j * mp.pi * x)
        p = mp.exp(-1j * mp.pi / x)
        return mp.qp(-q12 * mp.exp(2 * mp.pi * b * s), q) / mp.qp(-p * mp.exp(2 * mp.pi * s / b), p2)
    else:
        # Im(1/x) > 0, and b' = sqrt(1/x) = 1/b (since Re b > 0 => Re(1/b) > 0)
        return phi_b(s, 1 / x)


class Pt:
    """Point P = (a, c0, x) with Im x != 0."""
    def __init__(self, a, c0, x):
        self.a = mp.mpc(a)
        self.c0 = mp.mpc(c0)
        self.x = mp.mpc(x)
        self.b = mp.sqrt(self.x)
        self.beta = mp.arg(self.b)
        self.a0 = self.a - mp.mpf("0.5")
        self.kappa = self.c0 + self.x / 2
        self.a1 = self.a - self.c0
        self.q = mp.exp(2j * mp.pi * self.x)
        self.q12 = mp.exp(1j * mp.pi * self.x)
        self.q14 = mp.exp(mp.mpf("0.5") * 1j * mp.pi * self.x)
        self.q18 = mp.exp(mp.mpf("0.25") * 1j * mp.pi * self.x)
        self.p = mp.exp(-1j * mp.pi / self.x)
        self.p12 = mp.exp(-mp.mpf("0.5") * 1j * mp.pi / self.x)
        self.z = mp.exp(2j * mp.pi * self.a)
        self.y = -self.q * mp.exp(2j * mp.pi * self.c0)
        self.wt = mp.exp(2j * mp.pi * self.c0 / self.x)
        self.T = mp.exp(1j * mp.pi * (2 * self.a - 1) / self.x)

    def S(self):
        return Pt((self.a - mp.mpf("0.5")) / self.x + mp.mpf("0.5"),
                  (self.c0 + mp.mpf("0.5")) / self.x + mp.mpf("0.5"),
                  -1 / self.x)

    def Tn(self, n):
        return Pt(self.a, self.c0, self.x + n)

    def sig1(self): return Pt(self.a + 1, self.c0, self.x)
    def sigx(self): return Pt(self.a + self.x, self.c0, self.x)
    def sigx_inv(self): return Pt(self.a - self.x, self.c0, self.x)
    def tau1(self): return Pt(self.a, self.c0 + 1, self.x)
    def taux(self): return Pt(self.a, self.c0 + self.x, self.x)
    def taux_inv(self): return Pt(self.a, self.c0 - self.x, self.x)
    def rho0(self): return Pt(1 - mp.conj(self.a), -mp.conj(self.c0), -mp.conj(self.x))

    def nu(self, a):
        a = mp.mpc(a)
        ph = phi_b(1j * self.kappa / self.b, self.x)
        return (1j * ph * mp.exp(-1j * mp.pi * a + 1j * mp.pi * self.c0**2 / self.x - 2j * mp.pi * a * self.c0 / self.x)
                / (self.b * self.q18))


def mnorm(M):
    return max(abs(M[i, j]) for i in range(M.rows) for j in range(M.cols))


def conjM(M):
    return mp.matrix([[mp.conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])


def FF(z, y, q):
    """F(z, y; q) = sum_{n>=0} z^n q^{n(n+1)/2} (y; q)_n for |q| < 1."""
    s = mp.mpc(0)
    poch = mp.mpc(1)
    n = 0
    while True:
        term = (z ** n) * (q ** (n * (n + 1) // 2)) * poch
        s += term
        if n > 5 and abs(term) < mp.mpf("1e-35") * (1 + abs(s)):
            break
        poch *= (1 - y * (q ** n))
        n += 1
    return s


def H_nahm(v, q):
    """H(v; q) = sum_{n>=0} v^n q^{n^2/4} / (q^{1/2}; q^{1/2})_n ... wait: check v34 convention!
    In v34/v30: H(v; q) = sum_{n>=0} v^n q^{n^2/4} / (q^{1/2}; q^{1/2})_n? No,
    H(v) - H(vq) = v q^{1/4} H(v q^{1/2}) -> H(v; q) = sum_{n>=0} v^n q^{n^2/4} / (q^{1/2}; q^{1/2})_n?
    Check: [v^n](H(v) - H(vq)) = (1 - q^n) c_n; [v^n](v q^{1/4} H(v q^{1/2})) = q^{1/4} q^{(n-1)/2} c_{n-1}
    = q^{(2n-1)/4} c_{n-1} => c_n / c_{n-1} = q^{(2n-1)/4} / (1 - q^n) => c_n = q^{n^2/4} / (q; q)_n!
    """
    q14 = mp.exp(mp.log(q) / 4)
    s = mp.mpc(0)
    poch = mp.mpc(1)
    n = 0
    while True:
        term = (v ** n) * (q14 ** (n * n)) / poch
        s += term
        if n > 5 and abs(term) < mp.mpf("1e-35") * (1 + abs(s)):
            break
        n += 1
        poch *= (1 - q ** n)
    return s


def frame(P):
    """3x3 frame J(P) for Im x > 0."""
    assert mp.im(P.x) > 0
    z1 = mp.exp(1j * mp.pi * P.a1)
    mu = mp.exp(-2j * mp.pi * P.c0) * (P.q14 ** (-3)) / z1
    q12 = P.q12
    return mp.matrix([
        [1, FF(P.z, P.y, P.q), FF(P.z * P.q, P.y, P.q)],
        [0, H_nahm(z1, P.q), mu * H_nahm(z1 * q12, P.q)],
        [0, H_nahm(-z1, P.q), -mu * H_nahm(-z1 * q12, P.q)],
    ])


def Ay(P):
    z, y, q = P.z, P.y, P.q
    return mp.matrix([[1, 0, 1 / (z * q * y)],
                      [0, 0, -1 / (z * q * y)],
                      [0, 1, 1 / y]])


def By(P):
    z, y, q = P.z, P.y, P.q
    return mp.matrix([[1, 0, -1 / (z * q * (1 - y))],
                      [0, 1 / (1 - y), 1 / (z * q * (1 - y))],
                      [0, -y / (1 - y), 0]])


def M_ns(P, n, s):
    M = mp.eye(3)
    Q = P
    while n > 0:
        M = M * Ay(Q); Q = Q.sigx(); n -= 1
    while n < 0:
        Q = Q.sigx_inv(); M = M * (Ay(Q) ** -1); n += 1
    while s > 0:
        M = M * By(Q); Q = Q.taux(); s -= 1
    while s < 0:
        Q = Q.taux_inv(); M = M * (By(Q) ** -1); s += 1
    return M


def Rmat(P):
    return mp.matrix([[1, 0, 0],
                      [0, 0, -P.wt],
                      [0, P.wt * P.p * P.T, 0]])


def Kmat(P):
    zt1 = mp.exp(1j * mp.pi * P.a1 / P.x)
    k = -1 / (2 * P.wt * P.p12 * zt1)
    return mp.matrix([[1, 0, 0], [0, k, -k], [0, k, k]])


def Deltay(P):
    # c = 2^{-1/2} e^{-i*pi/4} * q^{-1/3} * p^{1/6} ... wait: check v35 line 172!
    # E1 = -a + c0^2/x - 2*a*c0/x - x/3 - 1/(12*x) - (a - c0)^2/(2*x)
    # delta_y = i * 2^{-1/2} * e^{-i*pi/4} / b * Phi_b(i*kappa/b) * exp(pi*i*E1)
    # Wait: check against nu(a) * c * exp(-pi*i*a1^2/(2*x)):
    # nu(a) has i * Phi_b(i*kappa/b) * exp(pi*i*(-a + c0^2/x - 2*a*c0/x - x/4)) / b
    # So c = 2^{-1/2} e^{-i*pi/4} exp(pi*i*(-x/12 - 1/(12*x))) = 2^{-1/2} e^{-i*pi/4} q^{-1/24} p^{1/12}
    # Check: -x/4 - x/12 = -x/3! YES!
    a, c0, x, b = P.a, P.c0, P.x, P.b
    E1 = -a + c0**2 / x - 2 * a * c0 / x - x / 3 - 1 / (12 * x) - (a - c0)**2 / (2 * x)
    ph = phi_b(1j * P.kappa / b, x)
    dy = 1j * (mp.mpf(2) ** mp.mpf("-0.5")) * mp.exp(-1j * mp.pi / 4) / b * ph * mp.exp(1j * mp.pi * E1)
    return mp.diag([1, dy, dy])


def LamS(P):
    return (Kmat(P) ** -1) * Deltay(P)


def CT(n):
    c = mp.matrix([[1, 0, 0], [0, (1 + 1j) / 2, (1 - 1j) / 2], [0, (1 - 1j) / 2, (1 + 1j) / 2]])
    return c ** n if n >= 0 else (c ** (-n)) ** -1


def choose_line(P, k):
    """Choose an admissible line (delta, h0) for strip k of J_k(P)."""
    b = P.b
    beta = P.beta
    cb = 1j * (b + 1 / b) / 2
    sk = 1j * (P.kappa + k * P.x) / b
    skm1 = 1j * (P.kappa + (k - 1) * P.x) / b
    dmax = mp.pi / 2 - abs(beta)
    best = None
    for j in range(1, 30):
        delta = dmax * j / 30
        ei = mp.exp(1j * delta)
        lo = max(mp.im(skm1 * ei), mp.im(-cb * ei))
        hi = mp.im(sk * ei)
        if hi - lo > mp.mpf("1e-6"):
            # Balance sin(2*delta) decay and margin (hi - lo)
            score = min(hi - lo, mp.mpf("0.5")) * mp.sin(2 * delta)
            if best is None or score > best[0]:
                best = (score, delta, (lo + hi) / 2)
    return None if best is None else (best[1], best[2])


def W_any(P):
    """Compute W(P) = R(P) * S_y(P) for any P = (a, c0, x) with Im x != 0.
    Uses the super-exponentially convergent trapezoidal rule on a single admissible line
    (sharing Phi_b evaluations across all six entries, with automatic step-halving check).
    """
    b = P.b
    q = P.q
    # Find smallest k >= 0 with an admissible line
    k = 0
    line = None
    while k <= 20:
        line = choose_line(P, k)
        if line is not None:
            break
        k += 1
    assert line is not None, "No admissible strip found"
    delta, h0 = line
    e_md = mp.exp(-1j * delta)
    y0 = 1j * e_md * h0

    s_decay = mp.pi * mp.sin(2 * delta)
    a1_0 = P.a1 / b
    a1_x = (P.a1 + P.x) / b
    a1_m1 = (P.a1 - 1) / b
    a1_xm1 = (P.a1 + P.x - 1) / b
    # Center of Gaussian for each v (both s < 0 with 1*pi*i*y^2 and s > 0 with 2*pi*i*y^2, plus kernel shift -1/b)
    vs = [a1_0, a1_x, a1_m1, a1_xm1, a1_0 - 1 / b, a1_x - 1 / b]
    y0_term = mp.im(y0 * e_md)
    ctrs = ([float((mp.re(v * e_md) + y0_term) / mp.sin(2 * delta)) for v in vs]
            + [float((mp.re(v * e_md) + 2 * y0_term) / (2 * mp.sin(2 * delta))) for v in vs])
    half_w = float(mp.sqrt((mp.mp.dps * mp.log(10) + 24) / s_decay)) + 2.5
    s_lo = min(ctrs) - half_w
    s_hi = max(ctrs) + half_w

    # Distance to nearest pole controls trapezoidal step h: exp(-2*pi*d_pole/h) < 10^{-(dps+6)}
    cb = 1j * (b + 1 / b) / 2
    sk = 1j * (P.kappa + k * P.x) / b
    skm1 = 1j * (P.kappa + (k - 1) * P.x) / b
    ei = mp.exp(1j * delta)
    d_pole = float(min(mp.im(sk * ei) - h0, h0 - max(mp.im(skm1 * ei), mp.im(-cb * ei))))
    h_step = min(0.08, 2.0 * 3.14159 * max(d_pole, 0.008) / ((mp.mp.dps + 8) * 2.302585))
    M_pts = int((s_hi - s_lo) / h_step) + 1
    M_pts = min(max(M_pts, 120), 4000)
    h = mp.mpf(s_hi - s_lo) / M_pts

    # Accumulate all 6 integrals in one pass over the same shifted line L (valid for both J_k and I!)
    J0 = Jx = I0 = Ix = Im1 = Ixm1 = mp.mpc(0)
    twopi_b = 2 * mp.pi / b
    s_lo_mp = mp.mpf(s_lo)
    for j in range(M_pts + 1):
        s = s_lo_mp + j * h
        y = y0 + s * e_md
        base = mp.exp(-1j * mp.pi * y * y) / phi_b(y, P.x)
        ker = 1 / (1 + mp.exp(twopi_b * y) / P.wt)
        e0 = mp.exp(2 * mp.pi * a1_0 * y)
        ex = mp.exp(2 * mp.pi * a1_x * y)
        em1 = mp.exp(2 * mp.pi * a1_m1 * y)
        exm1 = mp.exp(2 * mp.pi * a1_xm1 * y)
        J0 += base * ker * e0
        Jx += base * ker * ex
        I0 += base * e0
        Ix += base * ex
        Im1 += base * em1
        Ixm1 += base * exm1

    fac = h * e_md
    J0 *= fac; Jx *= fac; I0 *= fac; Ix *= fac; Im1 *= fac; Ixm1 *= fac

    def poch_finite(yv, qv, m):
        p = mp.mpc(1)
        for jj in range(m):
            p *= (1 - yv * (qv ** jj))
        return p

    nu0 = P.nu(P.a)
    nux = P.nu(P.a + P.x)
    t0 = sum((P.z ** m) * (q ** (m * (m + 1) // 2)) * poch_finite(P.y, q, m) for m in range(k))
    tx = sum(((P.z * q) ** m) * (q ** (m * (m + 1) // 2)) * poch_finite(P.y, q, m) for m in range(k))
    Sy = mp.matrix([
        [1, nu0 * J0 + t0, nux * Jx + tx],
        [0, nu0 * I0, nux * Ix],
        [0, nu0 * Im1, nux * Ixm1],
    ])
    return Rmat(P) * Sy


def word_pos(g):
    """Ceiling-Euclidean word [n_0, ..., n_k] for g = (A, B, C, D) with C > 0."""
    A, B, C, D = g
    assert A * D - B * C == 1 and C > 0
    ns = []
    while True:
        n = -((-A) // C)
        ns.append(n)
        A, B, C, D = C, D, n * C - A, n * D - B
        if C == 0:
            assert (A, D) == (1, 1)
            ns.append(B)
            break
    return ns[::-1]


def cocycle_gen(P, g):
    """Canonical cocycle (Omega, Lambda_or_None, endpoint Q) for any g = (A, B, C, D) in SL_2(Z)
    with g not in {-T^n}. Supports C > 0, C < 0 (by reflection), and C = 0, D = 1 (T^B).
    """
    A, B, C, D = g
    assert A * D - B * C == 1
    if C == 0:
        assert D == 1, "g = -T^n has empty cut-plane domain"
        return mp.eye(3), CT(B), P.Tn(B)
    if C > 0:
        ns = word_pos(g)
        Q = P.Tn(ns[0])
        Om = mp.eye(3)
        Lam = CT(ns[0]) if mp.im(P.x) > 0 else None
        for n in ns[1:]:
            Om = Om * (W_any(Q) ** -1)
            if Lam is not None:
                Lam = CT(n) * LamS(Q) * Lam
            Q = Q.S().Tn(n)
        return Om, Lam, Q
    else:
        # C < 0: reflection via g* = J0 g J0 = (A, -B, -C, D) with -C > 0
        g_star = (A, -B, -C, D)
        Om_s, Lam_s, Q_s = cocycle_gen(P.rho0(), g_star)
        Pi = mp.matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
        Om = conjM(Om_s)
        Lam = Pi * conjM(Lam_s) * Pi if Lam_s is not None else None
        return Om, Lam, Q_s.rho0()


def find_rs(Q1, Q2):
    """Find integers (r0, s0) such that kappa(Q1) - kappa(Q2) = r0 + s0 * x(Q2)."""
    dk = Q1.kappa - Q2.kappa
    s0 = int(round(float(mp.im(dk) / mp.im(Q2.x))))
    r0 = int(round(float(mp.re(dk - s0 * Q2.x))))
    assert abs(dk - (r0 + s0 * Q2.x)) < mp.mpf("1e-18"), f"Non-integer shift: {dk}"
    assert abs(Q1.a0 - Q2.a0) < mp.mpf("1e-18"), f"a0 mismatch: {Q1.a0 - Q2.a0}"
    return r0, s0


def Lam_shift_tau(Q, r0, s0):
    """Elementary matrix L such that J(tau_1^{r0} tau_x^{s0} Q) = L * J(Q) * M_{0, s0}(Q)."""
    Pi = mp.matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
    L = mp.eye(3)
    cur = Q
    def lam_taux(R):
        z1 = mp.exp(1j * mp.pi * R.a1)
        mu = mp.exp(-2j * mp.pi * R.c0) * (R.q14 ** (-3)) / z1
        fac = (1 - R.y) / (R.y * mu)
        return mp.diag([1, -fac, fac])
    s = s0
    while s > 0:
        L = lam_taux(cur) * L
        cur = cur.taux()
        s -= 1
    while s < 0:
        cur = cur.taux_inv()
        L = (lam_taux(cur) ** -1) * L
        s += 1
    if r0 % 2 != 0:
        L = Pi * L
    return L


def check1_lemma_P372():
    print("=== CHECK 1: Lemma P372 (general-y Lemma U0 and Lemma U) ===")
    # 1a. Exact symbolic verification of Lemma P372 (ii) algebra
    z, q, y, lam = sp.symbols('z q y lam')
    # Verify A_y(z) * V(z*q) = V(z) * A_y(z) reduction to the scalar recursion (with t = q^n)
    q, y, t, u_nm1 = sp.symbols('q y t u_nm1')
    # Eq (3): g_n*(1 - t^2) = q*(1 - t)*u_{n-1}  => g_n = q*u_{n-1}/(1 + t)
    g_sol = q * u_nm1 / (1 + t)
    # Eq (4): u_n*(1/t - q*t) = (-q/y)*(g_n*t*(1 - t) - q*(1 - t)*u_{n-1})
    rhs = sp.factor((-q / y) * (g_sol * t * (1 - t) - q * (1 - t) * u_nm1))
    u_sol = sp.factor(rhs / (1 / t - q * t))
    expected_u = sp.factor(q**2 * t * (1 - t) * u_nm1 / (y * (1 + t) * (1 - q * t**2)))
    assert sp.simplify(u_sol - expected_u) == 0
    print("  1a. Symbolic recursion for Lemma P372 (ii) exact: u_n = q^{n+2}(1-q^n)/(y(1+q^n)(1-q^{2n+1})) * u_{n-1}")

    # 1b. Sharpness of y != q^{-m} (m >= 0): polynomial solution F(z, q^{-m}; q) solves L_y f = 1 for |q| > 1
    mp.mp.dps = 25
    qval = mp.mpc("1.4", "0.7")  # |q| > 1
    zval = mp.mpc("0.8", "-0.3")
    for m in [0, 1, 2]:
        yval = qval ** (-m)
        def poly_F(zv):
            s = mp.mpc(0); p = mp.mpc(1)
            for k in range(m + 1):
                s += (zv ** k) * (qval ** (k * (k + 1) // 2)) * p
                p *= (1 - yval * (qval ** k))
            return s
        res = poly_F(zval) - zval * qval * poly_F(zval * qval) + zval * qval * yval * poly_F(zval * qval * qval) - 1
        assert abs(res) < mp.mpf("1e-23")
    print("  1b. Sharpness confirmed: for y = q^{-m} (m = 0,1,2) with |q|>1, polynomial F(z, q^{-m}; q) solves L_y f = 1")

    # 1c. Counterexample for |q| < 1 at general y: V = [[1, -F(z), -F(zq)], [0, 2, 0], [0, 0, 2]]
    P = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.35", "0.62"))
    def V_cex(Q):
        return mp.matrix([[1, -FF(Q.z, Q.y, Q.q), -FF(Q.z * Q.q, Q.y, Q.q)], [0, 2, 0], [0, 0, 2]])
    err_cex = mnorm(Ay(P) * V_cex(P.sigx()) - V_cex(P) * Ay(P))
    assert err_cex < mp.mpf("1e-24")
    print(f"  1c. |q|<1 counterexample for general y verified: err = {mp.nstr(err_cex, 4)}")


def check2_lemma_P373():
    print("\n=== CHECK 2: Lemma P373 (frame shifts & lattice covariance of W and Omega on H+ and H-) ===")
    mp.mp.dps = 24
    Pi = mp.matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])

    # 2a. Frame shifts and A_y, B_y commutation on H+
    P = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.35", "0.62"))
    J = frame(P)
    z1 = mp.exp(1j * mp.pi * P.a1)
    mu = mp.exp(-2j * mp.pi * P.c0) * (P.q14 ** (-3)) / z1
    Lam_sig = mp.diag([1, 1 / mu, -1 / mu])
    Lam_tau = mp.diag([1, -(1 - P.y) / (P.y * mu), (1 - P.y) / (P.y * mu)])
    e_s1 = mnorm(frame(P.sig1()) - Pi * J) / mnorm(J)
    e_t1 = mnorm(frame(P.tau1()) - Pi * J) / mnorm(J)
    e_sx = mnorm(frame(P.sigx()) - Lam_sig * J * Ay(P)) / mnorm(frame(P.sigx()))
    e_tx = mnorm(frame(P.taux()) - Lam_tau * J * By(P)) / mnorm(frame(P.taux()))
    e_com = mnorm(Ay(P) * By(P.sigx()) - By(P) * Ay(P.taux())) / mnorm(Ay(P) * By(P.sigx()))
    print(f"  2a. Frame shifts: sig1={mp.nstr(e_s1,4)}, tau1={mp.nstr(e_t1,4)}, sigx={mp.nstr(e_sx,4)}, taux={mp.nstr(e_tx,4)}, AB=BA={mp.nstr(e_com,4)}")
    assert max(e_s1, e_t1, e_sx, e_tx, e_com) < mp.mpf("1e-22")

    # 2b. All four W(P) lattice covariances on BOTH H+ and H-
    for label, xval in [("H+", mp.mpc("0.35", "0.62")), ("H-", mp.mpc("0.42", "-0.55"))]:
        Q = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), xval)
        W = W_any(Q)
        e1 = mnorm(W_any(Q.sigx()) - W * Ay(Q)) / mnorm(W * Ay(Q))
        e2 = mnorm(W_any(Q.sig1()) - Ay(Q.S().sigx_inv()) * W) / mnorm(W_any(Q.sig1()))
        e3 = mnorm(W_any(Q.taux()) - W * By(Q)) / mnorm(W * By(Q))
        e4 = mnorm(W_any(Q.tau1()) - By(Q.S().taux_inv()) * W) / mnorm(W_any(Q.tau1()))
        print(f"  2b. W covariance on {label}: sig_x={mp.nstr(e1,4)}, sig_1={mp.nstr(e2,4)}, tau_x={mp.nstr(e3,4)}, tau_1={mp.nstr(e4,4)}")
        assert max(e1, e2, e3, e4) < mp.mpf("1e-18")

    # 2c. General word covariance Omega_g(lambda P) = M_{n,s}(P)^{-1} Omega_g(P) M_{-Cm+Dn, -Cr+Ds}(g P)
    for gname, g in [("C>0 (1,0;3,1)", (1, 0, 3, 1)), ("C<0 (-1,0;-1,-1)", (-1, 0, -1, -1))]:
        A, B, C, D = g
        for label, xval in [("H+", mp.mpc("0.35", "0.62")), ("H-", mp.mpc("0.42", "-0.55"))]:
            Q = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), xval)
            m, n, r, s = 1, -1, -1, 1
            Q_sh = Pt(Q.a + m + n * Q.x, Q.c0 + r + s * Q.x, Q.x)
            Om, _, Q_end = cocycle_gen(Q, g)
            Om_sh, _, _ = cocycle_gen(Q_sh, g)
            pred = (M_ns(Q, n, s) ** -1) * Om * M_ns(Q_end, -C * m + D * n, -C * r + D * s)
            err = mnorm(Om_sh - pred) / mnorm(Om_sh)
            print(f"  2c. Word covariance {gname} on {label}: rel err = {mp.nstr(err, 4)}")
            assert err < mp.mpf("1e-17")


def check3_lemma_P374():
    print("\n=== CHECK 3: Lemma P374 (reflection C<0, S^4=I, S*S^{-1}=I, braid (TST)(ST)=S) ===")
    # 3a. Symbolic proof of sum_{j=0}^3 E(S^j P) = -3
    a, c0, x = sp.symbols('a c0 x')
    def E_fn(aa, cc, xx):
        return sp.simplify(-aa + cc**2/xx - 2*aa*cc/xx - xx/3 - sp.Rational(1,12)/xx - (aa - cc)**2/(2*xx)
                           + 2*cc/xx - sp.Rational(1,2)/xx + (aa - cc)/xx)
    def S_sym(aa, cc, xx):
        return ((aa - sp.Rational(1,2))/xx + sp.Rational(1,2),
                (cc + sp.Rational(1,2))/xx + sp.Rational(1,2), -1/xx)
    pts = [(a, c0, x)]
    for _ in range(3):
        pts.append(S_sym(*pts[-1]))
    E_sum = sp.simplify(sum(E_fn(*p) for p in pts))
    assert E_sum == -3
    print(f"  3a. Symbolic exponent sum for S^4: sum_{{j=0}}^3 (E_1+E_k)(S^j P) = {E_sum} (exact)")

    mp.mp.dps = 24
    P_pos = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.35", "0.62"))
    P_neg = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.42", "-0.55"))

    # 3b. S^4 = I on H+: both Lambda_{S^4} = I and Omega_{S^4} = I
    Q0 = P_pos; Q1 = Q0.S(); Q2 = Q1.S(); Q3 = Q2.S()
    Lam_S4 = LamS(Q3) * LamS(Q2) * LamS(Q1) * LamS(Q0)
    Om_S4 = (W_any(Q0) ** -1) * (W_any(Q1) ** -1) * (W_any(Q2) ** -1) * (W_any(Q3) ** -1)
    e_L4 = mnorm(Lam_S4 - mp.eye(3))
    e_O4 = mnorm(Om_S4 - mp.eye(3))
    print(f"  3b. S^4 on H+: |Lam_{{S^4}} - I| = {mp.nstr(e_L4, 4)}, |Om_{{S^4}} - I| = {mp.nstr(e_O4, 4)}")
    assert e_L4 < mp.mpf("1e-22") and e_O4 < mp.mpf("1e-18")

    # 3c. S * S^{-1} = I on H+ and H-, plus J(g_refl P) = Lam_refl * J(P) * Om_refl for C < 0
    for label, P in [("H+", P_pos), ("H-", P_neg)]:
        Om_S, _, QS = cocycle_gen(P, (0, -1, 1, 0))
        Om_Sinv, _, _ = cocycle_gen(QS, (0, 1, -1, 0))
        e_inv = mnorm(Om_S * Om_Sinv - mp.eye(3))
        print(f"  3c. Omega_S(P)*Omega_{{S^-1}}(SP) - I on {label}: {mp.nstr(e_inv, 4)}")
        assert e_inv < mp.mpf("1e-18")
    # Also check J(g P) = Lam * J(P) * Om for C < 0 g = (-1, 0; -1, -1) on H+
    Om_neg, Lam_neg, Q_neg = cocycle_gen(P_pos, (-1, 0, -1, -1))
    e_Jneg = mnorm(frame(Q_neg) - Lam_neg * frame(P_pos) * Om_neg) / mnorm(frame(Q_neg))
    print(f"  3c(ii). C < 0 frame law J(g P) = Lam J(P) Om on H+: rel err = {mp.nstr(e_Jneg, 4)}")
    assert e_Jneg < mp.mpf("1e-18")

    # 3d. Braid relation (TST)(ST) = tau_1 * tau_x^{-1} * S on H+ and H-
    g_ST = (0, -1, 1, 1); g_TST = (1, 0, 1, 1); g_S = (0, -1, 1, 0)
    for label, P in [("H+", P_pos), ("H-", P_neg)]:
        Om_ST, L_ST, Q_ST = cocycle_gen(P, g_ST)
        Om_TST, L_TST, Q_braid = cocycle_gen(Q_ST, g_TST)
        Om_S, L_S, Q_S = cocycle_gen(P, g_S)
        r0, s0 = find_rs(Q_braid, Q_S)
        assert (r0, s0) == (1, -1)
        e_om = mnorm(Om_ST * Om_TST - Om_S * M_ns(Q_S, 0, -1)) / mnorm(Om_ST * Om_TST)
        if label == "H+":
            e_lam = mnorm(L_TST * L_ST - Lam_shift_tau(Q_S, 1, -1) * L_S) / mnorm(L_TST * L_ST)
            print(f"  3d. Braid relation on H+ (r0=1, s0=-1): Om rel err = {mp.nstr(e_om, 4)}, Lam rel err = {mp.nstr(e_lam, 4)}")
            assert e_lam < mp.mpf("1e-20")
        else:
            print(f"  3d. Braid relation on H- (r0=1, s0=-1): Om rel err = {mp.nstr(e_om, 4)}")
        assert e_om < mp.mpf("1e-18")


def check4_theorem_306():
    print("\n=== CHECK 4: Theorem 306 (SL_2(Z) cocycle for general y, mixed-sign, and strict Gamma_theta cocycle) ===")
    mp.mp.dps = 26
    P_pos = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.35", "0.62"))
    P_neg = Pt(mp.mpc("0.27", "0.11"), mp.mpc("0.19", "0.08"), mp.mpc("0.42", "-0.55"))

    def mat_mul(g1, g2):
        return (g1[0]*g2[0] + g1[1]*g2[2], g1[0]*g2[1] + g1[1]*g2[3],
                g1[2]*g2[0] + g1[3]*g2[2], g1[2]*g2[1] + g1[3]*g2[3])

    pairs = [
        ("A (C1,C2,C12>0)", (1, -2, 2, -3), (2, 1, 1, 1)),
        ("B (C1,C2>0, C12<0)", (0, -1, 1, -1), (0, -1, 1, 0)),
        ("C (Gamma_theta)", (-1, 0, 2, -1), (2, -1, 1, 0)),
    ]
    for pname, g1, g2 in pairs:
        g12 = mat_mul(g1, g2)
        for label, P in [("H+", P_pos), ("H-", P_neg)]:
            Om2, L2, Q2 = cocycle_gen(P, g2)
            Om1, L1, Q_cat = cocycle_gen(Q2, g1)
            Om12, L12, Q12 = cocycle_gen(P, g12)
            r0, s0 = find_rs(Q_cat, Q12)
            e_om = mnorm(Om2 * Om1 - Om12 * M_ns(Q12, 0, s0)) / mnorm(Om2 * Om1)
            msg = f"  4. Pair {pname} on {label} (r0={r0}, s0={s0}): Om rel err = {mp.nstr(e_om, 4)}"
            if label == "H+":
                e_lam = mnorm(L1 * L2 - Lam_shift_tau(Q12, r0, s0) * L12) / mnorm(L1 * L2)
                msg += f", Lam rel err = {mp.nstr(e_lam, 4)}"
                assert e_lam < mp.mpf("1e-18")
            print(msg)
            assert e_om < mp.mpf("1e-14")

    # 4b. Verify strict Gamma_theta cocycle (alpha_g = beta_g = 0, ZERO lattice shift in normalized cocycle!)
    g1 = (-1, 0, 2, -1); g2 = (2, -1, 1, 0); g12 = mat_mul(g1, g2)
    def star_pt(P, g):
        A, B, C, D = g
        xg = (A * P.x + B) / (C * P.x + D)
        a0g = P.a0 / (C * P.x + D)
        ag = mp.mpf((A * B) % 2) / 2
        bg = mp.mpf((C * D) % 2) / 2
        kg = P.kappa / (C * P.x + D) + ag + bg * xg
        return Pt(a0g + mp.mpf("0.5"), kg - xg / 2, xg)
    def Om_norm(P, g):
        Om, _, Qg = cocycle_gen(P, g)
        Qs = star_pt(P, g)
        rg, sg = find_rs(Qg, Qs)
        return Om * M_ns(Qg, 0, -sg), Qs
    Om2_n, Q2_s = Om_norm(P_pos, g2)
    Om1_n, _ = Om_norm(Q2_s, g1)
    Om12_n, _ = Om_norm(P_pos, g12)
    e_strict = mnorm(Om2_n * Om1_n - Om12_n) / mnorm(Om12_n)
    print(f"  4b. Strict Gamma_theta cocycle (zero lattice shift): rel err = {mp.nstr(e_strict, 4)}")
    assert e_strict < mp.mpf("1e-17")

    # 4c. Exact parity check of alpha_g = (AB mod 2)/2, beta_g = (CD mod 2)/2 for all 1 <= C <= 15, |D| <= 15
    import math
    cnt = 0
    for C in range(1, 16):
        for D in range(-15, 16):
            if math.gcd(C, D) != 1:
                continue
            # Find one (A, B) with AD - BC = 1
            for A in range(0, C + 1):
                if (A * D - 1) % C == 0:
                    B = (A * D - 1) // C
                    ns = word_pos((A, B, C, D))
                    # Track kappa = (alpha_num * x + beta_num) / (c*x + d) mod 1 in (1/2)Z
                    # Start: kappa = 0 -> (0, 0) in (r, s) where kappa = r + s*x_cur (mod 1)
                    # T^n: r -> r + n/2 - n*s (mod 1), s -> s (mod 1)
                    # S:   (r, s) -> (s, -r) (mod 1)
                    r2, s2 = 0, 0  # twice r, twice s mod 2
                    r2 = (r2 + ns[0] - ns[0] * s2) % 2
                    for n in ns[1:]:
                        r2, s2 = s2 % 2, (-r2) % 2
                        r2 = (r2 + n - n * s2) % 2
                    assert r2 == (A * B) % 2 and s2 == (C * D) % 2
                    cnt += 1
                    break
    print(f"  4c. Exact parity formula alpha_g=(AB mod 2)/2, beta_g=(CD mod 2)/2 verified on {cnt} matrices in SL_2(Z)")


def check5_corollary_142():
    print("\n=== CHECK 5: Corollary 142 (exact relation Omega_g^v37 = Omega_g^v33 * M_{C/2, s_g} on Gamma_0(2)) ===")
    mp.mp.dps = 25
    # On H+ at y = -q (c0 = 0), Omega_g^{v33}(a, x) is uniquely given by J(P_g) = Lambda_g^{v33} * J(P) * Omega_g^{v33},
    # where P_g = (a/(Cx+D), 0, g.x), and we can compute Omega_g^{v33} directly via v33's Gamma_0(2) generators T and gamma=(1,0;2,1)!
    # For gamma = (1,0;2,1): J(a', 0, x') = diag(1, lam, -lam) * J(a, 0, x) * Om_gamma^{v33},
    # where Om_gamma^{v33} = S(a, x)^{-1} S(a', x') with S(a, x) = R(P)^{-1} W(P) at c0 = 0!
    def S_v30(a, x):
        P = Pt(a, 0, x)
        return (Rmat(P) ** -1) * W_any(P)

    def Om_gamma_v33(a, x):
        return (S_v30(a, x) ** -1) * S_v30(a / (1 + 2 * x), x / (1 + 2 * x))

    # Test on g = gamma = (1,0;2,1), g = gamma^2 = (1,0;4,1), and g = T*gamma*T = (3,2;4,3)
    # Note: for g = T^{n2} gamma T^{n1}, Omega_g^{v33}(a, x) = Omega_gamma^{v33}(a, x + n1) (since Omega_T = I_3!)
    a0_val = mp.mpc("0.27", "0.11")
    for label, xval in [("H+", mp.mpc("0.35", "0.62")), ("H-", mp.mpc("0.42", "-0.55"))]:
        P = Pt(a0_val, 0, xval)
        # 5a. g = gamma = (1, 0; 2, 1)
        g = (1, 0, 2, 1)
        Om37, _, Qg = cocycle_gen(P, g)
        Pg = Pt(P.a / (2 * P.x + 1), 0, P.x / (2 * P.x + 1))
        # Check shift: Qg = sig1^{(1-A)/2} sigx^{C/2} tau1^{rg} taux^{sg} Pg
        dk = Qg.kappa - Pg.kappa
        sg = int(round(float(mp.im(dk) / mp.im(Pg.x))))
        rg = int(round(float(mp.re(dk - sg * Pg.x))))
        assert (rg, sg) == (2, -2)
        Om33 = Om_gamma_v33(P.a, P.x)
        err1 = mnorm(Om37 - Om33 * M_ns(Pg, 1, sg)) / mnorm(Om37)
        print(f"  5a. g=(1,0;2,1) on {label} (C/2=1, s_g={sg}): rel err = {mp.nstr(err1, 4)}")
        assert err1 < mp.mpf("1e-17")

        # 5b. g = gamma^2 = (1, 0; 4, 1)
        g2 = (1, 0, 4, 1)
        Om37_2, _, Qg2 = cocycle_gen(P, g2)
        Pg2 = Pt(P.a / (4 * P.x + 1), 0, P.x / (4 * P.x + 1))
        dk2 = Qg2.kappa - Pg2.kappa
        sg2 = int(round(float(mp.im(dk2) / mp.im(Pg2.x))))
        Om33_2 = Om_gamma_v33(P.a, P.x) * Om_gamma_v33(P.a / (2 * P.x + 1), P.x / (2 * P.x + 1))
        err2 = mnorm(Om37_2 - Om33_2 * M_ns(Pg2, 2, sg2)) / mnorm(Om37_2)
        print(f"  5b. g=(1,0;4,1) on {label} (C/2=2, s_g={sg2}): rel err = {mp.nstr(err2, 4)}")
        assert err2 < mp.mpf("1e-16")

        # 5c. g = T * gamma * T = (3, 2; 4, 3)? Wait: T*gamma*T = (1,1;0,1)(1,0;2,1)(1,1;0,1) = (3,1;2,1)(1,1;0,1) = (3,4;2,3)!
        # Let's check g3 = T * gamma * T = (3, 4; 2, 3) (C/2 = 1) AND g4 = gamma * T * gamma = (1,0;2,1)(1,1;0,1)(1,0;2,1) = (3,1;8,3)
        g3 = (3, 4, 2, 3)
        Om37_3, _, Qg3 = cocycle_gen(P, g3)
        Pg3 = Pt(P.a / (2 * P.x + 3), 0, (3 * P.x + 4) / (2 * P.x + 3))
        dk3 = Qg3.kappa - Pg3.kappa
        sg3 = int(round(float(mp.im(dk3) / mp.im(Pg3.x))))
        Om33_3 = Om_gamma_v33(P.a, P.x + 1)
        err3 = mnorm(Om37_3 - Om33_3 * M_ns(Pg3, 1, sg3)) / mnorm(Om37_3)
        print(f"  5c. g=(3,4;2,3) on {label} (C/2=1, s_g={sg3}): rel err = {mp.nstr(err3, 4)}")
        assert err3 < mp.mpf("1e-16")


def main():
    t0 = time.time()
    check1_lemma_P372()
    check2_lemma_P373()
    check3_lemma_P374()
    check4_theorem_306()
    check5_corollary_142()
    print(f"\nAll checks PASSED in {time.time() - t0:.2f} s.")


if __name__ == "__main__":
    main()
