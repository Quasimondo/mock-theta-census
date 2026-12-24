"""Round 23c, Priority 1: the cut series against exact coefficients (v218 Thm 231, Cor 82; v220 Thm 233, Cor 85;
v219 Cor 83; v225 Cor 91 (c); v232 Thm 243, Cor 97).

Own code. Exact series: my round-4b functions (`psi_star/stress4b/core4b.py`, copied below in part). Coefficients:
alpha_j (80 terms) from my round-5 fit (`psi_star/stress5/own_layers.pkl`, key (1, 0, 1), which stores sqrt(2/sqrt5) alpha_j),
beta_j (120 terms) from my round-4b fit (`psi_star/stress4b/fits_cache.txt`). Their accuracy is measured here by parity
(beta_j is real for even j and imaginary for odd j; the wrong component is the fit error): 1e-12 relative at j = 90,
1e-4 at j = 100, garbage beyond 105. So the tests use J = floor(sqrt(n)/2) <= 90 (n < 33124) for c(n), p(n), and
J <= 80 (n < 26244) for OE(n), where alpha is needed; alpha_0..4 agree with the exact values of the note to 1e-120.

B_j(A, n) = (A/n)^{(j+1)/2} I_{j+1}(2 sqrt(A n)),  Bh_j(A, n) = (A/n)^{(2j+1)/4} I_{j+1/2}(2 sqrt(A n))  (principal powers),
M_J = sqrt(2/sqrt5) sum_{j<J} alpha_j B_j(A0, n),  W_J = Re[(1+i) sqrt(2/sqrt3) sum_{j<J} beta_j B_j(A1, n)],
C_J = (-1)^n sqrt(pi) Re[(1+i) sqrt(2/sqrt3) sum_{j<J} beta_j Bh_j(A1, n)],  A0 = pi^2/20, A1 = i V/2, V = Cl2(pi/3).
F4 (c(n), v218) = e^{sqrt(Vn)/2}/sqrt(2n) [a+ cos(sqrt(Vn)/2 + pi/4 - pi n/2) + a- cos(sqrt(Vn)/2 + pi/4 + pi n/2)],
F4 (OE(n), v232) = 2 Re{ i^{-n} [ i a+ B_0(iV/8, n) + a- B_0(-iV/8, n) ] },  a+- = (3(2 +- sqrt3))^{-1/4}.
"""
import sys, time, math, pickle, re
import mpmath as mp

T0 = time.time()
HERE = "/home/claude/mock-theta-census/psi_star/"


def pr(s):
    print(s, flush=True)


# ---------------------------------------------------------------- exact series (from my core4b.py)
def one(N):
    return [1] + [0] * (N - 1)


def div_fac(v, e, sg, N):
    w = list(v)
    for i in range(e, N):
        w[i] -= sg * w[i - e]
    return w


def shift_add(out, v, e, c=1):
    N = len(out)
    if e < N:
        for i in range(N - e):
            if v[i]:
                out[i + e] += c * v[i]


def nahm(N, expo, dens):
    out = [0] * N; v = one(N); m = 0
    while expo(m) < N:
        shift_add(out, v, expo(m))
        m += 1
        for e, sg in dens(m):
            v = div_fac(v, e, sg, N)
    return out


def O_ser(N):
    return nahm(N, lambda m: m * (m + 1) // 2, lambda m: [(2 * m, -1)])


def v1_ser(N):
    return nahm(N, lambda m: m * (m + 1) // 2, lambda m: [(2 * m, 1)])


def P_ser(N):
    out = [0] * N; v = one(N); m = 0
    while 2 * m * m < N:
        if m >= 1:
            shift_add(out, v, 2 * m * m, (-1) ** (m - 1))
        v = div_fac(div_fac(v, 4 * m + 1, 1, N), 4 * m + 3, 1, N)
        m += 1
    return out


def theta4_times(v, N):
    out = list(v); k = 1
    while k * k < N:
        c = 2 * (-1) ** k
        for i in range(N - k * k):
            out[i + k * k] += c * v[i]
        k += 1
    return out


# ---------------------------------------------------------------- coefficients
def load_beta():
    mp.mp.dps = 400
    b = {}
    for line in open(HERE + "stress4b/fits_cache.txt"):
        nm, j, re_, im_ = line.split(); j = int(j)
        z = mp.mpc(mp.mpf(re_), mp.mpf(im_))
        # impose the parity (the wrong component is the fit error)
        b[j] = mp.mpc(z.real, 0) if j % 2 == 0 else mp.mpc(0, z.imag)
    return [b[j] for j in range(len(b))]


def load_alpha():
    mp.mp.dps = 130
    d = pickle.load(open(HERE + "stress5/own_layers.pkl", "rb"))
    out = []
    for x in d[(1, 0, 1)]:
        s = x.strip("()"); m = re.match(r"(.+?) ([+-]) (.+)j$", s)
        out.append(mp.mpf(m.group(1)))     # sqrt(2/sqrt5) alpha_j (real)
    return out


# ---------------------------------------------------------------- the series
def B(A, n, j):
    return (A / n) ** (mp.mpf(j + 1) / 2) * mp.besseli(j + 1, 2 * mp.sqrt(A * n))


def Bh(A, n, j):
    return (A / n) ** (mp.mpf(2 * j + 1) / 4) * mp.besseli(j + mp.mpf(1) / 2, 2 * mp.sqrt(A * n))


def consts():
    V = mp.clsin(2, mp.pi / 3)
    return V, mp.pi ** 2 / 20, mp.mpc(0, V / 2), (3 * (2 + mp.sqrt(3))) ** (-0.25), (3 * (2 - mp.sqrt(3))) ** (-0.25)


def C_J(n, J, beta):
    V, A0, A1, ap, am = consts()
    s = mp.fsum(beta[j] * Bh(A1, n, j) for j in range(J))
    return (-1) ** n * mp.sqrt(mp.pi) * ((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * s).real


def W_J(n, J, beta):
    V, A0, A1, ap, am = consts()
    s = mp.fsum(beta[j] * B(A1, n, j) for j in range(J))
    return ((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * s).real


def M_J(n, J, alpha):
    V, A0, A1, ap, am = consts()
    return mp.fsum(alpha[j] * B(A0, n, j) for j in range(J))


def F4_c(n):
    V, A0, A1, ap, am = consts()
    w = mp.sqrt(V * n) / 2
    return mp.exp(w) / mp.sqrt(2 * n) * (ap * mp.cos(w + mp.pi / 4 - mp.pi * n / 2) + am * mp.cos(w + mp.pi / 4 + mp.pi * n / 2))


def F4_OE(n):
    V, A0, A1, ap, am = consts()
    I = mp.mpc(0, 1)
    return 2 * ((I ** (-n)) * (I * ap * B(I * V / 8, n, 0) + am * B(-I * V / 8, n, 0))).real


def grid(lo, hi, k):
    out = sorted(set(int(round(lo * (hi / lo) ** (i / (k - 1)))) for i in range(k)))
    return out


def main(N_c=33000, N_OE=26200):
    pr("== 23c.1 the cut series against exact coefficients ==")
    t = time.time()
    O = O_ser(N_c); c = theta4_times(O, N_c); P = P_ser(N_c); v1 = v1_ser(N_c)
    pr("  exact series to q^%d: OE, c = theta4 O, p, V1 [%.0f s]" % (N_c - 1, time.time() - t))
    # identity (L1): theta4 O = v1(-q) - 2P  (Ramanujan), as a control of the exact series
    bad = sum(1 for i in range(N_c) if c[i] != (v1[i] if i % 2 == 0 else -v1[i]) - 2 * P[i])
    pr("  control: theta4 O = v1(-q) - 2P holds for all %d coefficients: %s" % (N_c, bad == 0))
    beta = load_beta(); alpha = load_alpha()
    mp.mp.dps = 170
    V, A0, A1, ap, am = consts()
    pr("  limsup constants: (a+ + a-)/sqrt2 = %s (text 1.1333); V^{1/4}/sqrt(2 pi) = %s (text 0.40042); 3^{-7/12} = %s (text 0.5268)" % (
        mp.nstr((ap + am) / mp.sqrt(2), 6), mp.nstr(V ** 0.25 / mp.sqrt(2 * mp.pi), 6), mp.nstr(mp.mpf(3) ** (-mp.mpf(7) / 12), 5)))
    # --- Theorem 231, Corollary 82 (a), Theorem 233, Corollary 91 (c), Cor 83 (a)/85 (b) leading term
    pr("-- Theorem 231 (v218): R = c - C_J - F4; R n e^{-x}, x = sqrt(V n)/2; and the other quantities at the same n --")
    pr("   columns: n, J, (c - C_J) sqrt(n) e^{-x} [Cor 82 (a)], R n e^{-x} [Thm 231], (-2p - C_J) e^{-0.4999 sqrt n} [Thm 233], "
       "(-2p - C_J) sqrt(n) e^{-sqrt(Vn)/3} [Cor 91 (c)], ((-1)^n V1 - F4) n e^{-x} [Cor 83 (a)], J-dependence of C (J vs J-5)")
    ns = grid(400, N_c - 1, 22) + [N_c - 2]
    for n in ns:
        J = int(math.isqrt(n) // 2)
        x = mp.sqrt(V * n) / 2
        CJ = C_J(n, J, beta)
        F4 = F4_c(n)
        r82 = (c[n] - CJ) * mp.sqrt(n) * mp.exp(-x)
        r231 = (c[n] - CJ - F4) * n * mp.exp(-x)
        r233 = (-2 * P[n] - CJ) * mp.exp(-mp.mpf(0.4999) * mp.sqrt(n))
        r91 = (-2 * P[n] - CJ) * mp.sqrt(n) * mp.exp(-mp.sqrt(V * n) / 3)
        r83 = ((-1) ** n * v1[n] - F4) * n * mp.exp(-x)
        dJ = (CJ - C_J(n, J - 5, beta)) * mp.exp(-x)
        pr("  n = %5d J = %2d: %9.5f  %9.4f  %10.2e  %9.5f  %9.4f  %9.1e   [%.0f s]" % (
            n, J, float(r82), float(r231), float(r233), float(r91), float(r83), float(dJ), time.time() - T0))
    # --- Corollary 82 (a): the limsup along n with cos(x + pi/4) = +-1, n even (F4 at even n: (-1)^{n/2}(a+ + a-) cos(x + pi/4) ...)
    pr("-- Corollary 82 (a): |c - C_J| sqrt(n) e^{-x} at even n nearest to x + pi/4 = k pi (where the even-n amplitude (a+ + a-)/sqrt2 is attained) --")
    rows = []
    for k in range(10, 300):
        xk = k * mp.pi - mp.pi / 4
        n_real = (2 * xk) ** 2 / V
        if n_real > N_c - 3 or n_real < 2000:
            continue
        n0 = int(n_real)
        for n in (n0 - (n0 % 2), n0 + 2 - (n0 % 2)):
            if n < N_c:
                J = int(math.isqrt(n) // 2); x = mp.sqrt(V * n) / 2
                val = abs(c[n] - C_J(n, J, beta)) * mp.sqrt(n) * mp.exp(-x)
                rows.append((n, float(val)))
    best = sorted(rows, key=lambda r: -r[1])[:6]
    pr("  %d values of n from %d to %d; the largest: %s; mean of all: %.4f   [%.0f s]" % (
        len(rows), rows[0][0], rows[-1][0], ", ".join("%d: %.4f" % r for r in best), sum(r[1] for r in rows) / len(rows), time.time() - T0))
    pr("  the same at odd n, nearest to x + pi/4 = (k + 1/2) pi (odd-n amplitude (a+ - a-)/sqrt2 = %s):" % mp.nstr((ap - am) / mp.sqrt(2), 5))
    rows = []
    for k in range(10, 300):
        xk = (k + 0.5) * mp.pi - mp.pi / 4
        n_real = (2 * xk) ** 2 / V
        if n_real > N_c - 3 or n_real < 2000:
            continue
        n0 = int(n_real)
        for n in (n0 - 1 + (n0 % 2), n0 + 1 + (n0 % 2) - 0):
            if n % 2 == 1 and n < N_c:
                J = int(math.isqrt(n) // 2); x = mp.sqrt(V * n) / 2
                rows.append((n, float(abs(c[n] - C_J(n, J, beta)) * mp.sqrt(n) * mp.exp(-x))))
    best = sorted(rows, key=lambda r: -r[1])[:4]
    pr("  %d values; the largest: %s   [%.0f s]" % (len(rows), ", ".join("%d: %.4f" % r for r in best), time.time() - T0))
    # --- Theorem 243 and Corollary 97
    pr("-- Theorem 243 (v232): R4 = OE - M_J - (-1)^n W_J - F4; R4 n^{5/4} e^{-x}; Cor 97: (OE - M_J - (-1)^n W_J) n^{3/4} e^{-x} --")
    mp.mp.dps = 200
    ns = grid(400, N_OE - 1, 18) + [N_OE - 2, N_OE - 1]
    for n in ns:
        J = int(math.isqrt(n) // 2)
        if J > len(alpha):
            continue
        x = mp.sqrt(V * n) / 2
        MJ = M_J(n, J, alpha); WJ = W_J(n, J, beta); F4 = F4_OE(n)
        R3 = O[n] - MJ - (-1) ** n * WJ
        R4 = R3 - F4
        dM = (MJ - M_J(n, J - 5, alpha)) * mp.exp(-x)
        pr("  n = %5d J = %2d: (OE - M_J - (-1)^n W_J) n^{3/4} e^{-x} = %9.5f;  R4 n^{5/4} e^{-x} = %9.4f;  M_J - M_{J-5}: %9.1e e^{x}   [%.0f s]" % (
            n, J, float(R3 * mp.mpf(n) ** 0.75 * mp.exp(-x)), float(R4 * mp.mpf(n) ** 1.25 * mp.exp(-x)), float(dM), time.time() - T0))
    pr("-- Corollary 97: the limsup of |OE - M_J - (-1)^n W_J| n^{3/4} e^{-x} (text 0.40042); max over all n in [20000, %d] --" % (N_OE - 1))
    best = (0, 0)
    for n in range(20000, N_OE, 31):
        J = int(math.isqrt(n) // 2)
        x = mp.sqrt(V * n) / 2
        val = abs(O[n] - M_J(n, J, alpha) - (-1) ** n * W_J(n, J, beta)) * mp.mpf(n) ** 0.75 * mp.exp(-x)
        if val > best[0]:
            best = (float(val), n)
    pr("  max over n = 20000, 20031, ..., %d: %.5f at n = %d   [%.0f s]" % (N_OE - 1, best[0], best[1], time.time() - T0))


if __name__ == "__main__":
    main()


def block_243_window(N=26200, starts=(1000, 4000, 12000, 20000, 26000)):
    pr("-- Theorem 243: R4 n^{5/4} e^{-x} at 12 consecutive n (all residues mod 4) in five windows --")
    O = O_ser(N); beta = load_beta(); alpha = load_alpha()
    mp.mp.dps = 200
    V = consts()[0]
    for s in starts:
        vals = []
        for n in range(s, s + 12):
            J = int(math.isqrt(n) // 2)
            x = mp.sqrt(V * n) / 2
            R4 = O[n] - M_J(n, J, alpha) - (-1) ** n * W_J(n, J, beta) - F4_OE(n)
            vals.append(float(R4 * mp.mpf(n) ** 1.25 * mp.exp(-x)))
        pr("  n = %d ... %d: %s; max |.| = %.3f   [%.0f s]" % (s, s + 11, " ".join("%.2f" % v for v in vals), max(abs(v) for v in vals), time.time() - T0))
