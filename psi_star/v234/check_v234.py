"""Independent check of addendum v234 (Claude Opus, 18 Dec 2026). Own code; nothing from cyclic.py.

A. Lemma P308 (a)-(c) and Lemma P309 (d) at random z (on and off the unit circle), both saddles,
   with the amplitude built directly as in v231 (A(h/m; z) = sum_r z^r zeta^{r(r+1)/2} prod_{k<=r} y(1 + zeta^k y)).
B. Theorem 245 (b), (d) at random complex z (not used in v234: z far from the circle), both saddles,
   and (c) as an equivalence: at every root x of T_m(x; zeta) (both roots w), A = 0 iff S_m = -w.
C. Lemma P310 and Corollary 99 (a)-(c) for all fractions with odd m <= 81 (v234: 75 and 45).
D. Observation M97 (a) extended: odd m <= 41 (v234: <= 27), all roots of T_m(x; zeta)/x on |x| = 1,
   zeros of A with |w| < 1 on the unit circle.
"""
import random
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, polyroots, cos, fabs
mp.dps = 50
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg)
def e(s): return exp(2j * pi * s)
phi = (1 + sqrt(5)) / 2

def ST(x, q, K):
    """S_k, T_k for k = -1..K from P_k = P_{k-1} + x q^{k-1} P_{k-2}."""
    S = {-1: mpc(0), 0: mpc(1)}; T = {-1: mpc(1), 0: mpc(0)}
    for k in range(1, K + 1):
        S[k] = S[k-1] + x * q**(k-1) * S[k-2]; T[k] = T[k-1] + x * q**(k-1) * T[k-2]
    return S, T
def amp(z, zeta, y, m):
    """A = W_0 and the c_r, directly."""
    c = [mpc(1)]
    for r in range(1, m + 1):
        c.append(c[-1] * z * y * zeta**r * (1 + zeta**r * y))
    return c
def W(c, zeta, j, m): return sum(c[r] * zeta**(j * r) for r in range(m))
def roots_w(z, m):
    d = sqrt(1 + 4 * z**(-m)); return (-1 + d) / 2, (-1 - d) / 2

random.seed(3)
print("A. Lemma P308, P309 (d)")
worst_a = worst_c = worst_d = 0
for m, h in [(3, 1), (5, 2), (7, 3), (9, 4), (11, 5), (15, 4), (21, 8)]:
    zeta = e(mpf(h) / m)
    for z in [e(mpf(random.random())), mpc(random.uniform(.3, 2), random.uniform(-1, 1)), mpc(-.7, .2)]:
        for w in roots_w(z, m):
            y = w ** (mpf(1) / m)
            c = amp(z, zeta, y, m)
            worst_a = max(worst_a, abs(c[m] - c[0]))
            Ws = [W(c, zeta, j, m) for j in range(m + 3)]
            V = [(z * y)**j * zeta**(j * (j + 1) // 2) * Ws[j % m] for j in range(m + 3)]
            x = 1 / z
            worst_c = max(worst_c, max(abs(V[j] - V[j+1] - x * zeta**(-(j+1)) * V[j+2]) for j in range(m)),
                          abs(V[m] - V[0] / (1 + w)))
            S, T = ST(x, zeta, m)
            worst_d = max(worst_d, abs(S[m] + T[m-1] - 1), abs(S[m]*T[m-1] - S[m-1]*T[m] + x**m))
ok(worst_a < 1e-40, "P308 (a): c_{r+m} = c_r, both saddles, 42 cases: %.1e" % worst_a)
ok(worst_c < 1e-35, "P308 (c): the recurrence of V and V_{j+m} = V_j/(1 + w): %.1e" % worst_c)
ok(worst_d < 1e-35, "P309 (d): S_m + T_{m-1} = 1 and S_m T_{m-1} - S_{m-1} T_m = -x^m: %.1e" % worst_d)

print("B. Theorem 245")
wb = wd = 0
for m, h in [(5, 1), (7, 2), (9, 2), (13, 6), (15, 7), (25, 3)]:
    zeta, zetab = e(mpf(h) / m), e(-mpf(h) / m)
    for z in [mpc(random.uniform(-3, 3), random.uniform(-3, 3)) for _ in range(3)]:
        x = 1 / z
        S, T = ST(x, zeta, m)
        for w in roots_w(z, m):
            y = w ** (mpf(1) / m)
            c = amp(z, zeta, y, m); W0 = W(c, zeta, 0, m); W1 = W(c, zeta, 1, m)
            V0, V1 = W0, z * y * zeta * W1
            # N (V0, V1) = (1 + w)(V0, V1)
            wb = max(wb, abs(S[m]*V0 + T[m]*V1 - (1 + w)*V0), abs(S[m-1]*V0 + T[m-1]*V1 - (1 + w)*V1),
                     abs(S[m] + T[m-1] - 1), abs(S[m]*T[m-1] - S[m-1]*T[m] + z**(-m)))
            ct = amp(z, zetab, y, m); Wt0 = W(ct, zetab, 0, m)
            wd = max(wd, abs(W0 * Wt0 - m * (w + S[m]) / ((1 + w) * z * y * (1 + y))) / max(1, abs(W0 * Wt0)))
ok(wb < 1e-30, "(b): eigenvector, trace, determinant at 18 random z with |z| up to 4, both saddles: %.1e" % wb)
ok(wd < 1e-30, "(d): W0 W~0 = m (w + S_m)/((1 + w) z y (1 + y)), same cases: %.1e (relative)" % wd)
mx_zero = mx_nz = 0; n_roots = n_zero = n_both = 0; minA = mpf(1)
for m, h in [(5, 1), (5, 2), (7, 1), (9, 2), (11, 3), (13, 5), (15, 2), (15, 4), (17, 6)]:
    zeta = e(mpf(h) / m)
    # coefficients of T_m(x; zeta)/x = sum_i x^i zeta^{i^2+i} [m-1-i; i]
    def qbin(n, k, q):
        if k < 0 or k > n: return mpc(0)
        r = mpc(1)
        for l in range(1, k + 1): r *= (1 - q**(n - k + l)) / (1 - q**l)
        return r
    co = [zeta**(i*i + i) * qbin(m - 1 - i, i, zeta) for i in range((m - 1)//2 + 1)]
    for x in polyroots(co[::-1], maxsteps=200, extraprec=200):
        z = 1 / x; S, T = ST(x, zeta, m); n_roots += 1
        for w in roots_w(z, m):
            y = w ** (mpf(1) / m); A = W(amp(z, zeta, y, m), zeta, 0, m)
            crit = abs(S[m] + w) < 1e-25
            if crit: n_zero += 1; mx_zero = max(mx_zero, abs(A))
            else: minA = min(minA, abs(A) / max(1, abs(z)**m))
ok(mx_zero < 1e-25 and minA > 1e-10, "(c) at all %d roots x of T_m(x; zeta), both saddles: A = 0 exactly where S_m = -w (%d cases, |A| <= %.1e there; elsewhere |A| >= %.1e)" % (n_roots, n_zero, mx_zero, minA))

print("C. Lemma P310, Corollary 99")
bad310 = bad99 = 0; nfr = 0; zeros0 = []; zeros1 = []
w = 1 / phi
for m in range(3, 82, 2):
    y = phi ** (-mpf(1) / m)
    for h in range(1, m):
        if gcd(h, m) != 1: continue
        nfr += 1; zeta = e(mpf(h) / m)
        S, T = ST(mpc(1), zeta, m)
        if m % 5 in (1, 4): want = (1, 1)
        elif m % 5 in (2, 3): want = (0, 1)
        else: want = (-2 * cos(4 * pi * h / 5), 0)
        bad310 += abs(S[m] - want[0]) > 1e-30 or abs(abs(T[m]) - want[1]) > 1e-30
        if m <= 61:
            c = amp(mpc(1), zeta, y, m); A = W(c, zeta, 0, m); A1 = W(c, zeta, 1, m)
            pred = m * w * (w + S[m]) / (y * (1 + y))
            bad99 += abs(abs(A)**2 - pred.real) > 1e-28 or abs(pred.imag) > 1e-30
            if abs(A) < 1e-25: zeros0.append((h, m))
            if abs(A1) < 1e-25: zeros1.append((h, m))
ok(bad310 == 0, "Lemma P310 at all %d fractions with odd 3 <= m <= 81" % nfr)
ok(bad99 == 0, "Corollary 99 (a): |A|^2 = m w (w + S_m)/(y(1 + y)) at all fractions with odd m <= 61")
ok(all(m % 5 == 0 and h % 5 in (2, 3) for h, m in zeros0) and all(m % 5 == 0 and h % 5 in (1, 4) for h, m in zeros1)
   and len(zeros0) == len(zeros1) == sum(1 for m in range(5, 62, 10) for h in range(1, m) if gcd(h, m) == 1 and h % 5 in (2, 3)),
   "Corollary 99 (c): A(h/m; 1) = 0 at %d fractions (all 5 | m, h = +-2), A(h/m; zeta) = 0 at %d (all 5 | m, h = +-1), odd m <= 61" % (len(zeros0), len(zeros1)))

print("D. Observation M97")
mp.dps = 30
found = []; nr = 0
for m in range(3, 42, 2):
    for h in range(1, m):
        if gcd(h, m) != 1: continue
        zeta = e(mpf(h) / m)
        def qbin(n, k, q):
            if k < 0 or k > n: return mpc(0)
            r = mpc(1)
            for l in range(1, k + 1): r *= (1 - q**(n - k + l)) / (1 - q**l)
            return r
        co = [zeta**(i*i + i) * qbin(m - 1 - i, i, zeta) for i in range((m - 1)//2 + 1)]
        rts = polyroots(co[::-1], maxsteps=400, extraprec=300) if len(co) > 1 else []
        for x in rts:
            nr += 1
            if abs(abs(x) - 1) > 1e-15: continue
            z = 1 / x; S, T = ST(x, zeta, m)
            for w_ in roots_w(z, m):
                if abs(w_) < 1 - 1e-12 and abs(S[m] + w_) < 1e-15:
                    found.append((h, m, z))
expected = all((m % 5 == 0) and ((abs(z - 1) < 1e-12 and h % 5 in (2, 3)) or (abs(z - e(mpf(h) / m)) < 1e-12 and h % 5 in (1, 4))) for h, m, z in found)
nexp = sum(1 for m in range(5, 42, 10) for h in range(1, m) if gcd(h, m) == 1)
ok(expected and len(found) == nexp, "M97 (a) for odd m <= 41: %d roots of T_m/x; zeros of A on |z| = 1 with |w| < 1: %d, all z = 1 (h = +-2) or z = zeta (h = +-1) at 5 | m (expected %d)" % (nr, len(found), nexp))
print("\n%d of %d checks passed" % (N_OK, N_ALL))
