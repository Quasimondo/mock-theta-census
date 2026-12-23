"""Checks for Sections 5 to 9 of the paper (Faddeev's function at real b, the critical points, the two state
integrals, the kernel integral), in floating point.

Phi_b at real b is computed from Faddeev's integral (5.1) (in the form (5.3), for |Im w| < pi) and continued by the
functional equations of Lemma 5.1 (ii). Groups 1, 3, 4 use mpmath (25 digits); groups 2, 5, 6 use numpy in double
precision (see the comment before group 2).
 1. Lemma 5.1: at complex b the integral (5.1) equals the quotient of products (2.1); at real b, |Phi_b| = 1 on the
    real line; the inversion relation.
 2. Lemma 5.2: (i) sup of |Lambda(w) + Li_2(-e^w)/t| e^(-Re w/2) on a grid of the half-strip, five x (real and
    complex, up to the ends of the range); (ii) Lambda(w) + Li_2(-e^w)/t = O(|t|) at an interior point.
 3. Lemma 6.1: the arguments, V'(w_0) = V'(w_1) = 0, Im V = -Vol, +Vol, for 9 values of a.
 4. Lemma 7.1 (i), (ii), (iii) on a grid of the line, 9 values of a; Lemma 8.1: the five formulas for Im V on the
    contour C against V computed from its definition, and the minimum at w_0.
 5. Theorem 2.3 at real x = 1/8, 1/16, 1/32, 1/64 and a = 0.5, 0.3, 0.75: the two state integrals, taken over the
    contours of the proofs (the line of Section 7, the contour C of Section 8), divided by the two formulas of the
    theorem with the stated square roots; the deviation from 1 must fall with x. At x = 1/8 the same integrals over
    L (the definition) are compared with them, and the integral over L at two values of delta.
 6. Proposition 9.1: |P J(a/b)| against the bound 1/(2 sqrt2 sin(pi a)); J over L against J over the real line.
Usage: python3 verify_saddle.py        (about 3 minutes; needs mpmath and numpy)
"""
import mpmath as mp
mp.mp.dps = 25
pi, I1 = mp.pi, mp.mpc(0, 1)
fails = 0
def report(name, ok, info=""):
    global fails
    fails += (not ok)
    print(("PASS  " if ok else "FAIL  ") + name + ("  (" + info + ")" if info else ""))
def Lam(w, x):                                               # (5.3): the contour passes above 0, here along Im sigma = 0.3
    f = lambda s: mp.exp(-I1 * w * (s + 0.3j)) / (4 * (s + 0.3j) * mp.sinh(pi * (s + 0.3j)) * mp.sinh(pi * x * (s + 0.3j)))
    return mp.quad(f, mp.linspace(-40, 40, 81))
def PhiReal(y, x):                                           # Phi_b(y), real b = sqrt(x), any y, by the functional equation in i/b
    b = mp.sqrt(x); w = 2 * pi * b * y; p = mp.exp(-pi * I1 / x); N = int(mp.floor((mp.im(w) + pi) / (2 * pi)))
    val = mp.exp(Lam(w - 2 * pi * I1 * N, x)); ev = mp.exp((w - 2 * pi * I1 * N) / x)
    if N > 0:
        for j in range(N): val = val / (1 + p ** (-1) * ev * p ** (-2 * j))           # Phi(y+i/b) = Phi(y)/(1+e^{2 pi y/b}/p)
    if N < 0:
        for j in range(-N): val = val * (1 + p ** (-1) * ev * p ** (2 * (j + 1)))
    return val
def li2(z): return mp.polylog(2, z)
def bw(z): return mp.im(li2(z)) + mp.arg(1 - z) * mp.log(abs(z))
def roots(a):
    z = mp.exp(2 * pi * I1 * a); d = mp.sqrt(1 + 4 / z)
    r = [(-1 + d) / 2, (-1 - d) / 2]
    W = r[0] if mp.im(r[0]) > 0 else r[1]
    return W, -1 - W
def V(w, a, k): return -w * w / 2 - 2 * pi * I1 * (a + k) * w + li2(-mp.exp(w))
# 1 ----------------------------------------------------------------------------------------------------
err = mp.mpf(0)
xc = mp.mpc("0.1", "0.08"); bc = mp.sqrt(xc); qc = mp.exp(2 * pi * I1 * xc); pc = mp.exp(-pi * I1 / xc)
for y in (mp.mpf("0.3"), mp.mpc("-0.5", "0.2"), mp.mpc("0.8", "-0.3")):
    prod = mp.qp(-mp.exp(pi * I1 * xc) * mp.exp(2 * pi * bc * y), qc) / mp.qp(-pc * mp.exp(2 * pi * y / bc), pc ** 2)
    err = max(err, abs(mp.exp(Lam(2 * pi * bc * y, xc)) / prod - 1))
for x in (mp.mpf("0.25"), mp.mpf("0.07")):
    t = -2 * pi * I1 * x
    for y in (mp.mpf("0.4"), mp.mpf("-1.3"), mp.mpf("2.2")):
        err = max(err, abs(abs(PhiReal(y, x)) - 1))
        err = max(err, abs(PhiReal(y, x) * PhiReal(-y, x) / (mp.exp(-t / 24 + pi ** 2 / (6 * t)) * mp.exp(pi * I1 * y * y)) - 1))
report("1. Lemma 5.1: the integral against the products at complex b; |Phi_b| = 1 and the inversion relation at real b", err < mp.mpf(10) ** -15, "largest error %s" % mp.nstr(err, 3))
# 2 ----------------------------------------------------------------------------------------------------
# From here on Faddeev's integral is computed in double precision with numpy: trapezoidal rule with step 0.05 on the
# line Im sigma = 0.3 (the error of the rule is of the order exp(-2 pi 0.3/0.05) for an integrand analytic in the strip
# 0 < Im sigma < 1); the range of sigma is 11/Re(x), where 1/sinh(pi x sigma) has fallen below 1e-14. For Re w > 0
# the inversion relation (5.4) is used, so that the integrand never grows. The integral over L is taken at
# delta = 0.75, where the integrand is smallest (at small delta the growing factor exp(2 pi u y) costs digits).
import numpy as np
def logsinh(u):                                              # log sinh(u), without overflow
    sg = np.where(u.real >= 0, 1.0, -1.0)
    return np.where(sg > 0, 0.0, 1j * np.pi) + sg * u - np.log(2.0) + np.log1p(-np.exp(-2 * sg * u))
def LamN(w, x):                                              # for Re w > 0 through the inversion relation (5.4)
    w = np.atleast_1d(np.asarray(w, dtype=complex)); x = complex(x); h = 0.05; t = -2j * np.pi * x
    S = np.arange(-11 / x.real, 11 / x.real + h / 2, h) + 0.3j
    lker = -np.log(4 * S) - logsinh(np.pi * S) - logsinh(np.pi * x * S)
    right = w.real > 0; wl = np.where(right, -w, w); out = np.empty(len(w), dtype=complex)
    for i in range(0, len(w), 200):
        out[i:i + 200] = np.exp(-1j * np.outer(wl[i:i + 200], S) + lker).sum(axis=1) * h
    return np.where(right, -out - t / 24 + np.pi ** 2 / (6 * t) + w * w / (2 * t), out)
def invPhiW(w, x):                                           # 1/Phi_b at y = w/(2 pi b), real b = sqrt(x), any complex w
    w = np.atleast_1d(np.asarray(w, dtype=complex)); p = np.exp(-1j * np.pi / x)
    N = np.floor((w.imag + np.pi) / (2 * np.pi)).astype(int); ws = w - 2j * np.pi * N
    val = np.exp(-LamN(ws, x))
    for n in np.unique(N):
        if n == 0: continue
        m = N == n; ev = np.exp(ws[m] / x)
        for j in range(abs(n)):
            if n > 0: val[m] = val[m] * (1 + ev * p ** (-(2 * j + 1)))
            else: val[m] = val[m] / (1 + ev * p ** (2 * j + 1))
    return val
def PhiN(y, x): return 1 / invPhiW(2 * np.pi * np.sqrt(x) * np.atleast_1d(np.asarray(y, dtype=complex)), x)
def li2N(z): return complex(mp.polylog(2, complex(z)))
sup = 0.0; rel = []
for x in (0.5, 0.25, 0.05, 0.03 + 0.04j, 0.1 * np.exp(1j * np.pi / 3)):
    t = -2j * np.pi * x
    for re_ in (0.0, -0.5, -2.0, -6.0):
        for im_ in (-np.pi, -2.0, 0.0, 1.5, np.pi):
            w = complex(re_, im_ * (1 - 1e-9))
            sup = max(sup, abs(LamN(w, x)[0] + li2N(-np.exp(w)) / t) * np.exp(-re_ / 2))
for x in (0.1, 0.05, 0.025, 0.0125):
    t = -2j * np.pi * x; w = 0.7 + 1.9j
    rel.append(abs(LamN(w, x)[0] + li2N(-np.exp(w)) / t) / abs(t))
chk = abs(LamN(0.7 + 1.9j, 0.125)[0] - complex(Lam(mp.mpc("0.7", "1.9"), mp.mpf("0.125"))))
report("2. Lemma 5.2: (i) the supremum on the grid is bounded; (ii) the remainder divided by |t| is bounded as x -> 0", sup < 1 and max(rel) < 0.1 and chk < 1e-10, "sup %.4f; remainders/|t| %s; numpy against mpmath %.1e" % (sup, ", ".join("%.4f" % r for r in rel), chk))
# 3, 4 -------------------------------------------------------------------------------------------------
AS = [mp.mpf(s) for s in ("0.03", "0.1", "0.25", "0.4", "0.5", "0.62", "0.8", "0.9", "0.97")]
err = mp.mpf(0); ok4 = True
for a in AS:
    W, W1 = roots(a); w0 = mp.log(W); w1 = mp.log(W1); vol = abs(bw(-W))
    err = max(err, abs(mp.arg(W) + mp.arg(1 + W) - 2 * pi * (1 - a)), abs(mp.arg(W1) + mp.arg(1 + W1) + 2 * pi * a))
    err = max(err, abs(-w0 - 2 * pi * I1 * (a - 1) - mp.log(1 + W)), abs(-w1 - 2 * pi * I1 * a - mp.log(1 + W1)))
    err = max(err, abs(mp.im(V(w0, a, -1)) + vol), abs(mp.im(V(w1, a, 0)) - vol))
    r1, e1 = mp.re(w1), mp.im(w1); ok4 &= (-2 * pi * a < e1 < -pi * a)
    for k in range(-60, 61):
        if k == 0: continue
        r = r1 + mp.mpf(k) / 6; w = mp.mpc(r, e1)
        dI = mp.im(V(w, a, 0)) - mp.im(V(w1, a, 0)); dR = mp.re(V(w, a, 0)) - mp.re(V(w1, a, 0))
        ok4 &= (dI > 0) and (dR < 0)
    # the contour C of Section 8
    r0, e0 = mp.re(w0), mp.im(w0); es = 2 * pi * (1 - a); eps = mp.mpf(10) ** -15
    Vm = lambda w: V(w, a, -1)
    for r in (mp.mpf("-0.3"), mp.mpf("-2.5")):                # C_1: periodic series = principal value at r + 0i
        val = -(r + 2 * pi * I1) ** 2 / 2 - 2 * pi * I1 * (a - 1) * (r + 2 * pi * I1) + li2(-mp.exp(r))
        ok4 &= abs(mp.im(val) - 2 * pi * a * abs(r)) < mp.mpf(10) ** -18
    for e in (mp.mpf("3.5"), mp.mpf("5.0"), mp.mpf("6.1")):   # C_2
        val = -(I1 * e) ** 2 / 2 - 2 * pi * I1 * (a - 1) * I1 * e + li2(mp.exp(I1 * (e - pi)))
        ok4 &= abs(mp.im(val) - mp.clsin(2, e - pi)) < mp.mpf(10) ** -18 and mp.clsin(2, e - pi) >= 0
    for frac in (mp.mpf("0.3"), mp.mpf("0.9")):               # C_3: boundary value from inside the strip
        r = frac * r0; w = mp.mpc(r, pi * (1 - eps))
        ok4 &= abs(mp.im(Vm(w)) - ((es - pi) * r if r <= 0 else -2 * pi * a * r)) < mp.mpf(10) ** -10
    prev = None; mono = True                                   # C_4: decreasing on (0, eta_0], increasing on [eta_0, pi)
    for k in range(1, 200):
        e = pi * k / 200; val = mp.im(Vm(mp.mpc(r0, e)))
        if prev is not None: mono &= ((val < prev) if e <= e0 else (val > prev) or (e - pi / 200 < e0))
        prev = val; ok4 &= (val >= -vol - mp.mpf(10) ** -18)
    ok4 &= mono
    for r in (r0 + 1, r0 + 4): ok4 &= abs(mp.im(Vm(mp.mpc(r, 0))) - es * r) < mp.mpf(10) ** -18   # C_5
report("3. Lemma 6.1: arguments, critical points, Im V = -Vol and +Vol, nine values of a", err < mp.mpf(10) ** -20, "largest error %s" % mp.nstr(err, 3))
report("4. Lemma 7.1 on the line (120 points for each a) and Lemma 8.1 on the contour C, nine values of a", ok4)
# 5 ----------------------------------------------------------------------------------------------------
# The integrals of (5.5) are taken over the contours of the proofs: the line Im w = eta_1 (Section 7) and the
# contour C (Section 8), where the integrand has no cancellation; at X = 8 they are compared with the integral over L.
def Qf(w, ap): return -w * w / 2 - 2j * np.pi * ap * w
def piece(f, a_, b_, n=1200):                                # Gauss-Legendre on the segment from a_ to b_
    xg, wg = np.polynomial.legendre.leggauss(n); mid = (a_ + b_) / 2; half = (b_ - a_) / 2
    return (f(mid + half * xg) * wg).sum() * half
def I_dec(a, x, w1):
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a) / t) * invPhiW(w, x)
    R = 10.0 + 280 * x                                       # the integrand falls like exp(-const |Re w|/x) only
    return (piece(f, w1 - R, w1, 3000) + piece(f, w1, w1 + R, 3000)) / (2 * np.pi * b)
def I_gro(a, x, w0):
    t = -2j * np.pi * x; b = np.sqrt(x); f = lambda w: np.exp(Qf(w, a - 1) / t) * invPhiW(w, x)
    r0 = w0.real; R1 = 6.0 / a + 2; R5 = abs(r0) + 6.0 / (1 - a) + 2
    tot = piece(f, -R1 + 2j * np.pi, 2j * np.pi) + piece(f, 2j * np.pi, 1j * np.pi) + piece(f, 1j * np.pi, r0 + 1j * np.pi)
    tot += piece(f, r0 + 1j * np.pi, w0) + piece(f, w0, complex(r0, 0)) + piece(f, complex(r0, 0), complex(R5, 0))
    return tot / (2 * np.pi * b)
def I_L(ap, x, delta=0.75, R=8.0, h=0.004):
    b = np.sqrt(x); d = np.exp(-1j * delta); y = d * np.arange(-R, R + h / 2, h)
    return (np.exp(-1j * np.pi * y * y + 2 * np.pi * (ap / b) * y) * invPhiW(2 * np.pi * b * y, x)).sum() * h * d
out = []; ok5 = True; cmpL = 0.0
for a in (0.5, 0.3, 0.75):
    W, W1 = roots(mp.mpf(a)); w0 = mp.log(W); w1 = mp.log(W1); devs = []
    for X in (8, 16, 32, 64):
        x = 1.0 / X; t = mp.mpc(0, -2 * mp.pi / X); b = mp.sqrt(mp.mpf(1) / X)
        s1 = mp.sqrt(2 * pi * t * (1 + W1) / (1 + 2 * W1))                         # principal
        s0 = mp.sqrt(2 * pi * t * (1 + W) / (1 + 2 * W))
        if mp.re(I1 * s0) < 0: s0 = -s0                                           # product with i has positive real part
        idec = I_dec(a, x, complex(w1)); igro = I_gro(a, x, complex(w0))
        if X == 8: cmpL = max(cmpL, abs(I_L(a, x) / idec - 1), abs(I_L(a - 1, x) / igro - 1))
        dec = idec / complex(s1 / (2 * pi * b) * mp.exp(V(w1, mp.mpf(a), 0) / t))
        gro = igro / complex(s0 / (2 * pi * b) * mp.exp(V(w0, mp.mpf(a), -1) / t))
        devs.append((abs(dec - 1), abs(gro - 1)))
    ok5 &= all(devs[i + 1][j] < 0.75 * devs[i][j] for i in range(3) for j in range(2)) and max(devs[3]) < 0.05
    out.append("a = %.2f: " % a + "; ".join("X = %d: %.1e, %.1e" % (X, dv[0], dv[1]) for X, dv in zip((8, 16, 32, 64), devs)))
i1 = I_L(0.3, 0.125, delta=0.6, R=10.0); i2 = I_L(0.3, 0.125, delta=0.9, R=10.0)
ok5 &= abs(i2 / i1 - 1) < 1e-8 and cmpL < 1e-8
report("5. Theorem 2.3 at real x = 1/X: |ratio - 1| for the decaying and the growing integral falls with x; the contours of Sections 7, 8 against L at X = 8; independence of delta", ok5, " | ".join(out) + " | against L: %.1e; two values of delta: %.1e" % (cmpL, abs(i2 / i1 - 1)))
# 6 ----------------------------------------------------------------------------------------------------
ok6 = True; big = 0.0; errJ = 0.0
def Jint(y, a, x):
    b = np.sqrt(x); s_ = y / b
    return np.exp(-1j * np.pi * y * y) * invPhiW(2 * np.pi * b * y, x) / (np.exp(-2 * np.pi * a * s_) + np.exp(2 * np.pi * (1 - a) * s_))
for x in (0.5, 0.25, 0.125, 0.0625):
    b = np.sqrt(x); h = 0.02; R = 32.0 * b
    for a in (0.15, 0.284, 0.5, 0.8):
        Jr = Jint(np.arange(-R, R + h / 2, h), a, x).sum() * h
        ratio = abs(Jr) / (np.sqrt(2) * b) * 2 * np.sqrt(2) * np.sin(np.pi * a)   # |P| = 1/(sqrt2 b) at real x
        big = max(big, ratio); ok6 &= bool(ratio <= 1)
        if x == 0.125 and a == 0.5:
            d = np.exp(-0.2j); JL = Jint(d * np.arange(-8.0, 8.0 + h / 8, h / 4), a, x).sum() * h / 4 * d
            errJ = abs(JL / Jr - 1)
report("6. Proposition 9.1: |P J(a/b)| 2 sqrt2 sin(pi a) <= 1 (four x, four a); J over L equals J over the real line", ok6 and errJ < 1e-8, "largest value %.4f; relative difference %.1e" % (big, errJ))
print("failures:", fails)
