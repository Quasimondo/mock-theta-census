"""Independent check of Sections 5-10 of the z-family paper, Part I
(papers/zfamily-1-exact-formula/main.tex), by Claude Opus 5.5.

Nothing is imported from anc/.  Faddeev's function at real b is computed
from its integral (5.x) on the line Im sigma = 1/2 by the trapezoid rule,
extended outside the strip by the functional equation, and compared with
the product formula at complex x.  The integrals I, J are then computed on
L and, independently, on the paper's contours, and compared with
  - Theorem 2.4 (even X) against the finite sum,
  - Theorem 2.3 (i), (ii) at real x = 1/X (relative error ~ C/X),
  - Lemma 10.4 and the formula for |Pi|, Theorem 2.5, Corollary 10.5,
  - Remark 10.6 (figure-eight knot).
Lemmas 5.2, 5.3 (i)-(ii), 6.1, 7.1, 8.1 and the sector bound of Section 8
are checked pointwise on grids.
"""
import numpy as np, mpmath as mp, sys

PI = np.pi
ok_all = True
def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""))
    sys.stdout.flush()

# ---------------------------------------------------------------- Faddeev
def logsinh(z):
    z = np.asarray(z, complex)
    pos = z.real >= 0
    out = np.empty_like(z)
    zp = z[pos]; zn = z[~pos]
    out[pos] = zp - np.log(2) + np.log1p(-np.exp(-2 * zp))
    out[~pos] = 1j * PI - zn - np.log(2) + np.log1p(-np.exp(2 * zn))
    return out

def lam_strip(w, x, h=0.08):
    """Lambda(w) = log Phi_b(w/(2 pi b)) from the integral, |Im w| <= pi."""
    w = np.atleast_1d(np.asarray(w, complex))
    S = 45.0 / (PI * min(x.real, 1.0) if np.iscomplexobj(x) else PI * x) + 25
    s = np.arange(-S, S + h / 2, h)
    sig = s + 0.5j
    lw = -np.log(4 * sig) - logsinh(PI * sig) - logsinh(PI * x * sig)
    out = np.empty(len(w), complex)
    for i in range(0, len(w), 150):
        ww = w[i:i + 150]
        out[i:i + 150] = h * np.exp(-1j * np.outer(ww, sig) + lw).sum(axis=1)
    return out

def lam_strip_stable(w, x):
    """lam_strip, with Re w > 0 taken from Re w < 0 by the inversion relation (5.7),
    which is tested on its own above; the integral at large Re w > 0 cancels badly."""
    w = np.atleast_1d(np.asarray(w, complex)); t = -2j * PI * x
    out = np.empty(len(w), complex)
    neg = w.real <= 0
    if neg.any():
        out[neg] = lam_strip(w[neg], x)
    if (~neg).any():
        wp = w[~neg]
        out[~neg] = -lam_strip(-wp, x) - t / 24 + PI ** 2 / (6 * t) + wp ** 2 / (2 * t)
    return out

def lam(w, x):
    """Lambda anywhere, via Phi(w+2 pi i) = Phi(w)/(1+p^{-1}e^{w/x})."""
    w = np.atleast_1d(np.asarray(w, complex))
    p = np.exp(-1j * PI / x)
    N = np.zeros(len(w), int)
    up = w.imag > PI
    N[up] = np.ceil((w.imag[up] - PI) / (2 * PI)).astype(int)
    dn = w.imag < -PI
    N[dn] = -np.ceil((-PI - w.imag[dn]) / (2 * PI)).astype(int)
    base = lam_strip_stable(w - 2j * PI * N, x)
    corr = np.zeros(len(w), complex)
    for i in np.nonzero(N)[0]:
        n = N[i]
        if n > 0:   # 1/Phi(w) = prod_{j<n}(1+p^{2j+1}e^{w/x}) / Phi(w-2 pi i n)
            j = np.arange(n)
            corr[i] = -np.sum(np.log(1 + p ** (2 * j + 1) * np.exp(w[i] / x)))
        else:       # 1/Phi(w) = 1/(Phi(w+2 pi i m) prod_{j<m}(1+p^{-(2j+1)}e^{w/x}))
            m = -n; j = np.arange(m)
            corr[i] = np.sum(np.log(1 + p ** (-(2 * j + 1)) * np.exp(w[i] / x)))
    return base + corr

def phi_prod(w, x, K=400):
    q = np.exp(2j * PI * x); p = np.exp(-1j * PI / x)
    num = np.prod([1 + np.exp(1j * PI * x) * q ** k * np.exp(w) for k in range(K)], axis=0)
    den = np.prod([1 + p * p ** (2 * k) * np.exp(w / x) for k in range(K)], axis=0)
    return num / den

print("== Section 5: Faddeev's function")
x = 0.3 * np.exp(0.35j)
ws = np.array([0.4 - 0.7j, -1.1 + 2.0j, 0.9 + 2.9j, -0.5 - 2.5j])
d = np.max(np.abs(np.exp(lam_strip(ws, x)) / phi_prod(ws, x) - 1))
report("Lemma 5.1 (i): integral (5.1)/(5.6) = product (2.2) at x=0.3e^{0.35i}", d < 1e-9, "max rel %.1e" % d)
t = -2j * PI * x
lhs = lam_strip(ws, x) + lam_strip(-ws, x)
rhs = -t / 24 + PI ** 2 / (6 * t) + ws ** 2 / (2 * t)
d = np.max(np.abs(np.exp(lhs - rhs) - 1))
report("Lemma 5.1 (ii) / (5.7): inversion relation at complex x", d < 1e-9, "%.1e" % d)
for x in [0.5, 0.2]:
    t = -2j * PI * x
    ws = np.array([0.3 - 0.4j, -1.7 + 2.2j, 2.5 - 3.0j])
    lhs = lam_strip(ws, x) + lam_strip(-ws, x)
    rhs = -t / 24 + PI ** 2 / (6 * t) + ws ** 2 / (2 * t)
    d1 = np.max(np.abs(np.exp(lhs - rhs) - 1))
    wr = np.linspace(-6, 6, 13)
    d2 = np.max(np.abs(np.abs(np.exp(lam_strip(wr, x))) - 1))
    report("Lemma 5.1 (ii),(iii) at real x=%g: inversion, |Phi|=1 on R" % x, d1 < 1e-9 and d2 < 1e-9, "%.1e %.1e" % (d1, d2))
# functional equation in w at real x where both points lie in the domain of (5.6)
x = 0.5; p = np.exp(-1j * PI / x)
w = np.array([0.7 - 3.1j, -0.4 - 3.3j, 1.2 - 2.9j])
lhs = np.exp(lam_strip(w + 2j * PI, x)); rhs = np.exp(lam_strip(w, x)) / (1 + np.exp(w / x) / p)
d = np.max(np.abs(lhs / rhs - 1))
report("Lemma 5.1 (ii): Phi(w+2 pi i) = Phi(w)/(1+p^{-1}e^{w/x}) (x=1/2, from the integral)", d < 1e-8, "%.1e" % d)
x = 0.3 * np.exp(0.35j)
w = np.array([0.7 - 0.6j, -0.4 + 0.3j])
lhs = phi_prod(w + 2j * PI * x, x); rhs = phi_prod(w, x) / (1 + np.exp(1j * PI * x) * np.exp(w))
report("Lemma 5.1 (ii): Phi(y+ib) = Phi(y)/(1+q^{1/2}e^{2 pi b y}) (product)", np.max(np.abs(lhs / rhs - 1)) < 1e-10)
# shifted Lambda vs product at complex x outside the strip
x = 0.3 * np.exp(0.35j)
w = np.array([0.5 + 4.6j, -0.8 + 7.9j, 1.5 - 5.0j, -1.0 - 8.4j])
d = np.max(np.abs(np.exp(lam(w, x)) / phi_prod(w, x) - 1))
report("lam(): shifted integral = product outside the strip", d < 1e-8, "%.1e" % d)

# (5.2) and (5.8)
u = np.array([-1.3 + 0.5j, 0.4 - 2.0j, 1.1 + 2.7j])
h = 0.01; s = np.arange(-120, 120, h); sig = s + 0.3j
for uu in u:
    v = h * np.sum(np.exp(-1j * uu * sig) / (2 * sig * np.sinh(PI * sig)))
    report("(5.2) Fourier integral at u=%s" % uu, abs(v + np.log(1 + np.exp(uu))) < 1e-9)
    v1 = h * np.sum(np.exp(-1j * uu * sig) / (4 * sig ** 2 * np.sinh(PI * sig)))
    v2 = h * np.sum(np.exp(-1j * uu * sig) / (4 * np.sinh(PI * sig)))
    li = complex(mp.polylog(2, -mp.exp(uu)))
    report("(5.8) both integrals at u=%s" % uu,
           abs(v1 + 0.5j * li) < 1e-9 and abs(v2 + 0.5j * np.exp(uu) / (1 + np.exp(uu))) < 1e-9)

def Li2(z):
    return np.array([complex(mp.polylog(2, complex(zz))) for zz in np.atleast_1d(z)])

# Lemma 5.2 (i), (ii) at real and complex x
for x in [0.5, 0.1, 0.03, 0.1 * np.exp(1j * PI / 3), 0.03 * np.exp(0.9j)]:
    t = -2j * PI * x
    rr = np.linspace(-14, 0, 15)
    ws = np.concatenate([rr + 1j * PI, rr - 1j * PI, rr + 0.5j])
    err = lam_strip(ws, x) + Li2(-np.exp(ws)) / t
    C1 = np.max(np.abs(err) / np.exp(ws.real / 2))
    ws2 = np.concatenate([np.linspace(-8, 8, 17) + 2.0j, np.linspace(-8, 8, 17) - 2.6j])
    e2 = lam_strip(ws2, x) + Li2(-np.exp(ws2)) / t
    rem = e2 + t / 24 * np.exp(ws2) / (1 + np.exp(ws2))
    report("Lemma 5.2 (i) and (ii) at x=%s" % np.round(x, 3),
           C1 < 1 and np.max(np.abs(e2)) < 0.2 * abs(t) + 1e-9 and np.max(np.abs(rem)) < abs(x) ** 3 * 50,
           "C1~%.3f  max|err|/|t|=%.3f  |O(x^3) rem|/|x|^3=%.2f" % (C1, np.max(np.abs(e2)) / abs(t), np.max(np.abs(rem)) / abs(x) ** 3))

# Lemma 5.3 (i)-(iii) at real x (bounds with 2^N against exp(Li/t))
for x in [0.4, 0.1]:
    t = -2j * PI * x
    ok = True; worst = 0
    for r in np.linspace(-6, 0, 7):
        for im in np.linspace(-PI, 9, 12):
            w = r + 1j * im
            N = max(0, int(np.ceil((im - PI) / (2 * PI))))
            val = abs(np.exp(-lam(np.array([w]), x)[0])) / (2 ** N * abs(np.exp(Li2(-np.exp(w))[0] / t)))
            worst = max(worst, val)
    report("Lemma 5.3 (i) at x=%g: 1/|Phi| <= C 2^N |exp(Li/t)|" % x, worst < 3, "max ratio %.3f" % worst)
    worst = 0
    for r in np.linspace(x * np.log(2), 6, 7):
        for im in np.linspace(-9, PI, 12):
            w = r + 1j * im
            M = max(0, int(np.ceil((-PI - im) / (2 * PI))))
            Lr = -PI ** 2 / 6 - w ** 2 / 2 - Li2(-np.exp(-w))[0]
            val = abs(np.exp(-lam(np.array([w]), x)[0])) / (2 ** M * abs(np.exp(Lr / t)))
            worst = max(worst, val)
    report("Lemma 5.3 (ii) at x=%g: 1/|Phi| <= C 2^M |exp(L/t)|" % x, worst < 3, "max ratio %.3f" % worst)

# ---------------------------------------------------------------- Section 6, 7
print("== Sections 6, 7, 8: critical points and heights")
def shape(a):
    z = np.exp(2j * PI * a)
    r = np.roots([1, 1, -1 / z])
    W = r[np.argmax(r.imag)]
    return W, -1 - W

def DBW(xi):
    return complex(mp.polylog(2, xi)).imag + np.angle(1 - xi) * np.log(abs(xi))

def V(k, a, w, branch="principal"):
    if branch == "principal":
        li = Li2(-np.exp(w))
    else:  # periodic power series (Re w <= 0)
        li = np.array([complex(mp.polylog(2, -mp.exp(ww.real) * mp.expj(ww.imag)).real
                               + 1j * mp.polylog(2, -mp.exp(ww.real) * mp.expj(ww.imag)).imag)
                       for ww in np.atleast_1d(w)])
        # mpmath polylog(2,z) for |z|<=1 is the power series value
    return -w ** 2 / 2 - 2j * PI * (a + k) * w + li

ok = True; info = []
Wabs = []
for a in np.linspace(0.02, 0.98, 49):
    W, W1 = shape(a)
    Wabs.append(abs(W))
    w0, w1 = np.log(W), np.log(W1)
    s0 = np.angle(W) + np.angle(1 + W); s1 = np.angle(W1) + np.angle(1 + W1)
    ok &= abs(s0 - 2 * PI * (1 - a)) < 1e-10 and abs(s1 + 2 * PI * a) < 1e-10
    d0 = -w0 - 2j * PI * (a - 1) - np.log(1 + W); d1 = -w1 - 2j * PI * a - np.log(1 + W1)
    ok &= abs(d0) < 1e-10 and abs(d1) < 1e-10
    vol = abs(DBW(-W))
    ok &= abs(V(-1, a, w0)[0].imag + vol) < 1e-10 and abs(V(0, a, w1)[0].imag - vol) < 1e-10
    ok &= abs(DBW(-W) + vol) < 1e-12 and abs(DBW(-W1) - vol) < 1e-10
    eta1 = w1.imag
    ok &= -2 * PI * a < eta1 < -PI * a
report("Lemma 6.1 (i),(ii) and Lemma 7.1 (iii) on 49 values of a", ok)
report("0.618 < |W| < 1.619 (Remark 10.7)", min(Wabs) > 0.618 and max(Wabs) < 1.619,
       "range [%.4f, %.4f]" % (min(Wabs), max(Wabs)))
W, _ = shape(0.5)
report("Vol(-1) = 1.0149416...", abs(abs(DBW(-W)) - 1.0149416064096536) < 1e-12)

# Lemma 7.1 (i), (ii): monotonicity along the line Im w = eta1
ok = True
for a in np.linspace(0.03, 0.97, 32):
    W, W1 = shape(a); w1 = np.log(W1)
    r = w1.real + np.concatenate([-np.logspace(-3, 1.3, 60)[::-1], np.logspace(-3, 1.3, 60)])
    vals = V(0, a, r + 1j * w1.imag); v1 = V(0, a, np.array([w1]))[0]
    ok &= np.all(vals.imag > v1.imag) and np.all(vals.real < v1.real)
    # g(lambda) = 1 exactly once
    g = lambda lam_: lam_ ** 4 + 2 * np.cos(w1.imag) * lam_ ** 3 + lam_ ** 2
    lamg = np.linspace(1e-4, 5, 200001)
    ok &= np.sum(np.diff(np.sign(g(lamg) - 1)) != 0) == 1
gm = np.linspace(-1, -2 * np.sqrt(2) / 3, 2001)[1:-1]
lm = (3 * np.abs(gm) - np.sqrt(9 * gm ** 2 - 8)) / 4
gl = lm ** 2 * (1 - 2 * np.abs(gm) * lm + lm ** 2)
report("Lemma 7.1 (i),(ii): Im V min, Re V max at w1; g=1 once; g(lambda_-)<0.16", ok and gl.max() < 0.16
       and lm.min() >= 0.5 - 1e-12 and lm.max() < 2 ** -0.5, "max g(lambda_-)=%.4f" % gl.max())

# Lemma 8.1: heights on C1..C5, real x
ok = True; minmargin = 1e9
for a in np.linspace(0.03, 0.97, 32):
    W, _ = shape(a); w0 = np.log(W); r0, e0 = w0.real, w0.imag
    vol = abs(DBW(-W)); es = 2 * PI * (1 - a)
    C1 = np.linspace(-15, 0, 40) + 2j * PI
    C2 = 1j * np.linspace(2 * PI, PI, 40)
    C3 = np.linspace(0, r0, 40) + 1j * (PI - 1e-12)
    C4 = r0 + 1j * np.linspace(PI - 1e-12, 0, 200)
    C5 = np.linspace(r0, r0 + 15, 40) + 0j
    v1 = V(-1, a, C1, "series"); v2 = V(-1, a, C2, "series")
    v3 = V(-1, a, C3); v4 = V(-1, a, C4); v5 = V(-1, a, C5)
    ok &= np.allclose(v1.imag, 2 * PI * a * np.abs(C1.real), atol=1e-9)
    cl = np.array([float(mp.clsin(2, e - PI)) for e in C2.imag])
    ok &= np.allclose(v2.imag, cl, atol=1e-9) and np.all(cl >= -1e-12)
    ref3 = (es - PI) * C3.real if r0 <= 0 else -2 * PI * a * C3.real
    ok &= np.allclose(v3.imag, ref3, atol=1e-8)
    ok &= np.allclose(v5.imag, es * C5.real, atol=1e-9)
    im4 = v4.imag; i0 = np.argmin(im4)
    ok &= abs(C4[i0].imag - e0) < 0.02 and abs(im4.min() + vol) < 1e-4
    allv = np.concatenate([v1.imag, v2.imag, v3.imag, v5.imag])
    minmargin = min(minmargin, allv.min() + vol)
report("Lemma 8.1 (i)-(v): heights on C1..C5, minimum -Vol at w0", ok and minmargin > 0, "min margin off C4 %.3e" % minmargin)
# sector bound on C2'
ok = True
for a in np.linspace(0.03, 0.97, 24):
    W, _ = shape(a); vol = abs(DBW(-W))
    for ph1 in [0.02, 0.05, 0.1]:
        rho = np.linspace(0, PI / np.cos(ph1), 60)
        w = 1j * PI - rho * np.exp(-1j * (PI / 2 - ph1))
        v = V(-1, a, w, "series")
        ok &= np.all(v.imag >= -1.5 * PI ** 2 * np.tan(ph1) - 1e-12)
        ok &= abs(w[-1] - (-PI * np.tan(ph1) + 2j * PI)) < 1e-12
report("Section 8 (sector): Im V >= -3/2 pi^2 tan(phi1) on C2', endpoint P", ok)

# Remark 8.2: horizontal line through w0 is a line of maximum of Im V
ok = True
for a in [0.2, 0.5, 0.8]:
    W, _ = shape(a); w0 = np.log(W)
    r = w0.real + np.linspace(-3, 3, 61)
    v = V(-1, a, r + 1j * w0.imag).imag
    ok &= np.argmax(v) == 30
report("Remark 8.2: Im V has a maximum at w0 on the horizontal line", ok)

# ---------------------------------------------------------------- integrals at real x
print("== Theorems 2.3, 2.4 from the integrals at real b")
def integrals(X, a, delta=1.2, n=40000):
    """I(a/b), I((a-1)/b), J(a/b) on L = e^{-i delta}R (in w as in y, b real).
    A steep line keeps the Gaussian peak low (cancellation ~ exp(pi a'^2 cot(delta) X/2))."""
    x = 1.0 / X; b = x ** 0.5; t = -2j * PI * x
    width = np.sqrt(2 * PI * x / np.sin(2 * delta))
    R = PI * 1.0 / np.sin(delta) + 9 * width + 2
    rho = np.linspace(-R, R, n); h = rho[1] - rho[0]
    w = rho * np.exp(-1j * delta); dw = h * np.exp(-1j * delta)
    il = np.exp(-lam(w, x))
    edges = []
    def I(ap):
        Q = -w ** 2 / 2 - 2j * PI * ap * w
        f = np.exp(Q / t) * il
        edges.append(max(abs(f[0]), abs(f[-1])) / max(1e-300, np.max(np.abs(f))))
        return np.sum(f) * dw / (2 * PI * b)
    Ia = I(a); Iam = I(a - 1)
    Q = -w ** 2 / 2 - 2j * PI * a * w
    Jv = np.sum(np.exp(Q / t) * il / (1 + np.exp(w / x))) * dw / (2 * PI * b)
    return Ia, Iam, Jv, max(edges)

def J_on_R(X, a, n=20001):
    b = X ** -0.5; x = 1 / X
    s = np.linspace(-40, 40, n)             # s = y/b
    w = 2 * PI * x * s                      # w = 2 pi b y
    y = b * s
    f = np.exp(-1j * PI * y ** 2 + 2 * PI * a * s - np.logaddexp(0, 2 * PI * s) - lam(w, x))
    return np.sum(f) * (s[1] - s[0]) * b

def finite_sum(X, a):
    z = np.exp(2j * PI * a); q0 = np.exp(2j * PI / X)
    s = 0; poch = 1
    for n in range(X // 2):
        s += z ** n * q0 ** (n * (n + 1) // 2 % X) * poch
        poch *= 1 + q0 ** (n + 1)
    return s

def Pfac(X):
    x = 1.0 / X; b = x ** 0.5; t = -2j * PI * x
    return np.exp(PI ** 2 / (12 * t) + t / 6) / (np.sqrt(2) * b)

for X in [2, 4, 6, 8, 10]:
    for a in [0.13, 0.5, 0.77]:
        Ia, Iam, Jv, edge = integrals(X, a)
        rhs = 1j * Pfac(X) * np.exp(-1j * PI * a) * (Jv - Iam + np.exp(2j * PI * a * X) * Ia)
        lhs = finite_sum(X, a)
        d = abs(rhs - lhs) / max(1, abs(lhs))
        report("Theorem 2.4 X=%d a=%.2f" % (X, a), d < 1e-8 and edge < 1e-13, "lhs=%s  |diff|=%.1e" % (np.round(lhs, 6), d))

# independence of delta (Lemma 5.4) and contour moves of Sections 7, 8
X, a = 10, 0.3
r1 = integrals(X, a, delta=1.2); r2 = integrals(X, a, delta=0.9)
report("Lemma 5.4: I, J independent of delta (X=10)", max(abs(r1[i] - r2[i]) / abs(r1[i]) for i in range(3)) < 1e-8)

def I_on_Gamma(X, a):
    x = 1 / X; b = x ** .5; t = -2j * PI * x
    W, W1 = shape(a); eta1 = np.log(W1).imag
    r = np.linspace(-40, 40, 40001); w = r + 1j * eta1
    f = np.exp((-w ** 2 / 2 - 2j * PI * a * w) / t - lam(w, x))
    return np.sum(f) * (r[1] - r[0]) / (2 * PI * b)

def I_on_C(X, a, n=6000):
    x = 1 / X; b = x ** .5; t = -2j * PI * x
    W, _ = shape(a); w0 = np.log(W); r0 = w0.real
    pieces = [(-40 + 2j * PI, 0 + 2j * PI), (2j * PI, 1j * PI), (1j * PI, r0 + 1j * PI),
              (r0 + 1j * PI, r0 + 0j), (r0 + 0j, r0 + 40 + 0j)]
    tot = 0
    for A, B in pieces:
        if abs(B - A) < 1e-14:
            continue
        m = n if abs(B - A) > 5 else 1500
        u, wg = np.polynomial.legendre.leggauss(60)
        # composite Gauss-Legendre
        k = max(1, int(abs(B - A) / 0.25))
        nodes = []; wts = []
        for j in range(k):
            a0 = A + (B - A) * j / k; b0 = A + (B - A) * (j + 1) / k
            nodes.append((a0 + b0) / 2 + (b0 - a0) / 2 * u); wts.append((b0 - a0) / 2 * wg)
        w = np.concatenate(nodes); ww = np.concatenate(wts)
        f = np.exp((-w ** 2 / 2 - 2j * PI * (a - 1) * w) / t - lam(w, x))
        tot += np.sum(f * ww)
    return tot / (2 * PI * b)

for X, a in [(6, 0.3), (8, 0.5), (8, 0.8)]:
    Ia, Iam, Jv, _ = integrals(X, a)
    g = I_on_Gamma(X, a); c = I_on_C(X, a)
    report("Sections 7, 8: I(a/b) on Gamma and I((a-1)/b) on C equal the integrals on L (X=%d,a=%.1f)" % (X, a),
           abs(g / Ia - 1) < 1e-7 and abs(c / Iam - 1) < 1e-7, "%.1e %.1e" % (abs(g / Ia - 1), abs(c / Iam - 1)))

# Proposition 9.1
ok = True; info = []
for X in [2, 6, 10]:
    for a in [0.1, 0.5, 0.9]:
        b = X ** -0.5
        JR = J_on_R(X, a)
        if X <= 6:
            Jv = integrals(X, a)[2]
            ok &= abs(JR - Jv) < 1e-8 * abs(Jv)
        ok &= abs(JR) <= b / (2 * np.sin(PI * a)) * (1 + 1e-12)
        ok &= abs(Pfac(X) * JR) <= 1 / (2 * np.sqrt(2) * np.sin(PI * a)) * (1 + 1e-12)
        info.append(abs(JR) / (b / (2 * np.sin(PI * a))))
report("Proposition 9.1: J on R = J on L; |J| <= b/(2 sin pi a); |PJ| <= 1/(2 sqrt2 sin pi a)", ok,
       "|J|/bound in [%.3f, %.3f]" % (min(info), max(info)))

# Theorem 2.3 asymptotics and Lemma 10.4
print("== Theorem 2.3, Lemma 10.4, Theorem 2.5, Corollary 10.5")
rows = []
for a in [0.5, 0.3, 0.75]:
    W, W1 = shape(a); w0, w1 = np.log(W), np.log(W1)
    vol = abs(DBW(-W))
    errs_dec = []; errs_gro = []
    for X in [10, 20, 40]:
        x = 1 / X; b = x ** .5; t = -2j * PI * x
        Ia = I_on_Gamma(X, a); Iam = I_on_C(X, a); Jv = J_on_R(X, a)
        A1 = np.sqrt(2 * PI * t * (1 + W1) / (1 + 2 * W1))
        pred_dec = A1 * np.exp(V(0, a, np.array([w1]))[0] / t) / (2 * PI * b)
        A0 = np.sqrt(2 * PI * t * (1 + W) / (1 + 2 * W))
        if (1j * A0).real < 0:
            A0 = -A0
        pred_gro = A0 * np.exp(V(-1, a, np.array([w0]))[0] / t) / (2 * PI * b)
        e1 = abs(Ia / pred_dec - 1); e0 = abs(Iam / pred_gro - 1); e1m = abs(abs(Ia / pred_dec) - 1)
        errs_dec.append(e1 * X); errs_gro.append(e0 * X)
        # Lemma 10.4
        Pi = (1 + W) * np.exp(w0 / 2) * np.sqrt(PI / (t * (1 + 2 * W))) * np.exp((V(-1, a, np.array([w0]))[0] + PI ** 2 / 12) / t)
        A = np.sqrt(2 * PI * t * (1 + W) / (1 + 2 * W))
        lem = -1j * Pfac(X) * np.exp(-1j * PI * a) * A * np.exp(V(-1, a, np.array([w0]))[0] / t) / (2 * PI * b)
        ok104 = (1j * A).real > 0 and abs(lem / (Pi * np.exp(t / 6)) - 1) < 1e-12 and \
            abs(abs(Pi) / ((X / 2) ** .5 * abs((1 + W) / (1 + 2 * W)) ** .5 * np.exp(X * vol / (2 * PI))) - 1) < 1e-12
        report("Lemma 10.4 and |Pi| at X=%d a=%.2f" % (X, a), ok104)
        rho1 = -1j * Pfac(X) * np.exp(-1j * PI * a) * Iam / Pi - 1
        F = finite_sum(X, a)
        kappa = X * vol / (2 * PI)
        TJ = np.exp(-kappa) / (2 * X ** .5 * np.sin(PI * a)) * abs((1 + 2 * W) / (1 + W)) ** .5
        Td = abs(W) * np.exp(-2 * kappa)
        EJ = 1j * Pfac(X) * np.exp(-1j * PI * a) * Jv
        Ed = 1j * Pfac(X) * np.exp(-1j * PI * a) * np.exp(2j * PI * a * X) * Ia
        ok105 = abs(EJ) / abs(Pi) <= TJ * (1 + 1e-12) and \
            abs(abs(Ed) / abs(Pi) / Td - 1) < 2 * e1 + 1e-9 and \
            abs(F / Pi - 1) <= abs(rho1) + TJ + Td * (1 + 2 * e1) + 1e-12
        rows.append((a, X, X * abs(rho1), X * e1))
        report("Corollary 10.5 terms at X=%d a=%.2f" % (X, a), ok105,
               "X|rho1|=%.3f X|rho2|=%.3f (X|I/pred-1|=%.3f) |F/Pi-1|=%.2e" % (X * abs(rho1), X * e1m, X * e1, abs(F / Pi - 1)))
    report("Theorem 2.3 (i),(ii): X*relative error stays bounded, a=%.2f" % a,
           max(errs_dec) < 5 and max(errs_gro) < 5,
           "X*err dec %s, grow %s" % (np.round(errs_dec, 3), np.round(errs_gro, 3)))

# complex x: Theorem 2.3 (i) with the product formula on L
def I_complex(x, ap, R=4.0, n=6000, delta=PI / 6):
    b = np.sqrt(x); t = -2j * PI * x
    y = np.linspace(-R, R, n) * np.exp(-1j * delta)
    w = 2 * PI * b * y
    f = np.exp(-1j * PI * y ** 2 + 2 * PI * (ap / b) * y) / phi_prod(w, x, K=2000)
    return np.sum(f) * (y[1] - y[0])
a = 0.4; W, W1 = shape(a); w1 = np.log(W1)
errs = []
for r in [0.1, 0.05, 0.025]:
    x = r * np.exp(0.6j); b = np.sqrt(x); t = -2j * PI * x
    Iv = I_complex(x, a, R=3 + 3 * np.sqrt(r), n=12000)
    pred = np.sqrt(2 * PI * t * (1 + W1) / (1 + 2 * W1)) * np.exp(V(0, a, np.array([w1]))[0] / t) / (2 * PI * b)
    errs.append(abs(Iv / pred - 1) / abs(t))
report("Theorem 2.3 (i) at arg x = 0.6 (product formula): err/|t| bounded", max(errs) < 3, "%s" % np.round(errs, 3))

# Remark 10.6 (figure-eight)
def kashaev41(N):
    zeta = np.exp(2j * PI / N); s = 0.0; pr = 1.0
    for m in range(N):
        s += pr
        pr *= abs(1 - zeta ** (m + 1)) ** 2
    return s
vals = []
for X in [100, 400, 1600, 3200]:
    F = abs(finite_sum(X, 0.5))
    vals.append(F / (2 / X * kashaev41(X // 2)))
v41 = 2 * 1.0149416064096536
ah = [kashaev41(N) / (3 ** -.25 * N ** 1.5 * np.exp(N * v41 / (2 * PI))) for N in [200, 800, 1600]]
report("Remark 10.6: |F(-1;e^{2 pi i/X})| / ((2/X)<4_1>_{X/2}) -> 1", abs(vals[-1] - 1) < 2e-3 and abs(ah[-1] - 1) < 5e-3,
       "ratios %s; AH ratios %s" % (np.round(vals, 5), np.round(ah, 5)))

# Lemma 10.1 numerically (radial limit, X=4)
X = 4; q0 = 1j
ok = True; dif = []
for a in [0.2, 0.7]:
    z = np.exp(2j * PI * a)
    for rho in [0.99, 0.999, 0.9999]:
        q = rho * q0; s = 0; poch = 1; n = 0
        while True:
            term = z ** n * q ** (n * (n + 1) / 2) * poch
            s += term
            if n > 50 and abs(term) < 1e-17:
                break
            n += 1; poch *= 1 + q ** n
        dif.append(abs(s - finite_sum(X, a)))
report("Lemma 10.1: F(z; rho q0) -> finite sum (X=4)", dif[2] < 1e-2 and dif[5] < 1e-2 and dif[2] < dif[0], "%s" % np.round(dif, 5))

# Lemma 10.2 numerically
ok = True
for X in [2, 4]:
    for eps in [1e-2, 1e-3]:
        x = 1 / X + 1j * eps; p = np.exp(-1j * PI / x)
        st = abs(1 - p) <= 1.5 * (1 - abs(p))
        worst = 0
        for th in np.linspace(0, 2 * PI, 9):
            T = np.exp(1j * th) / abs(p)
            s = 0; term = 1 + 0j
            for k in range(6000):
                s += term
                term *= -T * p ** (2 * k + 2) * (1 - p ** (2 * k + 1))
            worst = max(worst, abs(s - 1))
        dif.append(worst)
        ok &= st
report("(10.1) Stolz condition and Lemma 10.2 (sup |W-1| small)", ok and dif[-1] < dif[-2], "%s" % np.round(dif[-4:], 4))

print("ALL PASS" if ok_all else "SOME FAILED")
