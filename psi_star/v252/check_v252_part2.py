"""Independent check of addendum v252, second part (Claude Opus, 20 Dec 2026): the parts that need the state integrals.
Own Faddeev function: Lambda(w) = log Phi_b(w/(2 pi b)) at x = 1/X (X even) from
  - the integral of v16 §1 along Im sigma = 1/2 for |Re w| < thr (after reducing Im w to [-pi, pi]),
  - the residue sum of Lemma P343 (n <= X/2) for Re w <= -thr, with remainder <= 3X e^{-thr X/2},
  - the inversion relation Lambda(w) + Lambda(-w) = -t/24 + pi^2/(6t) + w^2/(2t) for Re w >= thr,
  - the functional equation Lambda(w + 2 pi i) = Lambda(w) - log(1 + e^{wX}) (X even) to reduce Im w.
The three agree where they overlap (tested). Then, with I(alpha/b) = (1/(2 pi b)) int_L e^{Q_alpha(w)/t - Lambda(w)} dw,
L = e^{-10 deg i} R, J(a/b) = the same with the kernel 1/(1 + e^{wX}) over the real line, P = 2^{-1/2} e^{pi^2/(12t) + t/6}/b:

F1. v22 Theorem 14 against the exact finite sum (a check of the machinery) and Lemma P342 (2),
    I((a-1)/b) - z^X I(a/b) = z^X I((a+1)/b), by quadrature, X = 8 ... 64.
F2. Theorem 279 (2): rho_2 (from E_dec = i P e^{-pi i a} z^X I(a/b) against its leading modulus), rho_+ (from
    F - E_J = Pi (1 + rho_+), the exact sum F and the integral J) and rho_1 = rho_+ - E_dec/Pi, for X = 16 ... 256 and
    a from 0.005 to 0.99; X|rho_2| and X|rho_+| bounded, X|rho_1| bounded on [0.15, 1), and X(a)|rho_1(a, X(a))| >=
    1.3/Vol(a) at X(a) = 2 floor(pi ln2/Vol(a)) for a = 0.02, 0.01, 0.005.
F3. Theorem 279 Step 2, numerically: on the -45 degree lines of the four cases, |e^{Q/t}/Phi_b| / |e^{V_eff/t}|
    against C_1 e^{0.08|s|} (left) and a constant (right); near the saddle (|s| <= 0.2) |beta| <= C_2 |t|.
"""
import math, cmath, time
import numpy as np
from scipy.special import spence

T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2
def Li2(x): return spence(1 - np.asarray(x, dtype=complex))
def Wof(a):
    s = np.sqrt(1 + 4*np.exp(-2j*PI*np.asarray(a, dtype=float))); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return np.where(W1.imag > 0, W1, W2)
def Vpot(w, alpha): return -w*w/2 - 2j*PI*alpha*w + Li2(-np.exp(w))
def Vol(a): return float(-Vpot(np.log(Wof(a)), a - 1).imag)

# ---------------------------------------------------------------- the Faddeev function
def _lam_quad(w, X, chunk=64):
    x = 1.0/X
    out = np.empty(len(w), dtype=complex)
    for i in range(0, len(w), chunk):
        ww = w[i:i + chunk]
        rate = PI*(1 + x) - np.max(np.abs(ww.imag))
        T = min(40.0/rate, 40.0/(PI*x)) + 5
        h = min(0.05, 0.4/max(1.0, np.max(np.abs(ww.real))))
        tau = np.arange(-T, T + h/2, h); s = tau + 0.5j
        def lsinh(z):                    # log sinh z, stable for large |Re z|
            sg = np.where(z.real >= 0, 1.0, -1.0); zz = z*sg
            return zz - math.log(2) + np.log1p(-np.exp(-2*zz)) + np.where(sg < 0, 1j*PI, 0)
        lg = -(np.log(4*s) + lsinh(PI*s) + lsinh(PI*x*s))
        out[i:i + chunk] = np.sum(np.exp(-1j*np.outer(ww, s) + lg[None, :]), axis=1)*h
    return out
def _lam_res(u, X):                      # Re u <= -thr
    x = 1.0/X; t = -2j*PI*x; M = X//2
    n = np.arange(1, M + 1); th = PI*n*x
    c = (th/np.sin(th))/(n**2*t)
    # sum_n (-e^u)^n c_n ; Lambda = - that
    E = -np.exp(u)
    if not len(u): return u
    out = np.empty(len(u), dtype=complex)
    for i in range(0, len(u), 4096): out[i:i + 4096] = -(np.power.outer(E[i:i + 4096], n) @ c)
    return out
def lam_strip(w, X, thr):
    x = 1.0/X; t = -2j*PI*x
    w = np.asarray(w, dtype=complex); out = np.empty(len(w), dtype=complex)
    L = w.real <= -thr; R = w.real >= thr; Mid = ~(L | R)
    if L.any(): out[L] = _lam_res(w[L], X)
    if R.any(): out[R] = -_lam_res(-w[R], X) - t/24 + PI**2/(6*t) + w[R]**2/(2*t)
    if Mid.any(): out[Mid] = _lam_quad(w[Mid], X)
    return out
def Lam(w, X, thr=None):
    if thr is None: thr = max(70.0/X, 0.6)
    w = np.atleast_1d(np.asarray(w, dtype=complex))
    N = np.round(w.imag/(2*PI)); wr = w - 2j*PI*N
    base = lam_strip(wr, X, thr)
    e = wr*X
    l1p = np.where(e.real > 0, e + np.log1p(np.exp(-e)), np.log1p(np.exp(np.minimum(e.real, 0) + 1j*e.imag)))
    return base - N*l1p

print("0. the Faddeev function", flush=True)
worst = 0
for X in (8, 16, 64, 256):
    t = -2j*PI/X; thr = max(70.0/X, 0.6)
    for re in (-1.3*thr, -thr - 0.3, thr + 0.3, 1.3*thr):
        for im in (0.0, 1.5, -2.9):
            w = np.array([complex(re, im)])
            a1 = _lam_quad(w, X)[0]
            a2 = lam_strip(w, X, thr)[0]
            worst = max(worst, abs(a1 - a2))
    # functional equation inside the strip of the integral
    w = np.array([complex(-0.3, -PI*(1 - 0.5/X)), complex(0.4, -PI*(1 - 0.5/X))])
    lhs = _lam_quad(w + 2j*PI, X); rhs = _lam_quad(w, X) - np.log(1 + np.exp(w*X))
    worst = max(worst, np.max(np.abs(np.exp(-lhs) - np.exp(-rhs))/np.abs(np.exp(-rhs))))
ok(worst < 1e-8, "Lambda: quadrature = residue sum / inversion beyond the threshold max(70/X, 0.6) (X = 8 ... 256), and the functional equation by quadrature (max err %.1e)" % worst)

def P_of(X):
    t = -2j*PI/X; b = X**-0.5
    return 2**-0.5*cmath.exp(PI**2/(12*t) + t/6)/b
def logint_I(w, alpha, X):
    t = -2j*PI/X
    return (-w*w/2 - 2j*PI*alpha*w)/t - Lam(w, X)
def _logsum(lf, factor):
    m = lf.real.max()
    return m + cmath.log(np.sum(np.exp(lf - m))*factor)
def logI(alpha, X, wstar=None, delta=math.radians(10)):
    """log of I(alpha/b); along the -45 degree line through wstar if given (no pole crossed: the caller checks
    eta_c > -pi), else along L = e^{-i delta} R through 0"""
    b = X**-0.5
    if wstar is None: c, d = 0j, cmath.exp(-1j*delta)
    else: c, d = wstar, (1 - 1j)/2**0.5
    lc = logint_I(np.array([c]), alpha, X)[0].real
    R = 2.0
    while True:
        e = logint_I(np.array([c - R*d, c + R*d]), alpha, X).real
        if np.max(e) < lc - 45 or R > 4 + (2000.0/X)**0.5: break
        R *= 1.4
    h = min(0.01, 0.12/(R*X/(2*PI) + abs(alpha)*X + 1))
    r = np.arange(-R, R + h/2, h)
    return _logsum(logint_I(c + r*d, alpha, X), h*d/(2*PI*b))
def logJ(av, X):
    b = X**-0.5; t = -2j*PI/X
    lo = -45.0/(av*X); hi = 45.0/((1 - av)*X)
    h = min(0.01, 0.12/(max(-lo, hi)*X/(2*PI) + 1))
    w = np.arange(lo, hi + h/2, h).astype(complex)
    e = (w*X).real
    lker = -np.where(e > 0, e + np.log1p(np.exp(-np.abs(e))), np.log1p(np.exp(-np.abs(e))))
    lf = (-w*w/2 - 2j*PI*av*w)/t - Lam(w, X) + lker
    return _logsum(lf, h/(2*PI*b))
def saddles(av):
    w0 = complex(np.log(Wof(av))); w1 = complex(np.conj(np.log(Wof(1 - av))))
    wp = w0 - 2j*PI
    return w0, w1, (wp if wp.real + wp.imag > -PI + 0.05 else None)
def F_exact(av, X):
    from flint import acb, arb, ctx
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(av)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(X//2):
        s += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return complex(s)
def logPi_of(av, X):
    W = complex(Wof(av)); w0 = cmath.log(W); t = -2j*PI/X
    Vw = complex(Vpot(np.array([w0]), av - 1)[0])
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (Vw + PI**2/12)/t

# ---------------------------------------------------------------- F1
print("F1. Theorem 14 of v22 and Lemma P342 (2) by quadrature", flush=True)
w14 = 0; wsh = 0; nsh = 0
for X in (8, 16, 32, 64):
    lP = cmath.log(P_of(X))
    for av in (0.02, 0.07, 0.12, 0.3, 0.5, 0.75, 0.93):
        w0, w1, wp = saddles(av); zX = cmath.exp(2j*PI*av*X)
        lIm1 = logI(av - 1, X, w0); lI0 = logI(av, X, w1); lIp1 = logI(av + 1, X, wp); lJ = logJ(av, X)
        F = F_exact(av, X)
        pre = lP + 1j*PI/2 - 1j*PI*av
        rhs = cmath.exp(pre + lJ) - cmath.exp(pre + lIm1) + zX*cmath.exp(pre + lI0)
        w14 = max(w14, abs(rhs - F)/abs(F))
        if wp is not None:                     # I((a+1)/b) only where its -45 degree line crosses no pole (small a);
            d = cmath.exp(lIm1 - lIp1)/zX - cmath.exp(lI0 - lIp1) - 1      # on L it is lost to cancellation
            wsh = max(wsh, abs(d)); nsh += 1
ok(w14 < 1e-6, "v22 Theorem 14 reproduced: F = i P e^{-pi i a}[J - I((a-1)/b) + z^X I(a/b)], X = 8 ... 64, seven a (max rel err %.1e)" % w14)
ok(wsh < 1e-8 and nsh >= 12, "Lemma P342 (2): I((a-1)/b) - z^X I(a/b) = z^X I((a+1)/b) by quadrature, each integral on the -45 degree line through its saddle, %d cases (X = 8 ... 64, a = 0.02, 0.07, 0.12; for larger a that line for I((a+1)/b) crosses poles; max rel err %.1e)" % (nsh, wsh))

# ---------------------------------------------------------------- F2
print("F2. Theorem 279 (2)", flush=True)
rows = []
for X in (16, 32, 64, 128, 256):
    lP = cmath.log(P_of(X))
    for av in (0.005, 0.01, 0.02, 0.05, 0.1, 0.15, 0.3, 0.5, 0.7, 0.85, 0.9, 0.95, 0.99):
        W = complex(Wof(av)); vol = Vol(av); kap = X*vol/(2*PI)
        w0, w1, wp = saddles(av)
        lPi = logPi_of(av, X); F = F_exact(av, X)
        pre = lP + 1j*PI/2 - 1j*PI*av
        EJ_Pi = cmath.exp(pre + logJ(av, X) - lPi)
        Ed_Pi = cmath.exp(pre + 2j*PI*av*X + logI(av, X, w1) - lPi)
        lead2 = (X/2)**0.5*(abs(W)/abs(1 + 2*W))**0.5*math.exp(-kap)
        rho2 = abs(cmath.exp(pre + logI(av, X, w1)))/lead2 - 1        # modulus form, as in v27 (iv)
        rhop = F*cmath.exp(-lPi) - EJ_Pi - 1
        rho1 = rhop - Ed_Pi
        # Pi (1 + rho_1) = -i P e^{-pi i a} I((a-1)/b) directly, on the -45 degree line through w_0: only for a >= 0.3;
        # for small a that line passes the second saddle w_1 + 2 pi i (Theorem 279 (2)) badly and the sum cancels
        rho1_direct = (-cmath.exp(pre + logI(av - 1, X, w0) - lPi) - 1) if av >= 0.3 else rho1
        Td = abs(W)*math.exp(-2*kap)
        rows.append((X, av, kap, X*abs(rho2), X*abs(rhop), X*abs(rho1), X*abs(rho1_direct - rho1), abs(rho1)/Td))
for r in rows:
    print("   X=%3d a=%.3f kappa=%7.2f: X|rho_2| = %.3f, X|rho_+| = %.3f, X|rho_1| = %.3f (direct - via F: %.1e), |rho_1|/T_dec = %.3g" % r)
r2 = max(r[3] for r in rows); rp = max(r[4] for r in rows if r[1] <= 0.15); r1 = max(r[5] for r in rows if r[1] >= 0.15)
dd = max(r[6] for r in rows)
ok(r2 < 4 and rp < 4 and r1 < 4 and dd < 1e-4, "Theorem 279 (2): max X|rho_2| = %.3f (all a), max X|rho_+| = %.3f (a <= 0.15, where rho_+ is the theorem's quantity), max X|rho_1| = %.3f (a >= 0.15), X <= 256; rho_1 from I((a-1)/b) directly (a >= 0.3) agrees with F - E_J - E_dec (X x diff <= %.1e)" % (r2, rp, r1, dd))
div = []
for av in (0.02, 0.01, 0.005):
    vol = Vol(av); X = 2*int(PI*math.log(2)/vol); lP = cmath.log(P_of(X))
    w0, w1, wp = saddles(av); lPi = logPi_of(av, X); F = F_exact(av, X)
    pre = lP + 1j*PI/2 - 1j*PI*av
    rho1 = F*cmath.exp(-lPi) - cmath.exp(pre + logJ(av, X) - lPi) - cmath.exp(pre + 2j*PI*av*X + logI(av, X, w1) - lPi) - 1
    div.append((av, X, X*abs(rho1), 1.3/vol))
    print("   a = %.3f, X(a) = %d: X|rho_1| = %.2f, 1.3/Vol = %.2f, |rho_1| = %.3f" % (av, X, X*abs(rho1), 1.3/vol, abs(rho1)))
ok(all(d[2] >= d[3] for d in div) and div[2][2] > div[0][2], "Theorem 279 (2): X(a)|rho_1(a, X(a))| >= 1.3/Vol(a), growing as a -> 0")

# ---------------------------------------------------------------- F3
print("F3. Theorem 279 Step 2: the bounds (L2) and the local expansion on the -45 degree lines", flush=True)
def Veff(w, alpha):
    w = np.asarray(w, dtype=complex)
    L = -w*w/2 - 2j*PI*alpha*w + Li2(-np.exp(np.minimum(w.real, 0) + 1j*w.imag))
    R = -w*w - 2j*PI*alpha*w - Li2(-np.exp(-np.maximum(w.real, 0) - 1j*w.imag)) - PI**2/6
    return np.where(w.real <= 0, L, R)
d45 = (1 - 1j)/2**0.5
cases = {'A': (np.array([1e-3, 0.05, 0.15]), lambda av: (complex(np.log(Wof(av))) - 2j*PI, av + 1)),
         'B': (np.array([0.85, 0.95, 0.999]), lambda av: (complex(np.conj(np.log(Wof(1 - av)))), av)),
         'C': (np.array([0.85, 0.95, 0.999]), lambda av: (complex(np.log(Wof(av))), av - 1)),
         'D': (np.array([1e-3, 0.05, 0.15]), lambda av: (complex(np.conj(np.log(Wof(1 - av)))), av))}
s = np.linspace(-12, 12, 4801)
Lmax = 0; Rmax = 0; beta_ratio = 0
for X in (64, 256, 1024):
    t = -2j*PI/X
    for name, (agr, ws) in cases.items():
        for av in agr:
            wst, al = ws(av); w = wst + s*d45
            logexact = (-w*w/2 - 2j*PI*al*w)/t - Lam(w, X)
            lr = (logexact - Veff(w, al)/t).real          # log of |e^{Q/t}/Phi_b| / |e^{V_eff/t}|
            left = w.real <= 0
            if left.any(): Lmax = max(Lmax, np.max(lr[left] - 0.08*np.abs(s[left])))
            if (~left).any(): Rmax = max(Rmax, np.max(lr[~left]))
            loc = np.abs(s) <= 0.2
            beta = np.exp(logexact[loc] - Veff(w[loc], al)/t) - 1
            beta_ratio = max(beta_ratio, np.max(np.abs(beta))/abs(t))
print("   max over the lines of log(|e^{Q/t}/Phi_b|/|e^{V_eff/t}|) - 0.08|s| (left half): %.3f; on the right half: %.3f; max |beta|/|t| for |s| <= 0.2: %.3f"
      % (Lmax, Rmax, beta_ratio))
ok(Lmax < 3 and Rmax < 3 and beta_ratio < 2, "Theorem 279 Step 2: (L2) with bounded constants on both halves, and |beta| <= C_2 |t| near the saddle (X = 64, 256, 1024)")

print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
