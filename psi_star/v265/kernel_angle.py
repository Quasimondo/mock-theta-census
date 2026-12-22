"""Checks for docs/addendum-v265.md (Claude Fable 5.2, 22 Dec 2026): the kernel term at an angle,
x = |x| e^{i eps}, 0 < eps <= 60 degrees. The proofs do not use this script.

For Im x > 0 Faddeev's function is a quotient of two convergent products (v12, v16 Lemma Phi):
    Phi_b(y) = (-q^{1/2} e^w; q)_inf / (-p e^{w/x}; p^2)_inf,   w = 2 pi b y, q = e^{2 pi i x}, p = e^{-pi i/x},
so f(w) = (2 pi b)^{-1} e^{-w^2/(2t) + a w/x} / Phi_b, J - I = -int f(w) sigma(w/x) dw and J = int f(w)/(1 + e^{w/x}) dw
are computed directly on lines l_theta = e^{-i theta} R (trapezoid rule in s = w/x, double precision, logarithms).

  1. Lemma P360: the rates on l_theta at complex x (grid in theta, eps, a, |w| <= 30).
  2. The same integral on two admissible lines agrees (J - I, and J).
  3. Theorem 298 (a): D = i P e^{-pi i a}(J - I) - 1/(1 - 2z) at |x| = 1/40, 1/80: |D|/|x| against 2 pi |c_1|, and
     D against c_1 t as complex numbers, c_1 = -3z/(1 - 2z)^3 (v33): the relative distance must shrink with |x|.
  4. Theorem 298 (b): the same for J where a > gamma tan(eps).
  5. Corollary 133: r_k(a, eps) <= 0 whenever tan(eps) < a/gamma, eps <= 60 degrees; and K = i P e^{-pi i a} I(a/b),
     computed as (J on one line) - (J - I on another line), is small there and equals the saddle value of v26.
  6. Corollary 132 against the series of F: F - 1/(1 - 2z) - K - (-i P e^{-pi i a} I((a-1)/b)) with all three integrals
     computed numerically (the growing integral on the -45 degree line through its saddle).
Run: python3 kernel_angle.py   (about 1.5 minutes)
"""
import math, cmath, time, warnings
import numpy as np, mpmath as mp
from scipy.special import spence
warnings.filterwarnings("ignore")
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; GAMMA = math.log(2)/(2*PI)
def Li2(u): return spence(1 - np.asarray(u, dtype=complex))
def l1p(L):                                   # log(1 + e^L), elementwise, safe for large Re L
    L = np.asarray(L, dtype=complex); big = L.real > 30
    return np.where(big, L + np.log1p(np.exp(-np.where(big, L, 0))), np.log1p(np.exp(np.where(big, 0, L))))
def logf(w, a, x):                            # log of (2 pi b) f(w) e^{pi^2/(12 t)}  (the factor of P is included)
    t = -2j*PI*x; lq = 2j*PI*x; lp = -1j*PI/x
    w = np.asarray(w, dtype=complex); out = -w*w/(2*t) + a*w/x + PI**2/(12*t)
    nq = int((40 + max(0.0, w.real.max()))/(-lq.real)) + 2
    for i in range(0, len(w), 1000):
        ww = w[i:i + 1000]
        j = np.arange(nq)[:, None]
        num = l1p(lq*(j + 0.5) + ww[None, :]).sum(axis=0)
        m = (ww/x).real.max(); npf = int((40 + max(0.0, m))/(-2*lp.real)) + 2
        jp = np.arange(npf)[:, None]
        den = l1p(lp*(2*jp + 1) + (ww/x)[None, :]).sum(axis=0)
        out[i:i + 1000] += den - num
    return out
def line_integral(a, x, th_s, kind, U=None, du=0.02):
    """kind 'JmI': i P e^{-pi i a} (J - I);  kind 'J': i P e^{-pi i a} J;  on the line s in e^{-i th_s} R, w = x s."""
    eta_r = (GAMMA*math.sin(th_s) - a*math.cos(th_s)) if kind == 'JmI' else ((1 - a)*math.cos(th_s) + GAMMA*math.sin(th_s))
    eta_l = ((1 + a)*math.cos(th_s) - GAMMA*math.sin(th_s)) if kind == 'JmI' else (a*math.cos(th_s) - GAMMA*math.sin(th_s))
    assert eta_r > 0 and eta_l > 0, "line not admissible"
    Ur = min(45.0/eta_r, 4.0/abs(x)); Ul = min(45.0/eta_l, 4.0/abs(x))      # |w| <= 4: beyond, the quadratic term has killed the integrand
    u = np.arange(-Ul, Ur + du/2, du); d = cmath.exp(-1j*th_s); s = u*d; w = x*s
    lker = np.where(s.real > 0, -np.log1p(np.exp(-np.abs(s.real) - 1j*s.imag*np.sign(s.real))), s - np.log1p(np.exp(np.minimum(s.real, 0) + 1j*s.imag)))
    if kind == 'J': lker = lker - s            # 1/(1 + e^s) = sigma(s) e^{-s}
    lf = logf(w, a, x) + lker
    t = -2j*PI*x; pref = 1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI)     # i e^{-pi i a} P (2 pi b)^{-1} x e^{-pi^2/(12t)} = this
    val = np.sum(np.exp(lf))*du*d*pref
    return -val if kind == 'JmI' else val
def c0(a): return 1/(1 - 2*cmath.exp(2j*PI*a))
def c1abs(a): return 3/abs(1 - 2*cmath.exp(2j*PI*a))**3
def c1(a):
    z = cmath.exp(2j*PI*a); return -3*z/(1 - 2*z)**3

# ---------------------------------------------------------------- 1. rates
def G0(w):
    w = np.asarray(w, dtype=complex)
    return np.where(w.real <= 0, -w*w/2 + Li2(-np.exp(np.where(w.real <= 0, w, 0))), -w*w - PI**2/6 - Li2(-np.exp(-np.where(w.real > 0, w, 0))))
worst = -9.0; cnt = 0
r = np.linspace(1e-4, 30, 4000)
for epsd in (0, 15, 30, 45, 60):
    eps = math.radians(epsd)
    for thd in (5, 15, 25, 35, 45):
        th = math.radians(thd); ths = th + eps
        if ths > math.radians(85) + 1e-9: continue
        d = cmath.exp(-1j*th); e = cmath.exp(-1j*eps)
        gR = (1j*e*(G0(r*d) + PI**2/12)).real; gL = (1j*e*(G0(-r*d) + PI**2/12)).real
        for a in (0.05, 0.2, 0.5, 0.8, 1.0):
            A = 2*PI*a*math.cos(ths); B = math.log(2)*math.sin(ths); AL = 2*PI*(1 + a)*math.cos(ths)
            if B - A > 1e-3 and AL - B > 1e-3:                                    # case (a): J - I
                worst = max(worst, np.max((A*r + gR)/((B - A)*r/4)), np.max((-AL*r + gL)/(min(AL - B, 1.0)*r))); cnt += 1
            if A - B > 1e-3:                                                      # case (b): J
                AR = 2*PI*(a - 1)*math.cos(ths)
                worst = max(worst, np.max((AR*r + gR)/(B*r/4)), np.max((-A*r + gL)/(min(A - B, 1.0)*r))); cnt += 1
ok(worst <= -1 + 1e-6, "1. Lemma P360: the rate over its bound is <= %.4f on both halves, %d admissible (theta, eps, a)" % (worst, cnt))

# ---------------------------------------------------------------- 2, 3, 4
def deg(v): return math.radians(v)
e2 = 0
for a, epsd, k, th1, th2 in ((0.1, 30, 'JmI', 60, 72), (0.5, 45, 'JmI', 80, 84), (0.6, 30, 'J', 40, 60), (0.9, 60, 'J', 62, 75)):
    x = cmath.exp(1j*deg(epsd))/40
    v1 = line_integral(a, x, deg(th1), k); v2 = line_integral(a, x, deg(th2), k); e2 = max(e2, abs(v1 - v2)/abs(v1))
ok(e2 < 1e-6, "2. the same integral on two admissible lines: max relative difference %.1e" % e2)
print("   case (a), D = i P e^{-pi i a}(J - I) - 1/(1 - 2z):  a | eps | theta_s | |D|/|x| at |x| = 1/40, 1/80 | 2 pi |c_1| | |D - c_1 t|/|c_1 t| at 1/40, 1/80")
dev3 = 0; bnd3 = 0; rows = 0
for a, epsd, thsd in ((0.05, 15, 40), (0.05, 45, 60), (0.1, 30, 60), (0.2, 30, 70), (0.3, 45, 78), (0.5, 45, 81), (0.5, 60, 81), (0.8, 60, 84), (0.95, 60, 84.5)):
    row = []; r2 = []
    for N in (40, 80):
        x = cmath.exp(1j*deg(epsd))/N; t = -2j*PI*x; D = line_integral(a, x, deg(thsd), 'JmI') - c0(a)
        row.append(abs(D)*N); r2.append(abs(D - c1(a)*t)/abs(c1(a)*t))
    lim = 2*PI*c1abs(a); dev3 = max(dev3, r2[1]/max(r2[0], 1e-9)); bnd3 = max(bnd3, max(row)/lim); rows += 1
    print("     %.2f  %2d  %5.1f   %8.3f %8.3f   %8.3f   %.3f %.3f" % (a, epsd, thsd, row[0], row[1], lim, r2[0], r2[1]), flush=True)
ok(bnd3 < 2.0 and dev3 < 0.75, "3. Theorem 298 (a): |D|/|x| <= %.2f times 2 pi |c_1|, and |D - c_1 t|/|c_1 t| shrinks by the factor %.2f or better from |x| = 1/40 to 1/80 (%d cases)" % (bnd3, dev3, rows))
print("   case (b), D = i P e^{-pi i a} J - 1/(1 - 2z):  a | eps | theta_s | |D|/|x| at |x| = 1/40, 1/80 | 2 pi |c_1| | |D - c_1 t|/|c_1 t| at 1/40, 1/80")
dev4 = 0; bnd4 = 0; rows = 0
for a, epsd, thsd in ((0.2, 15, 35), (0.3, 30, 50), (0.5, 45, 62), (0.6, 60, 70), (0.8, 30, 55), (0.9, 60, 72), (1.0, 45, 65)):
    row = []; r2 = []
    for N in (40, 80):
        x = cmath.exp(1j*deg(epsd))/N; t = -2j*PI*x; D = line_integral(a, x, deg(thsd), 'J') - c0(a)
        row.append(abs(D)*N); r2.append(abs(D - c1(a)*t)/abs(c1(a)*t))
    lim = 2*PI*c1abs(a); dev4 = max(dev4, r2[1]/max(r2[0], 1e-9)); bnd4 = max(bnd4, max(row)/lim); rows += 1
    print("     %.2f  %2d  %5.1f   %8.3f %8.3f   %8.3f   %.3f %.3f" % (a, epsd, thsd, row[0], row[1], lim, r2[0], r2[1]), flush=True)
ok(bnd4 < 2.0 and dev4 < 0.75, "4. Theorem 298 (b): |D|/|x| <= %.2f times 2 pi |c_1|, and |D - c_1 t|/|c_1 t| shrinks by the factor %.2f or better from |x| = 1/40 to 1/80 (%d cases)" % (bnd4, dev4, rows))

# ---------------------------------------------------------------- 5. Corollary 133
def roots(a):
    c = cmath.exp(-2j*PI*a); d = cmath.sqrt(1 + 4*c); W1 = (-1 + d)/2; W2 = (-1 - d)/2
    return (W1, W2) if W1.imag > 0 else (W2, W1)
def Vpot(w, alpha): return -w*w/2 - 2j*PI*alpha*w + complex(Li2(-cmath.exp(w)))
def r_k(a, eps):
    W0, W1 = roots(a); return (1j*cmath.exp(-1j*eps)*(Vpot(cmath.log(W1), a) + PI**2/12)).real
mx = -9.0
for a in np.linspace(0.01, 0.99, 99):
    emax = min(math.atan(a/GAMMA), deg(60))
    for eps in np.linspace(1e-3, emax, 60): mx = max(mx, r_k(a, eps))
def T_ker(a, x):
    t = -2j*PI*x; b = cmath.sqrt(x); W0, W1 = roots(a); w1 = cmath.log(W1)
    return 1j*cmath.exp(-1j*PI*a)/(2**0.5*b)/(2*PI*b)*cmath.sqrt(2*PI*t*(1 + W1)/(1 + 2*W1))*cmath.exp(PI**2/(12*t) + t/6 + Vpot(w1, a)/t)
big = 0; small = 0
print("   K = i P e^{-pi i a} I(a/b) as (J on one line) - (J - I on another), against the saddle value T_ker:  a | eps | |x| | |K| | |K/T_ker - 1|/|t|")
for a, epsd in ((0.2, 30), (0.3, 30), (0.5, 45), (0.6, 60)):
    for N in (20, 40):
        x = cmath.exp(1j*deg(epsd))/N
        K = line_integral(a, x, deg(epsd + 12), 'J') - line_integral(a, x, deg(82), 'JmI'); Tk = T_ker(a, x)
        rel = abs(K/Tk - 1)/abs(2*PI*x); big = max(big, rel)
        if N == 20: k20 = abs(K)
        else: small = max(small, abs(K)/k20)
        print("     %.2f  %2d  1/%d  %9.3e  %6.3f" % (a, epsd, N, abs(K), rel), flush=True)
ok(mx <= 1e-9 and big < 1.0 and small < 0.2, "5. Corollary 133: max of r_k(a, eps) over tan(eps) < a/gamma, eps <= 60 deg is %.2e (negative); K from two lines falls by the factor %.2f or more from |x| = 1/20 to 1/40 and equals the saddle value of v26 Theorem 7' within %.2f |t|" % (mx, small, big))

# ---------------------------------------------------------------- 6. against the series of F
def F_series(a, x):
    mp.mp.dps = 40 + int(0.07/abs(x)/math.sin(cmath.phase(x)))
    q = mp.expjpi(2*mp.mpmathify(x)); z = mp.expjpi(2*a); s = mp.mpc(0); poch = mp.mpc(1); n = 0; qn = mp.mpc(1); zq = mp.mpc(1)
    while True:
        s += zq*poch; n += 1; qn *= q; poch *= 1 + qn; zq *= z*qn
        if n > 50 and abs(zq*poch) < mp.mpf(10)**(-mp.mp.dps + 8)*max(abs(s), 1) and abs(qn) < 0.5: break
    return complex(s)
def grow_integral(a, x):                      # -i P e^{-pi i a} I((a-1)/b) on the -45 degree line through its saddle log W0
    W0, W1 = roots(a); wst = cmath.log(W0); d = cmath.exp(-1j*PI/4); du = 0.002
    u = np.arange(-6, 6 + du/2, du); w = wst + u*d
    lf = logf(w, a - 1, x); t = -2j*PI*x
    pref = -1j*cmath.exp(-1j*PI*a)*cmath.exp(t/6)/(2**0.5*2*PI*x)                 # -i e^{-pi i a} P (2 pi b)^{-1} e^{-pi^2/(12t)}
    return np.sum(np.exp(lf))*du*d*pref
print("   F against G + K + 1/(1 - 2z):  a | eps | |x| | |F| | |F - G - K - c0|/|x| | |K|")
worst6 = 0
for a, epsd, thsd in ((0.05, 45, 60), (0.1, 30, 60), (0.3, 45, 78), (0.5, 45, 81), (0.8, 60, 84)):
    for N in (40, 80):
        x = cmath.exp(1j*deg(epsd))/N
        Fv = F_series(a, x); G = grow_integral(a, x)
        JmI = line_integral(a, x, deg(thsd), 'JmI')
        # K = i P e^{-pi i a} I(a/b): from Theorem 7' (saddle value), as in angle_map.py
        t = -2j*PI*x; K = T_ker(a, x)
        res = abs(Fv - G - K - JmI)/(abs(t)*(abs(K) + 1)); worst6 = max(worst6, res)
        print("     %.2f  %2d  1/%d  %9.3e  %8.3f  %9.3e" % (a, epsd, N, abs(Fv), res, abs(K)), flush=True)
ok(worst6 < 1.0, "6. Corollary 132: |F - G - K - i P e^{-pi i a}(J - I)| <= %.2f |t| (|K| + 1), all three integrals numerical except K (saddle value)" % worst6)
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
