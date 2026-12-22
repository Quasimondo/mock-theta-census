"""Independent check of docs/addendum-v264.md (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from angle_map.py.
  1. Lemma P358: the dual series W(T; p) and W(p^2 T; p) summed directly at complex x, against the bound
     2|T||p|^2, and |p T| = e^{-2 pi (1 - a) sin(eps)/|x|}; |x| = sin(eps) (the edge of the lemma) and smaller.
  2. Observation M109 at |x| = 1/90 (v264: 1/60, 1/120) and at points off its grid: a = 0.04, 0.07, 0.25, 0.45, 0.7, 0.85,
     eps = 10, 25, 40, 55, 70, 80 degrees. F from its q-series (mpmath), T_grow and T_ker from their definitions in v264 §0:
     res2 = |F - T_grow - T_ker - 1/(1 - 2z)|/(|t|(|T_grow| + |T_ker| + 1)) <= 2.1, and without T_ker the quotient is large
     somewhere (T_ker is needed).
"""
import time, math, mpmath as mp
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
# ---------------------------------------------------------------- 1
mp.mp.dps = 30
worst = 0; worst2 = 0; pt = 0
for eps in (10, 30, 60, 85):
    e = mp.radians(eps)
    for X in (mp.sin(e), mp.sin(e)/2, mp.sin(e)/5):
        x = X*mp.expj(e)
        for a in (0.05, 0.5, 0.95):
            p = mp.exp(-1j*mp.pi/x); T = mp.exp(1j*mp.pi*(2*a - 1)/x)
            def Wd(TT):
                s = 0; po = 1
                for n in range(60):
                    s += (-TT)**n*p**(n*n + n)*po; po *= 1 - p**(2*n + 1)
                return s
            worst = max(worst, abs(Wd(T) - 1)/(2*abs(T)*abs(p)**2))
            worst2 = max(worst2, abs(Wd(p*p*T) - 1)/(2*abs(T)*abs(p)**4))
            pt = max(pt, abs(abs(p*T)/mp.exp(-2*mp.pi*(1 - a)*mp.sin(e)/X) - 1))
ok(worst <= 1 and worst2 <= 1 and pt < 1e-12, "1. Lemma P358: |W(T;p) - 1|/(2|T||p|^2) <= %.3f, |W(p^2 T;p) - 1|/(2|T||p|^4) <= %.3f, |pT| as stated (rel. %.0e; a enters as a double)" % (worst, worst2, pt))
# ---------------------------------------------------------------- 2
def F_series(a, x):
    q = mp.expjpi(2*x); z = mp.expjpi(2*a); s = 0; zn = 1; qtri = 1; poch = 1; qn = 1; n = 0
    while True:
        term = zn*qtri*poch; s += term; n += 1
        qn *= q; zn *= z; qtri *= qn; poch *= 1 + qn
        if n > 30 and abs(zn*qtri*poch) < mp.mpf(10)**(-mp.mp.dps + 5)*max(1, abs(s)): return s
def saddles(a, x):
    t = -2j*mp.pi*x; b = mp.sqrt(x); z = mp.expjpi(2*a)
    d = mp.sqrt(1 + 4/z); r1 = (-1 + d)/2; r2 = (-1 - d)/2
    W0, W1 = (r1, r2) if mp.im(r1) > 0 else (r2, r1)
    w0 = mp.log(W0); w1 = mp.log(W1)
    V = lambda w, al: -w*w/2 - 2j*mp.pi*al*w + mp.polylog(2, -mp.exp(w))
    Tg = (1 + W0)*mp.sqrt(W0)*mp.sqrt(mp.pi/(t*(1 + 2*W0)))*mp.exp((V(w0, a - 1) + mp.pi**2/12)/t)
    P = mp.exp(mp.pi**2/(12*t) + t/6)/(mp.sqrt(2)*b)
    Tk = 1j*P*mp.expjpi(-a)/(2*mp.pi*b)*mp.sqrt(2*mp.pi*t*(1 + W1)/(1 + 2*W1))*mp.exp(V(w1, a)/t)
    return Tg, Tk, 1/(1 - 2*z), t
N = 90; r2max = 0; r1max = 0
print("   a      eps   2 pi|x| log|F|   res2    res(no T_ker)")
for a in (0.04, 0.07, 0.25, 0.45, 0.7, 0.85):
    for eps in (10, 25, 40, 55, 70, 80):
        e = mp.radians(eps); mp.mp.dps = 40 + int(0.08*N/mp.sin(e))
        x = mp.expj(e)/N; Fv = F_series(a, x); Tg, Tk, c0, t = saddles(a, x)
        r2 = abs(Fv - Tg - Tk - c0)/(abs(t)*(abs(Tg) + abs(Tk) + 1))
        r1 = abs(Fv - Tg - c0)/(abs(t)*(abs(Tg) + 1))
        r2max = max(r2max, r2); r1max = max(r1max, r1)
        print("   %.2f   %2d   %+8.4f   %8.3f   %9.2e" % (a, eps, float(2*mp.pi/N*mp.log(abs(Fv))), float(r2), float(r1)), flush=True)
ok(r2max <= 2.1 and r1max > 20, "2. Observation M109 at |x| = 1/90, 36 new points: res2 <= %.2f; without T_ker up to %.0f" % (float(r2max), float(r1max)))
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
