"""Independent check of docs/addendum-v270.md (Claude Opus 5.5, 23 Dec 2026). Own code, except check 1, which reruns the
certificate (its logic was read, see the check note).
  1. certify_z1.py rerun at 128 bits instead of 64.
  2. Lemma P365: the contours of z1.json rebuilt from the table and sampled with my own dilogarithm (scipy), 801 values of a
     in [0.95, 1], a = 1 and the box ends included, every piece out to Re w = +-40: Im D >= 0.05 min(d^2, d), Re D <= 0,
     (ii) -1 <= Im w <= eta_L < pi - 1.8, (iii) |s| >= 2.2 on both sides of w_0; and on the ray r - i (r >= 0, 51 values of
     a): Im V' >= 1, Re V' <= -r.
  3. Theorem 302 with Faddeev's function from my product formula, G by quadrature over C_a, W_0 the analytic branch:
     (G/T_grow - 1)/t converges as |x| -> 0 to one complex number for 10, 25, 40, 60 degrees (x real excluded: the product
     formula needs Im x > 0) at a = 0.955, 0.985, 1.
     At a = 0.96 the contour of v270 and the contour of v269 (c) give the same G (deformation).
  4. Corollary 137 (i): F from its q-series against T_grow + 1/(1 - 2z) at a = 0.96, 0.99, 1 and 42, 50, 58 degrees,
     |x| = 1/40, 1/80, 1/160: the remainder divided by |x|(|T_grow| + 1) is bounded (not increasing); and the numbers of
     the proof (the lines of Theorem 298 at theta_s = 84.5 and eps + 20 degrees).
"""
import sys, os, json, math, cmath, time, warnings, io, contextlib, importlib.util
warnings.filterwarnings('ignore')
import numpy as np, mpmath as mp
from scipy.special import spence
HERE = os.path.dirname(os.path.abspath(__file__)); PS = os.path.join(HERE, '..')
T0 = time.time(); N_OK = N_ALL = 0; PI = math.pi
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
# ---------------------------------------------------------------- 1
spec = importlib.util.spec_from_file_location("cz1", os.path.join(HERE, 'certify_z1.py')); m = importlib.util.module_from_spec(spec)
old = sys.argv[:]; cwd = os.getcwd(); os.chdir('/tmp'); buf = io.StringIO()
try:
    with contextlib.redirect_stdout(buf):
        import flint; flint.ctx.prec = 128
        spec.loader.exec_module(m); m.main()
finally:
    sys.argv = old; os.chdir(cwd)
o = buf.getvalue()
ok("CERTIFIED:" in o and "NOT CERTIFIED" not in o and "FAIL" not in o, "1. certify_z1.py rerun at 128 bits: CERTIFIED")
# ---------------------------------------------------------------- helpers
def W0of(a): return (-1 + cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)))/2          # the analytic branch
def V(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + spence(1 + np.exp(w))
B = json.load(open(os.path.join(HERE, 'z1.json')))['boxes']
def boxes_of(a): return [b for b in B if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12]
def pieces(a, b, far):
    w0 = cmath.log(W0of(a)); d = cmath.exp(1j*math.radians(b['th'])); h = b['h']
    sL = (b['eta_L'] - w0.imag)/d.imag; sR = (w0.imag + h)/d.imag
    CL = w0 + sL*d; CR = w0 - sR*d
    return [(complex(-far, b['eta_L']), CL), (CL, CR), (CR, complex(far, -h))], w0, sL, sR, CL, CR
def sample(pcs, hh=0.004):
    return np.concatenate([p + (q - p)*np.linspace(0, 1, max(2, int(abs(q - p)/hh))) for p, q in pcs])
# ---------------------------------------------------------------- 2
mn = 1e9; mre = -1e9; geo = True; nb = 0
for a in sorted(set(list(np.linspace(0.95, 1.0, 801)) + [bb['a_lo'] for bb in B] + [1.0])):
    for b in boxes_of(a):
        pcs, w0, sL, sR, CL, CR = pieces(a, b, 40.0); w = sample(pcs); nb += 1
        D = V(w, a) - V(np.array(w0), a); dist = np.abs(w - w0); msk = dist > 1e-3; mm = np.minimum(dist[msk]**2, dist[msk])
        mn = min(mn, np.min(D.imag[msk]/mm)); mre = max(mre, np.max(D.real[msk]/mm))
        geo &= bool(np.all(w.imag >= -1 - 1e-12) and np.all(w.imag <= b['eta_L'] + 1e-12) and b['eta_L'] < PI - 1.8
                    and sL >= 2.2 and sR >= 2.2 and CR.real > 0)
ray = True
for a in np.linspace(0.95, 1.0, 51):
    r = np.linspace(0, 40, 4001); w = r - 1j
    Vp = -w + 2j*PI*(1 - a) - np.log1p(np.exp(w))
    ray &= bool(np.all(Vp.imag >= 1 - 1e-12) and np.all(Vp.real <= -r + 1e-12))
ok(mn >= 0.05 and mre <= 0 and geo and ray, "2. Lemma P365: %d contours sampled: min Im D/min(d^2, d) = %.4f (>= 0.05), max Re D/min(d^2, d) = %.4f; "
   "(ii), (iii) hold; on the ray r - i: Im V' >= 1, Re V' <= -r" % (nb, mn, mre))
# ---------------------------------------------------------------- 3
def l1pe(lu): return np.where(lu.real > 0, lu + np.log1p(np.exp(-lu)), np.log1p(np.exp(lu)))
def Lam(w, x):
    lq = 2j*PI*x; lqt = -2j*PI/x; K1 = int(40/(-lq.real)) + 5; K2 = int(40/(-lqt.real)) + 5
    num = 0; den = 0
    for k in range(K1): num = num + l1pe(w + 1j*PI*x + k*lq)
    for k in range(K2): den = den + l1pe(w/x - 1j*PI/x + k*lqt)
    return num - den
def Tgrow(a, x):
    t = -2j*PI*x; W0 = W0of(a); w0 = cmath.log(W0); Vw0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(mp.polylog(2, -W0))
    return (1 + W0)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W0)))*cmath.exp((Vw0 + PI**2/12)/t)
def G(a, x, pcs, hmax=0.003):
    t = -2j*PI*x; b = cmath.sqrt(x); h = min(hmax, 0.15*abs(x)**0.5); tot = 0
    for p, q in pcs:
        n = max(3, int(abs(q - p)/h)); ww = p + (q - p)*np.linspace(0, 1, n)
        lg = -ww*ww/(2*t) + (a - 1)*ww/x - Lam(ww, x); mx = lg.real.max(); f = np.exp(lg - mx)
        tot += np.exp(mx)*(np.sum(f) - 0.5*(f[0] + f[-1]))*(q - p)/(n - 1)
    P = 2**-0.5/b*cmath.exp(PI**2/(12*t) + t/6)
    return -1j*P*cmath.exp(-1j*PI*a)*tot/(2*PI*b)
good = True
print("   a      eps   (G/T_grow - 1)/t at |x| = 1/40, 1/80, 1/160")
for a in (0.955, 0.985, 1.0):
    pcs = pieces(a, boxes_of(a)[0], 12.0)[0]; lims = []
    for eps in (10, 25, 40, 60):
        cs = []
        for N in (40, 80, 160):
            x = cmath.exp(1j*math.radians(eps))/N; t = -2j*PI*x
            cs.append((G(a, x, pcs)/Tgrow(a, x) - 1)/t)
        print("   %.3f  %2d   %s" % (a, eps, "  ".join("%+.4f%+.4fi" % (c.real, c.imag) for c in cs)), flush=True)
        good &= abs(cs[2] - cs[1]) < 0.7*abs(cs[1] - cs[0]) + 2e-3; lims.append(cs[2])
    spread = max(abs(u - v) for u in lims for v in lims); print("   a = %.3f: spread over the angles at 1/160: %.4f" % (a, spread)); good &= spread < 0.02
# the same G over the contour of v269 (c) at a = 0.96
sys.path.insert(0, os.path.join(PS, 'v268'))
CH = json.load(open(os.path.join(PS, 'v269', 'high.json')))['boxes']
def pieces67(a, Bx, far):
    E = 1j*cmath.exp(1j*math.radians(60)); W0 = W0of(a); w0 = cmath.log(W0); d = cmath.exp(1j*math.radians(Bx['th'])); etaL = Bx['eta_L']
    P_axis = w0 + (-w0.imag/d.imag)*d
    if Bx['case'] == 'A':
        corner = w0 + ((etaL - w0.imag)/d.imag)*d; pcs = [(complex(-far, etaL), corner), (corner, P_axis)]
    else:
        Mx = np.array([[d.real, -E.real], [d.imag, -E.imag]]); s_, u_ = np.linalg.solve(Mx, [-w0.real, PI - w0.imag])
        P_ray = 1j*PI + u_*E; top = 1j*PI + ((etaL - PI)/E.imag)*E
        pcs = [(complex(-far, etaL), top), (top, P_ray), (P_ray, P_axis)]
    return pcs + [(P_axis, complex(far, 0))]
a = 0.96; x = cmath.exp(1j*math.radians(30))/80
# trapezoid on each straight piece: the error is O(h^2) from the corners, so a finer step for this comparison
g1 = G(a, x, pieces(a, boxes_of(a)[0], 12.0)[0], 0.0008); g2 = G(a, x, pieces67(a, [b for b in CH if b['a_lo'] <= a <= b['a_hi']][0], 12.0), 0.0008)
print("   a = 0.96, 30 degrees, |x| = 1/80: G over C_a of v270 and over the contour of v269 (c): rel. difference %.1e" % (abs(g1 - g2)/abs(g1)))
ok(good and abs(g1 - g2) < 1e-6*abs(g1), "3. Theorem 302: (G/T_grow - 1)/t converges to one complex number for 10-60 degrees at a = 0.955, 0.985, 1; the contours of v270 and v269 (c) give the same G")
# ---------------------------------------------------------------- 4
def F_series(a, x):
    q = mp.expjpi(2*x); z = mp.expjpi(2*a); s = 0; zn = 1; qtri = 1; poch = 1; qn = 1; n = 0
    while True:
        term = zn*qtri*poch; s += term; n += 1
        qn *= q; zn *= z; qtri *= qn; poch *= 1 + qn
        if n > 30 and abs(zn*qtri*poch) < mp.mpf(10)**(-mp.mp.dps + 5)*max(1, abs(s)): return s
def Tg_mp(a, x):
    t = -2j*mp.pi*x; z = mp.expjpi(2*a); W0 = (-1 + mp.sqrt(1 + 4/z))/2
    if a < 1: assert mp.im(W0) > 0
    w0 = mp.log(W0); Vw = -w0*w0/2 - 2j*mp.pi*(a - 1)*w0 + mp.polylog(2, -W0)
    return (1 + W0)*mp.sqrt(W0)*mp.sqrt(mp.pi/(t*(1 + 2*W0)))*mp.exp((Vw + mp.pi**2/12)/t), t, 1/(1 - 2*z)
rmax = 0; incr = False
print("   a      eps   |F - T_grow - 1/(1-2z)|/(|x|(|T_grow| + 1)) at |x| = 1/40, 1/80, 1/160")
for a in (0.96, 0.99, 1.0):
    for eps in (42, 50, 58):
        rs = []
        for N in (40, 80, 160):
            e = mp.radians(eps); mp.mp.dps = 30 + int(0.1*N/mp.sin(e)); x = mp.expj(e)/N
            Fv = F_series(mp.mpf(a), x); Tg, t, c0 = Tg_mp(mp.mpf(a), x)
            rs.append(float(abs(Fv - Tg - c0)/(abs(x)*(abs(Tg) + 1))))
        print("   %.2f   %2d   %s" % (a, eps, "  ".join("%.3f" % r for r in rs)), flush=True)
        rmax = max(rmax, max(rs)); incr |= rs[2] > 1.1*rs[0]
mp.mp.dps = 30; g = math.log(2)/(2*PI); c845 = math.cos(math.radians(84.5)); s845 = math.sin(math.radians(84.5))
nums = (g*s845 - c845 >= 0.0139, 1.95*c845 - g*s845 >= 0.077, 0.95*math.cos(math.radians(80)) - g*math.sin(math.radians(80)) >= 0.0539, g*math.sin(math.radians(60)) >= 0.095)
print("   proof of (i): %.4f, %.4f, %.4f, %.4f" % (g*s845 - c845, 1.95*c845 - g*s845, 0.95*math.cos(math.radians(80)) - g*math.sin(math.radians(80)), g*math.sin(math.radians(60))))
ok(rmax < 5 and not incr and all(nums), "4. Corollary 137 (i): remainder/(|x|(|T_grow|+1)) <= %.2f at 27 points, not increasing as |x| -> 0; the four bounds of the proof hold" % rmax)
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
