"""Independent check of docs/addendum-v268.md and docs/addendum-v269.md (Claude Opus 5.5, 22 Dec 2026). Own code, except
check 1, which reruns the three certificates (their logic was read, see the check notes). The window contours of v269 have
the shape of v268, so one script serves both; check_v269.py runs it.
  1. certify_contour2.py, certify_window.py, certify_high.py rerun at 128 bits instead of 64: the same verdicts.
  2. v268: contours2.json sampled with my own dilogarithm (scipy), a in steps of 0.0005, every piece out to |Re w| = 40:
     Im D >= 0.02 min(d^2, d), Re D <= 0; and the facts of Lemma P363 (ii).
  3. v269 (b): windows.json sampled the same way: Im(e^{-i eps}D) >= 0.05 min(d^2, d) at 13 angles in each window
     (not only at its ends); (c): high.json, a in steps of 0.0001: Im D >= 0.05 min(d^2, d), Re D <= 0.
  4. Theorems 300, 301 with Faddeev's function from my product formula, G by quadrature over the contours, at points not
     used in v268, v269: (G/T_grow - 1)/t converges as |x| -> 0 to one complex number for all angles, and at 15 degrees
     (where both v268 and the first window of v269 apply) the two contours give the same G.
"""
import sys, os, json, math, cmath, time, warnings, io, contextlib, importlib.util
warnings.filterwarnings('ignore')
import numpy as np, mpmath as mp
from scipy.special import spence
HERE = os.path.dirname(os.path.abspath(__file__)); PS = os.path.join(HERE, '..')
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
# ---------------------------------------------------------------- 1
def rerun(path, argv):
    spec = importlib.util.spec_from_file_location("m%d" % len(path), path); m = importlib.util.module_from_spec(spec)
    old = sys.argv; sys.argv = argv; cwd = os.getcwd(); os.chdir("/tmp")       # do not overwrite the json files
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            if path.endswith('certify_high.py'):
                sys.path.insert(0, os.path.join(PS, 'v267'))
                import flint; flint.ctx.prec = 128
                spec.loader.exec_module(m)
            else:
                spec.loader.exec_module(m); m.ctx.prec = 128; m.main()
    finally:
        sys.argv = old; os.chdir(cwd)
    return buf.getvalue()
outs = [rerun(os.path.join(PS, 'v268', 'certify_contour2.py'), ['x']), rerun(os.path.join(PS, 'v269', 'certify_window.py'), ['x']),
        rerun(os.path.join(PS, 'v269', 'certify_high.py'), ['x'])]
ok(all(("CERTIFIED:" in o and "NOT CERTIFIED" not in o and "FAIL" not in o) for o in outs), "1. the three certificates rerun at 128 bits: all CERTIFIED")
# ---------------------------------------------------------------- helpers
def W0of(a):
    z = cmath.exp(2j*PI*a); d = cmath.sqrt(1 + 4/z); r1 = (-1 + d)/2; r2 = (-1 - d)/2
    return r1 if r1.imag > 0 else r2
def V(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + spence(1 + np.exp(w))
def pieces68(a, B, far):
    """the contour of v268 / v269 (b) for box B: left ray | ray | Y->X | X->M | core | K->R | axis"""
    eps = B['eps']; e = 1j*cmath.exp(1j*math.radians(eps)); w0 = cmath.log(W0of(a)); d = cmath.exp(1j*math.radians(B['th']))
    X = complex(*B['X']); Y = 1j*PI + 0.15*e; uL = (B['eta_L'] - PI)/e.imag; U = 1j*PI + uL*e
    M = w0 + B['s2']*d; K = w0 - B['s1']*d; R = complex(B['R'], 0)
    return [(complex(-far, B['eta_L']), U), (U, Y), (Y, X), (X, M), (M, K), (K, R), (R, complex(far, 0))], w0
def pieces67(a, B, far):
    E = 1j*cmath.exp(1j*math.radians(60)); W0 = W0of(a); w0 = cmath.log(W0); d = cmath.exp(1j*math.radians(B['th'])); etaL = B['eta_L']
    P_axis = w0 + (-w0.imag/d.imag)*d
    if B['case'] == 'A':
        corner = w0 + ((etaL - w0.imag)/d.imag)*d; pcs = [(complex(-far, etaL), corner), (corner, P_axis)]
    else:
        Mx = np.array([[d.real, -E.real], [d.imag, -E.imag]]); s_, u_ = np.linalg.solve(Mx, [-w0.real, PI - w0.imag])
        P_ray = 1j*PI + u_*E; top = 1j*PI + ((etaL - PI)/E.imag)*E
        pcs = [(complex(-far, etaL), top), (top, P_ray), (P_ray, P_axis)]
    return pcs + [(P_axis, complex(far, 0))], w0
def sample(pcs, h=0.004):
    return np.concatenate([p + (q - p)*np.linspace(0, 1, max(2, int(abs(q - p)/h))) for p, q in pcs])
def box_of(boxes, a, key=None):
    for b in boxes:
        if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12 and (key is None or key(b)): return b
# ---------------------------------------------------------------- 2
C2 = json.load(open(os.path.join(HERE, 'contours2.json')))['boxes']
worst = 1e9; worstre = -1e9; geo = True
for a in np.linspace(0.05, 0.30, 501):
    B = box_of(C2, a, key=lambda b: True)
    # at a common end point of two steps both boxes are tested
    for B in [b for b in C2 if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12]:
        pcs, w0 = pieces68(a, B, 40.0); w = sample(pcs)
        D = V(w, a) - V(np.array(w0), a); dist = np.abs(w - w0); m = dist > 1e-3; mm = np.minimum(dist[m]**2, dist[m])
        worst = min(worst, np.min(D.imag[m]/mm)); worstre = max(worstre, np.max(D.real[m]/mm))
        lam = (np.exp(-1j*math.radians(B['eps']))*(w - 1j*PI)).real
        geo &= bool(np.all(w.imag >= -1e-12) and np.all(lam[w.imag >= PI] <= 1e-9) and np.all(w.real[w.imag >= PI] < 0) and PI - w0.imag > 0.08)
ok(worst >= 0.02 and worstre <= 0 and geo, "2. v268: contours sampled at 501 values of a: min Im D/min(d^2, d) = %.4f (>= 0.02), max Re D/min(d^2, d) = %.4f, facts (ii) hold" % (worst, worstre))
# ---------------------------------------------------------------- 3
CW = json.load(open(os.path.join(PS, 'v269', 'windows.json')))['boxes']
wmin = {}
for (e1, e2) in ((15.0, 30.0), (30.0, 60.0)):
    mn = 1e9
    for a in np.linspace(0.05, 0.30, 251):
        for B in [b for b in CW if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12 and b['e1'] == e1]:
            pcs, w0 = pieces68(a, B, 40.0); w = sample(pcs)
            D = V(w, a) - V(np.array(w0), a); dist = np.abs(w - w0); m = dist > 1e-3; mm = np.minimum(dist[m]**2, dist[m])
            for ang in np.linspace(e1, e2, 13):
                mn = min(mn, np.min((np.exp(-1j*math.radians(ang))*D[m]).imag/mm))
    wmin[(e1, e2)] = mn
CH = json.load(open(os.path.join(PS, 'v269', 'high.json')))['boxes']
hmin = 1e9; hre = -1e9
for a in np.linspace(0.95, 0.99, 401):
    for B in [b for b in CH if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12]:
        pcs, w0 = pieces67(a, B, 40.0); w = sample(pcs)
        D = V(w, a) - V(np.array(w0), a); dist = np.abs(w - w0); m = dist > 1e-3; mm = np.minimum(dist[m]**2, dist[m])
        hmin = min(hmin, np.min(D.imag[m]/mm)); hre = max(hre, np.max(D.real[m]/mm))
ok(min(wmin.values()) >= 0.05 and hmin >= 0.05 and hre <= 0,
   "3. v269: window contours, 13 angles per window: min %.4f ([15, 30]), %.4f ([30, 60]) (>= 0.05); a in [0.95, 0.99] (401 values): min Im D/min(d^2, d) = %.4f, max Re D/... = %.4f"
   % (wmin[(15.0, 30.0)], wmin[(30.0, 60.0)], hmin, hre))
# ---------------------------------------------------------------- 4
def l1pe(lu): return np.where(lu.real > 0, lu + np.log1p(np.exp(-lu)), np.log1p(np.exp(lu)))
def Lam(w, x):
    lq = 2j*PI*x; lqt = -2j*PI/x; K1 = int(40/(-lq.real)) + 5; K2 = int(40/(-lqt.real)) + 5
    num = 0; den = 0
    for k in range(K1): num = num + l1pe(w + 1j*PI*x + k*lq)
    for k in range(K2): den = den + l1pe(w/x - 1j*PI/x + k*lqt)
    return num - den
def G_over_T(a, x, pcs):
    t = -2j*PI*x; b = cmath.sqrt(x); h = min(0.003, 0.15*abs(x)**0.5); tot = 0
    for p, q in pcs:
        n = max(3, int(abs(q - p)/h)); ww = p + (q - p)*np.linspace(0, 1, n)
        lg = -ww*ww/(2*t) + (a - 1)*ww/x - Lam(ww, x); mx = lg.real.max(); f = np.exp(lg - mx)
        tot += np.exp(mx)*(np.sum(f) - 0.5*(f[0] + f[-1]))*(q - p)/(n - 1)
    P = 2**-0.5/b*cmath.exp(PI**2/(12*t) + t/6); G = -1j*P*cmath.exp(-1j*PI*a)*tot/(2*PI*b)
    W0 = W0of(a); w0 = cmath.log(W0); Vw0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(mp.polylog(2, -W0))
    Tg = (1 + W0)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W0)))*cmath.exp((Vw0 + PI**2/12)/t)
    return G/Tg, G, t
def contour_for(a, eps):
    if a >= 0.95 - 1e-12: return pieces67(a, box_of(CH, a), 12.0)[0], 'v269 (c)'
    if eps <= 15 + 1e-9 or (eps <= box_of(C2, a)['eps'] + 1e-9):
        return pieces68(a, box_of(C2, a), 12.0)[0], 'v268'
    e1 = 15.0 if eps <= 30 else 30.0
    return pieces68(a, box_of(CW, a, key=lambda b: b['e1'] == e1), 12.0)[0], 'v269 window %g' % e1
print("   a      eps   contour            (G/T_grow - 1)/t at |x| = 1/40, 1/80, 1/160")
good = True; lim = {}
for a, angs in ((0.08, (8, 25, 50)), (0.18, (12, 28, 55)), (0.975, (15, 40, 58))):
    for eps in angs:
        pcs, name = contour_for(a, eps); cs = []
        for N in (40, 80, 160):
            r, G, t = G_over_T(a, cmath.exp(1j*math.radians(eps))/N, pcs); cs.append((r - 1)/t)
        print("   %.3f  %2d   %-16s  %s" % (a, eps, name, "  ".join("%+.4f%+.4fi" % (c.real, c.imag) for c in cs)), flush=True)
        good &= abs(cs[2] - cs[1]) < 0.7*abs(cs[1] - cs[0]) + 2e-3
        lim[(a, eps)] = cs[2]
    vals = [lim[(a, e)] for e in angs]; spread = max(abs(u - v) for u in vals for v in vals)
    print("   a = %.3f: spread over the angles at 1/160: %.4f" % (a, spread)); good &= spread < 0.02
# the same G from two contours at 15 degrees
a = 0.12; x = cmath.exp(1j*math.radians(15))/80
g1 = G_over_T(a, x, pieces68(a, box_of(C2, a), 12.0)[0])[1]; g2 = G_over_T(a, x, pieces68(a, box_of(CW, a, key=lambda b: b['e1'] == 15.0), 12.0)[0])[1]
print("   a = 0.12, 15 degrees, |x| = 1/80: G over the contour of v268 and over the window contour of v269: rel. difference %.1e" % (abs(g1 - g2)/abs(g1)))
ok(good and abs(g1 - g2) < 1e-6*abs(g1), "4. Theorems 300, 301: (G/T_grow - 1)/t converges to one complex number for all angles at a = 0.08, 0.18, 0.975; the contours of v268 and v269 give the same G")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
