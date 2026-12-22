"""Independent check of docs/addendum-v267.md (Claude Opus 5.5, 22 Dec 2026). Own code, except check 2, which reruns the
certificate itself at another precision (its logic was read, see the check note).
  1. Ingredients: Li_2 of python-flint is called as Li_2(z) = z.polylog(2) (against mpmath); V'(w_0) = 0 with the principal
     branches (so w_0 is the saddle) and 1/2 < pi - Im w_0, Im w_0 > 0, on a fine grid of a.
  2. certify_contour.py rerun at 128 bits instead of 64: the same verdict (a check on rounding, not on the logic).
  3. The contours of contours.json sampled densely with my own dilogarithm (scipy spence), a in steps of 0.0005 (1301 values,
     v267: three per box), every piece to |Re w| = 40: Im D/min(d^2, d) >= 0.05, Re D <= 0, and the facts (ii).
  4. Theorem 299 with Faddeev's function from my product formula (check_v265.py) at points not used in v267 (a = 0.4, 0.62,
     0.88; arg x = 20, 45, 55 degrees; |x| = 1/40, 1/80, 1/160), G by quadrature over C_a: the first correction
     (G/T_grow - 1)/t converges, and to the same complex number for every angle (an expansion in powers of t).
"""
import sys, os, json, math, cmath, time, warnings
warnings.filterwarnings('ignore')
import numpy as np, mpmath as mp
from scipy.special import spence
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
# ---------------------------------------------------------------- 1
from flint import acb
e = 0
for zc in (0.3 + 0.2j, -2.5 + 0.1j, -7 - 3j, 0.9 + 0.9j):
    e = max(e, abs(complex(acb(zc.real, zc.imag).polylog(2)) - complex(mp.polylog(2, zc))))
def W0of(a):
    z = cmath.exp(2j*PI*a); d = cmath.sqrt(1 + 4/z); r1 = (-1 + d)/2; r2 = (-1 - d)/2
    return r1 if r1.imag > 0 else r2
def V(w, a): return -w*w/2 - 2j*PI*(a - 1)*w + spence(1 + np.exp(w))
def V1(w, a): return -w - 2j*PI*(a - 1) - np.log(1 + np.exp(w))
res = 0; ims = []
for a in np.linspace(0.30, 0.95, 1301):
    w0 = cmath.log(W0of(a)); res = max(res, abs(V1(np.array(w0), a))); ims.append(w0.imag)
ok(e < 1e-14 and res < 1e-12 and min(ims) > 0 and PI - max(ims) > 0.5,
   "1. flint polylog is Li_2(z) (%.0e); V'(w_0) = 0 with principal branches (%.0e); 0 < Im w_0 <= %.3f < pi - 1/2" % (e, res, max(ims)))
# ---------------------------------------------------------------- 2
import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("cc", os.path.join(os.path.dirname(os.path.abspath(__file__)), "certify_contour.py"))
cc = importlib.util.module_from_spec(spec); sys_argv = sys.argv; sys.argv = ["x", "0.30", "0.95", "60"]
spec.loader.exec_module(cc); cc.ctx.prec = 128
buf = io.StringIO()
with contextlib.redirect_stdout(buf): cc.main()
sys.argv = sys_argv; out = buf.getvalue()
ok("CERTIFIED:" in out and "FAIL" not in out, "2. the certificate rerun at 128 bits: %s" % [l for l in out.splitlines() if l.startswith(("CERT", "NOT"))][0][:60])
# ---------------------------------------------------------------- 3
C = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "contours.json")))
E = 1j*cmath.exp(1j*math.radians(60))
def contour(a, B, h=0.004, far=40.0):
    """the polyline C_a of box B, from Re w = -far on the left ray to +far on the real axis"""
    W0 = W0of(a); w0 = cmath.log(W0); d = cmath.exp(1j*math.radians(B['th'])); etaL = B['eta_L']
    s_axis = -w0.imag/d.imag; P_axis = w0 + s_axis*d
    if B['case'] == 'A':
        s_c = (etaL - w0.imag)/d.imag; corner = w0 + s_c*d; pieces = [(complex(-far, etaL), corner), (corner, P_axis)]
    else:
        # line meets the ray i pi + u E:  w0 + s d = i pi + u E
        M = np.array([[d.real, -E.real], [d.imag, -E.imag]]); s_, u_ = np.linalg.solve(M, [-w0.real, PI - w0.imag])
        P_ray = 1j*PI + u_*E; uL = (etaL - PI)/E.imag; top = 1j*PI + uL*E
        pieces = [(complex(-far, etaL), top), (top, P_ray), (P_ray, P_axis)]
    pieces.append((P_axis, complex(far, 0)))
    pts = []
    for p, q in pieces:
        n = max(2, int(abs(q - p)/h)); pts.append(p + (q - p)*np.linspace(0, 1, n))
    return np.concatenate(pts), w0, pieces
worst = 1e9; worstre = -1e9; geo = True
for a in np.linspace(0.30, 0.95, 1301):
    B = [b for b in C['boxes'] if b['a_lo'] - 1e-12 <= a <= b['a_hi'] + 1e-12][0]
    w, w0, pcs = contour(a, B)
    D = V(w, a) - V(np.array(w0), a); dist = np.abs(w - w0); m = dist > 1e-3
    worst = min(worst, np.min(D.imag[m]/np.minimum(dist[m]**2, dist[m]))); worstre = max(worstre, np.max(D.real[m]/np.minimum(dist[m]**2, dist[m])))
    lam = (np.exp(-1j*math.radians(60))*(w - 1j*PI)).real
    geo &= bool(np.all(w.imag >= -1e-12) and np.all(w.imag <= B['eta_L'] + 1e-9) and B['eta_L'] < 3*PI - 0.1
                and np.all(lam[w.imag > PI + 1e-9] <= 1e-9) and np.all(w.imag[w.real > 1e-9] < PI))
ok(worst >= 0.05 and worstre <= 0 and geo, "3. 1301 contours sampled to |Re w| = 40: min Im D/min(d^2, d) = %.4f (>= 0.05), max Re D/min(d^2, d) = %.4f, facts (ii) hold" % (worst, worstre))
# ---------------------------------------------------------------- 4
def l1pe(lu): return np.where(lu.real > 0, lu + np.log1p(np.exp(-lu)), np.log1p(np.exp(lu)))
def Lam(w, x):
    lq = 2j*PI*x; lqt = -2j*PI/x
    K1 = int(40/(-lq.real)) + 5; K2 = int(40/(-lqt.real)) + 5
    num = 0; den = 0
    for k in range(K1): num = num + l1pe(w + 1j*PI*x + k*lq)
    for k in range(K2): den = den + l1pe(w/x - 1j*PI/x + k*lqt)
    return num - den
def G_over_T(a, x):
    B = [b for b in C['boxes'] if b['a_lo'] <= a <= b['a_hi']][0]
    t = -2j*PI*x; b = cmath.sqrt(x)
    w, w0, pcs = contour(a, B, h=min(0.003, 0.15*abs(x)**0.5), far=12.0)
    # integrate piece by piece (trapezoid on each straight piece)
    tot = 0
    for p, q in pcs:
        n = max(3, int(abs(q - p)/min(0.003, 0.15*abs(x)**0.5))); ww = p + (q - p)*np.linspace(0, 1, n)
        lg = -ww*ww/(2*t) + (a - 1)*ww/x - Lam(ww, x)
        mx = lg.real.max(); f = np.exp(lg - mx); dw = (q - p)/(n - 1)
        tot += np.exp(mx)*(np.sum(f) - 0.5*(f[0] + f[-1]))*dw
    I = tot/(2*PI*b)
    P = 2**-0.5/b*cmath.exp(PI**2/(12*t) + t/6)
    G = -1j*P*cmath.exp(-1j*PI*a)*I
    W0 = W0of(a); w0 = cmath.log(W0)
    Vw0 = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(mp.polylog(2, -W0))
    Tg = (1 + W0)*cmath.exp(w0/2)*cmath.sqrt(PI/(t*(1 + 2*W0)))*cmath.exp((Vw0 + PI**2/12)/t)
    return G/Tg, t
print("   a     eps   |x|     (G/T_grow - 1)/t")
good = True; lims = {}
for a in (0.4, 0.62, 0.88):
    vals = {}
    for eps in (20, 45, 55):
        for N in (40, 80, 160):
            r, t = G_over_T(a, cmath.exp(1j*math.radians(eps))/N); c = (r - 1)/t; vals[(eps, N)] = c
            print("   %.2f  %2d  1/%-4d  %+.5f %+.5fi" % (a, eps, N, c.real, c.imag), flush=True)
    # convergence in |x| at each angle, and the limits at the three angles close to each other
    for eps in (20, 45, 55):
        d1 = abs(vals[(eps, 80)] - vals[(eps, 40)]); d2 = abs(vals[(eps, 160)] - vals[(eps, 80)])
        good &= d2 < 0.7*d1 + 1e-4
    spread = max(abs(vals[(e1, 160)] - vals[(e2, 160)]) for e1 in (20, 45, 55) for e2 in (20, 45, 55))
    spread40 = max(abs(vals[(e1, 40)] - vals[(e2, 40)]) for e1 in (20, 45, 55) for e2 in (20, 45, 55))
    lims[a] = (spread40, spread)
    good &= spread < spread40 or spread < 2e-3
print("   spread of (G/T_grow - 1)/t over the three angles at |x| = 1/40 and 1/160:", {a: ("%.4f" % s0, "%.4f" % s1) for a, (s0, s1) in lims.items()})
ok(good, "4. Theorem 299: (G/T_grow - 1)/t converges as |x| -> 0 at each angle, towards one complex number for all angles")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
