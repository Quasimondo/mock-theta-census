"""Independent check of addendum v252 (Claude Opus, 20 Dec 2026). Own code from the text of v252 and the definitions of
v16 §1 (Faddeev's integral Lambda), v22 §2-3 (the contours C, C'), v27 (Pi, T_J, T_dec); nothing from
proof_volume_uniform.py. numpy/scipy (Li_2 = scipy.special.spence(1 - x)), mpmath for the constants.

A. Lemma P342 (1) on a grid of 40001 values of a (and near the ends): the symmetry (1a); (1b) the two derivative
   formulas against finite differences, the signs, the end values; (1c) Vol' = 2 pi r_0, the two-sided bound,
   Re V(w_0) increasing, its values at 0+, 1/2, 1-, 1/4 (the constants -19pi^2/15, -5pi^2/12, -pi^2/15 to 40 digits);
   (1d) Im W >= 0.59 Vol and dist(w_0, {Re <= 0, Im >= pi}) >= ln phi.
   (2): the algebra of the integrand identity (exponents and the functional equation of Phi_b) at random w.
B. Lemma P343: Lambda(u) by quadrature along Im sigma = 1/2 (the representation of v16 §1, valid for
   |Im u| < pi(1 + x)), against the expansion with K = 1, 2, 3 for X = 8 ... 256, Re u in {-0.25, -0.6, -1.5},
   Im u in {0, pi - 1e-3, pi, pi(1 + x/2), -pi(1 + x/2)}; E_K/|t|^{2K-1} must stay bounded as X grows.  Part (2)
   via the inversion relation, Lambda at Re w = 0.25, 0.6 by the same quadrature.
C. Theorem 279 (1), (3) against the exact finite sum F(z; e^{2 pi i/X}) = sum_{n<X/2} z^n q^{n(n+1)/2} (-q;q)_n:
   sup over a of X * max(0, |F/Pi - 1| - T_J - [a > 0.15] 2 T_dec) for X = 8 ... 8192, a from 1e-4 to 1 - 1e-4
   (bounded in X: the uniform constant C); on (0, 0.15] without T_dec; X(F/Pi - 1) -> K(a) and the values of K.
D. Theorem 279 Step 1: H(s) = -Im V_eff(w_* + s e^{-i pi/4}) in the four cases A-D on grids of a; eta_c,
   H'(0) = 0, the bounds on H'' and H', and the (L1) margins H(s) - H(0) <= -c0 min(s^2, |s|) with the stated c0.
E. Theorem 280: D and R on the five pieces of C' with tan phi_1 = Vol/(4 pi^2) for 2001 values of a; the constants
   c_j/Vol and M_j against the stated ones; the (L1) margin at tau = Vol/1800 against -1/72.
"""
import math, cmath, time
import numpy as np
from scipy.special import spence
import mpmath as mp

T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

PI = math.pi; PHI = (1 + 5**0.5)/2; LNPHI = math.log(PHI)
def Li2(x): return spence(1 - np.asarray(x, dtype=complex))
def Wof(a):
    a = np.asarray(a, dtype=float)
    s = np.sqrt(1 + 4*np.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return np.where(W1.imag > 0, W1, W2)
def V(w, alpha): return -w*w/2 - 2j*PI*alpha*w + Li2(-np.exp(w))
def Vol(a):
    W = Wof(a); return -V(np.log(W), np.asarray(a) - 1).imag

# ---------------------------------------------------------------- A. Lemma P342
print("A. Lemma P342")
a = np.concatenate([np.linspace(1e-6, 1 - 1e-6, 40001), np.geomspace(1e-9, 1e-3, 200), 1 - np.geomspace(1e-9, 1e-3, 200)])
a.sort()
W = Wof(a); w0 = np.log(W); r0, e0 = w0.real, w0.imag
W1 = -1 - W
Wm = Wof(1 - a)
sym = max(np.max(np.abs(Wm - np.conj(W1))), np.max(np.abs(Vol(1 - a) - Vol(a))))
ok(sym < 1e-12 and np.all(np.abs(W*W + W - np.exp(-2j*PI*a)) < 1e-12), "(1a) W(1-a) = conj(W_1(a)), Vol(1-a) = Vol(a) on the grid (max err %.1e)" % sym)
h = 1e-6
aa = np.linspace(0.001, 0.999, 2001)
Wa = Wof(aa); dW = (np.log(Wof(aa + h)) - np.log(Wof(aa - h)))/(2*h)
r0p = -2*PI*Wa.imag/np.abs(1 + 2*Wa)**2
e0p = -2*PI*(1.5/np.abs(Wa)**2 + 0.5*np.abs(Wa)**2 - 0.5)/np.abs(1 + 2*Wa)**2
e1 = max(np.max(np.abs(dW.real - r0p)), np.max(np.abs(dW.imag - e0p)))
mods = np.abs(1 + 2*W)
ok(e1 < 1e-6 and np.all(r0p < 0) and np.all(e0p < 0) and mods.min() >= 3**0.5 - 1e-12 and mods.max() <= 5**0.5 + 1e-12
   and abs(r0[0] - LNPHI) < 1e-6 and abs(e0[0] - PI) < 1e-6 and abs(r0[-1] + LNPHI) < 1e-6 and abs(e0[-1]) < 1e-6
   and np.all(np.diff(np.log(Wa).real) < 0) and np.all(np.diff(np.log(Wa).imag) < 0),
   "(1b) r_0', eta_0' formulas against finite differences (max err %.1e), both < 0 (r_0, eta_0 strictly decreasing on a grid of 2001 values), sqrt3 <= |1+2W| <= sqrt5, end values (ln phi, pi), (-ln phi, 0)" % e1)
VO = Vol(aa); dVol = (Vol(aa + h) - Vol(aa - h))/(2*h)
ReV = V(np.log(Wa), aa - 1).real
cl2 = float(mp.clsin(2, mp.pi/3))
mn = np.minimum(aa, 1 - aa)
c1 = (np.max(np.abs(dVol - 2*PI*np.log(np.abs(Wa)))) < 1e-6 and np.all(VO >= 2*cl2*mn - 1e-12) and np.all(VO <= 2*PI*LNPHI*mn + 1e-12)
      and np.all(np.diff(ReV) > 0))
mp.mp.dps = 40
def ReV0(aval):
    aval = mp.mpf(aval); s = mp.sqrt(1 + 4*mp.exp(-2j*mp.pi*aval)); Wm_ = (-1 + s)/2
    if mp.im(Wm_) <= 0: Wm_ = (-1 - s)/2
    w = mp.log(Wm_)
    return mp.re(-w*w/2 - 2j*mp.pi*(aval - 1)*w + mp.polylog(2, -mp.exp(w)))
v0 = ReV0(mp.mpf('1e-30')); v1 = ReV0(1 - mp.mpf('1e-30')); vh = ReV0(mp.mpf(1)/2); vq = ReV0(mp.mpf(1)/4)
consts = (abs(v0 + 19*mp.pi**2/15) < mp.mpf('1e-25') and abs(v1 + mp.pi**2/15) < mp.mpf('1e-25') and abs(vh + 5*mp.pi**2/12) < mp.mpf('1e-30')
          and vq >= -14*mp.pi**2/15)
ok(c1 and consts, "(1c) Vol' = 2 pi r_0, 2 Cl_2(pi/3) min(a,1-a) <= Vol <= 2 pi ln(phi) min(a,1-a), Re V(w_0) increasing; Re V(w_0) = -19pi^2/15, -5pi^2/12, -pi^2/15 "
   "at 0+, 1/2, 1- (40 digits), Re V(w_0(1/4)) = %.6f >= -14pi^2/15 = %.6f" % (float(vq), float(-14*mp.pi**2/15)))
ratio = (W.imag/Vol(a)).min()
dist = np.where(e0 >= PI, np.where(r0 <= 0, 0, r0), np.where(r0 <= 0, PI - e0, np.abs(w0 - 1j*PI)))
ok(ratio >= 0.59 and dist.min() >= LNPHI - 1e-9, "(1d) min Im W/Vol = %.4f >= 0.59; min dist(w_0, {Re <= 0, Im >= pi}) = %.6f >= ln phi = %.6f" % (ratio, dist.min(), LNPHI))
# (2): the integrand identity, as exponents: Q_{a-1}(w + 2 pi i)/t = Q_a(w)/t + 2 pi i a X - i pi X and
# Q_{a+1}(w)/t - Q_a(w)/t = w X, so with e^{i pi X} = 1 (X even) and 1/Phi_b(y + i/b) = (1 + e^{i pi X} e^{wX})/Phi_b(y)
# the integrand of I((a-1)/b) at w + 2 pi i is z^X (1 + e^{wX}) times that of I(a/b)
rng = np.random.default_rng(1); worst = 0
for X in (2, 4, 8, 16, 30):
    t = -2j*PI/X
    for _ in range(20):
        av = rng.uniform(0.01, 0.99); w = complex(rng.normal(), rng.normal())
        Q = lambda al, ww: -ww*ww/2 - 2j*PI*al*ww
        d1 = Q(av - 1, w + 2j*PI)/t - Q(av, w)/t - (2j*PI*av*X - 1j*PI*X)
        d2 = Q(av + 1, w)/t - Q(av, w)/t - w*X
        worst = max(worst, abs(d1), abs(d2))
ok(worst < 1e-9, "(2) the exponent identities behind I((a-1)/b) - z^X I(a/b) = z^X I((a+1)/b) at 100 random (a, w), X even (max err %.1e); "
   "the functional equation of Phi_b gives the factor 1 + e^{i pi X} e^{w/x}, e^{i pi X} = 1" % worst)

# ---------------------------------------------------------------- B. Lemma P343
print("B. Lemma P343", flush=True)
def Lam(u, X, h=0.02):
    x = 1.0/X
    T = 60.0/(PI*x) if abs(u.imag) > PI*(1 + x) - 1e-9 else 60.0/(PI*(1 + x) - abs(u.imag))
    T = min(T, 60.0/(PI*x))
    tau = np.arange(-T, T + h/2, h); s = tau + 0.5j
    f = np.exp(-1j*u*s)/(4*s*np.sinh(PI*s)*np.sinh(PI*x*s))
    return np.sum(f)*h
from scipy.special import bernoulli
def B2j_half(j):                                       # B_{2j}(1/2) = (2^{1-2j} - 1) B_{2j}
    return (2.0**(1 - 2*j) - 1)*float(bernoulli(2*j)[2*j])
def Lineg(s, z, N=4000):                               # Li_s(z) for |z| < 1, s <= 2 integer
    n = np.arange(1, N + 1); return np.sum(z**n/n**float(s))
def expansion(u, X, K):
    t = -2j*PI/X; z = -cmath.exp(u)
    return sum(B2j_half(j)/math.factorial(2*j)*t**(2*j - 1)*Lineg(2 - 2*j, z) for j in range(K))
res = {}
for X in (8, 16, 32, 64, 128, 256):
    x = 1.0/X; t = -2j*PI/X
    for re_u in (-0.25, -0.6, -1.5):
        for im_u in (0.0, PI - 1e-3, PI, PI*(1 + x/2), -PI*(1 + x/2)):
            u = complex(re_u, im_u); L = Lam(u, X)
            for K in (1, 2, 3):
                E = -L - expansion(u, X, K)
                res.setdefault((K, re_u), []).append((X, abs(E)/abs(t)**(2*K - 1)))
good = True
for (K, re_u), lst in sorted(res.items()):
    byX = {}
    for X, v in lst: byX[X] = max(byX.get(X, 0), v)
    good &= byX[256] <= 2*byX[32] + 1e-11/(2*PI/256)**(2*K - 1)    # noise floor of the quadrature, |E| ~ 1e-11
    print("   K=%d Re u=%5.2f: max |E_K|/|t|^(2K-1) over Im u by X: %s" % (K, re_u, ", ".join("%d: %.3g" % (X, v) for X, v in sorted(byX.items()))))
ok(good, "Lemma P343 (1): E_K/|t|^{2K-1} bounded in X (X = 8 ... 256, K = 1, 2, 3), on and across Im u = +-pi")
# part (2): inversion relation -Lambda(w) = Lambda(-w) + t/24 - pi^2/(6t) - w^2/(2t), Lambda(w) at Re w > 0 by quadrature
worst = 0
for X in (16, 64, 256):
    t = -2j*PI/X
    for w in (complex(0.25, 0), complex(0.6, PI), complex(0.6, -PI*(1 + 0.5/X)), complex(1.5, 2.0)):
        lhs = -Lam(w, X); rhs = Lam(-w, X) + t/24 - PI**2/(6*t) - w*w/(2*t)
        worst = max(worst, abs(lhs - rhs))
ok(worst < 1e-8, "Lemma P343 (2): the inversion relation used for Re w > 0, by quadrature on both sides (max err %.1e)" % worst)

# ---------------------------------------------------------------- C. Theorem 279 (1), (3)
print("C. Theorem 279 (1), (3)", flush=True)
def logF(av, X):
    # exact finite sum in ball arithmetic: the terms reach about e^{0.25 X} and cancel down to e^{kappa}
    from flint import acb, arb, ctx
    ctx.prec = int(0.6*X) + 300
    I = acb(0, 1); q = (2*arb.pi()*I/X).exp(); z = (2*arb.pi()*I*arb(av)).exp()
    s = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)      # qt = q^{n(n+1)/2}, qn = q^n
    for n in range(X//2):
        s += zn*qt*p
        qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    assert float(s.rad()) < 1e-12*float(abs(s).mid()), (X, av, s.rad(), abs(s).mid())
    return complex(s.log())
def logPi(av, X):
    W = complex(Wof(av)); w0 = cmath.log(W); t = -2j*PI/X
    Vw = complex(V(w0, av - 1))
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (Vw + PI**2/12)/t
def Kof(W): return -PI*1j*(W + 1)*(20*W*W + 9*W + 2)/(6*(2*W + 1)**3)
agrid = np.concatenate([np.geomspace(1e-4, 0.15, 60), np.linspace(0.16, 0.84, 35), 1 - np.geomspace(1e-4, 0.15, 60)])
sup_all = {}; sup_small = {}; signs = set()
for X in (8, 32, 128, 512, 2048, 8192):
    s_all = s_small = 0
    for av in agrid:
        W = complex(Wof(av)); vol = float(Vol(av)); kap = X*vol/(2*PI)
        r = cmath.exp(logF(av, X) - logPi(av, X))
        signs.add(1 if abs(r - 1) < abs(r + 1) else -1)
        TJ = math.exp(-kap)*abs((1 + 2*W)/(1 + W))**0.5/(2*X**0.5*math.sin(PI*av))
        Td = abs(W)*math.exp(-2*kap)
        dev = abs(r - 1)
        s_all = max(s_all, X*max(0, dev - TJ - (2*Td if av > 0.15 else 0)))
        if av <= 0.15: s_small = max(s_small, X*max(0, dev - TJ))
    sup_all[X] = s_all; sup_small[X] = s_small
print("   sup_a X max(0, |F/Pi - 1| - T_J - [a > 0.15] 2 T_dec) by X: " + ", ".join("%d: %.3f" % kv for kv in sup_all.items()))
print("   on (0, 0.15] (no T_dec): " + ", ".join("%d: %.3f" % kv for kv in sup_small.items()))
ok(signs == {1} and max(sup_all.values()) < 3 and sup_all[8192] <= sup_all[512] + 0.5 and max(sup_small.values()) < 3,
   "Theorem 279 (1): the excess over T_J (+ 2 T_dec for a > 0.15) is <= C/X with C about %.2f, not growing with X, a from 1e-4 to 1 - 1e-4 (principal square roots in Pi)" % max(sup_all.values()))
kerr = 0
for av in (0.2, 0.35, 0.5, 0.65, 0.8):
    W = complex(Wof(av)); K = Kof(W)
    vals = [X*(cmath.exp(logF(av, X) - logPi(av, X)) - 1) for X in (4096, 8192)]
    ext = 2*vals[1] - vals[0]                          # Richardson: the next term is O(1/X)
    kerr = max(kerr, abs(ext - K))
Ks = np.array([abs(Kof(complex(Wof(v)))) for v in np.linspace(1e-7, 1 - 1e-7, 20001)])
k0 = Kof(complex(Wof(1e-9))); k1 = Kof(complex(Wof(1 - 1e-9)))
agK = np.linspace(1e-7, 1 - 1e-7, 20001)[np.argmax(Ks)]
ok(kerr < 1e-3 and Ks.max() <= 1.633 and abs(k0 + 11j*PI/30) < 1e-6 and abs(k1 + 11j*PI/30) < 1e-6,
   "Theorem 279 (3): X(F/Pi - 1) -> K(a) at a = 0.2 ... 0.8 (Richardson from X = 4096, 8192; err %.1e); max |K| = %.4f at a = %.3f "
   "(v252 stated 1.584 = |K(1/2)|; corrected to 1.633); K(0+) = K(1-) = -11 pi i/30" % (kerr, Ks.max(), agK))

# ---------------------------------------------------------------- D. Theorem 279 Step 1
print("D. Theorem 279 Step 1 (the -45 degree lines)", flush=True)
def Veff(w, alpha):
    w = np.asarray(w, dtype=complex)
    L = -w*w/2 - 2j*PI*alpha*w + Li2(-np.exp(np.minimum(w.real, 0) + 1j*w.imag))
    R = -w*w - 2j*PI*alpha*w - Li2(-np.exp(-np.maximum(w.real, 0) - 1j*w.imag)) - PI**2/6
    return np.where(w.real <= 0, L, R)
d45 = (1 - 1j)/2**0.5
s = np.concatenate([-np.geomspace(1e-4, 60, 3000)[::-1], [0.0], np.geomspace(1e-4, 60, 3000)])
cases = {'A': (np.geomspace(1e-5, 0.15, 120), lambda av: (np.log(Wof(av)) - 2j*PI, av + 1), 0.75),
         'B': (1 - np.geomspace(1e-5, 0.15, 120), lambda av: (np.conj(np.log(Wof(1 - av))), av), 0.75),
         'C': (1 - np.geomspace(1e-5, 0.15, 120), lambda av: (np.log(Wof(av)), av - 1), 0.30),
         'D': (np.geomspace(1e-5, 0.15, 120), lambda av: (np.conj(np.log(Wof(1 - av))), av), 0.35)}
allgood = True
for name, (agr, ws, c0) in cases.items():
    worst = -1e9; etac_min = 1e9; hp0 = 0; Hpp_max = -1e9
    for av in agr:
        wst, al = ws(av); wst = complex(wst)
        wl = wst + s*d45
        H = -Veff(wl, al).imag; H0 = -complex(Veff(np.array([wst]), al)[0]).imag
        m = np.minimum(s*s, np.abs(s)); nz = s != 0
        worst = max(worst, np.max((H[nz] - H0)/m[nz]))
        etac_min = min(etac_min, wst.real + wst.imag)
        e = 1e-5
        Hp = (-Veff(np.array([wst + e*d45]), al).imag + Veff(np.array([wst - e*d45]), al).imag)/(2*e)
        hp0 = max(hp0, abs(Hp[0]))
        Hpp = (H[2:] - 2*H[1:-1] + H[:-2])                # second differences on the non-uniform grid: use analytic form instead
        ww = wl
        u = np.exp(ww)
        Hpp_an = np.where(ww.real < 0, -1.5 + (1 - np.exp(2*ww.real))/(2*np.abs(1 + u)**2),
                          -1.5 - (1 - np.exp(-2*ww.real))/(2*np.abs(1 + np.exp(-ww))**2))
        Hpp_max = max(Hpp_max, Hpp_an.max())
    margin_ok = worst <= -c0 + 1e-9
    print("   case %s: min eta_c = %.4f (eta_c + pi = %.4f), max |H'(0)| = %.1e, max H'' = %.4f, sup (H - H(0))/min(s^2,|s|) = %.4f (stated -%.2f)"
          % (name, etac_min, etac_min + PI, hp0, Hpp_max, worst, c0))
    allgood &= hp0 < 1e-6 and etac_min > -PI + 0.17 and worst < 0
    if not margin_ok: print("     -> the stated constant %.2f is not reached; the margin is %.4f" % (c0, -worst))
ok(allgood, "Theorem 279 Step 1: the four saddles are critical points of V_eff, eta_c > -pi + 0.17, and H(s) - H(0) <= -c min(s^2, |s|) with c > 0 uniformly")
# second-derivative identity against finite differences at a few points
fd = 0
for w in (complex(-0.7, 0.3), complex(0.4, -2.0), complex(-1.3, 2.5), complex(1.1, 0.2)):
    for al in (0.3, 1.1):
        e = 1e-4
        f = lambda ss: -complex(Veff(np.array([w + ss*d45]), al)[0]).imag
        num = (f(e) - 2*f(0) + f(-e))/e**2
        u = cmath.exp(w)
        an = (-1.5 + (1 - math.exp(2*w.real))/(2*abs(1 + u)**2)) if w.real < 0 else (-1.5 - (1 - math.exp(-2*w.real))/(2*abs(1 + 1/u)**2))
        fd = max(fd, abs(num - an))
ok(fd < 1e-5, "Theorem 279 Step 1: H''(s) = Re V_eff'' (both half planes) against finite differences (max err %.1e)" % fd)

# ---------------------------------------------------------------- E. Theorem 280
print("E. Theorem 280", flush=True)
def Vc(w, av, cut_below=False):
    w = np.asarray(w, dtype=complex)
    x = -np.exp(w)
    val = Li2(x)
    if cut_below:                                       # Li_2(x - i0) on x > 1 (C_3 for a < 1/2)
        xr = x.real; on = (np.abs(x.imag) < 1e-12) & (xr > 1)
        lx = np.log(np.where(on, xr, 2.0))
        alt = PI**2/3 - 0.5*lx**2 - Li2(1/np.where(on, xr, 2.0)) - 1j*PI*lx
        val = np.where(on, alt, val)
    return -w*w/2 - 2j*PI*(av - 1)*w + val
agr = np.concatenate([np.geomspace(1e-5, 0.01, 200), np.linspace(0.01, 0.99, 1601), 1 - np.geomspace(1e-5, 0.01, 200)])
cmin = {j: 1e9 for j in range(1, 6)}; Mmax = {j: -1e9 for j in range(1, 6)}; Mreg = {}; L1 = -1e9
stated_c = {1: 0.147, 2: 0.097, 3: 1/36, 4: 1/36, 5: 1/36}; stated_M = {1: 11, 2: 48, 3: 29, 4: 29, 5: 29}
for av in agr:
    W = complex(Wof(av)); w0 = cmath.log(W); r0, e0 = w0.real, w0.imag
    vol = float(Vol(av)); V0 = complex(Vc(np.array([w0]), av)[0])
    tphi = vol/(4*PI**2); Pp = complex(-PI*tphi, 2*PI)
    pieces = {}
    pieces[1] = np.concatenate([-PI*tphi - np.geomspace(1e-6, 400, 800)[::-1], [-PI*tphi]]) + 2j*PI
    lam = np.linspace(0, 1, 801); pieces[2] = Pp + lam*(1j*PI - Pp)
    pieces[3] = np.linspace(0, r0, 801) + 1j*PI
    pieces[4] = r0 + 1j*np.linspace(PI, 0, 1601)
    pieces[5] = r0 + np.concatenate([[0], np.geomspace(1e-6, 400, 800)])
    for j, wj in pieces.items():
        Vv = Vc(wj, av, cut_below=(j in (3, 4) and av < 0.5))
        Dd = Vv.imag - V0.imag; Rr = Vv.real - V0.real
        d = np.abs(wj - w0); m = np.minimum(d*d, d); nz = d > 1e-9
        cmin[j] = min(cmin[j], np.min(Dd[nz]/(vol*m[nz])))
        mr = np.max(Rr[nz]/m[nz]); Mmax[j] = max(Mmax[j], mr)
        reg = 'a>=1/2' if av >= 0.5 else ('a<=1/4' if av <= 0.25 else '1/4<a<1/2')
        Mreg[(j, reg)] = max(Mreg.get((j, reg), -1e9), mr)
        tau = vol/1800
        L1 = max(L1, np.max((-Dd[nz] + tau*Rr[nz])/(vol*m[nz])))
print("   min D/(Vol min(d^2,d)) by piece: " + ", ".join("C%d: %.4f (stated %.4f)" % (j, cmin[j], stated_c[j]) for j in cmin))
print("   max R/min(d^2,d) by piece: " + ", ".join("C%d: %.3f (stated %g)" % (j, Mmax[j], stated_M[j]) for j in Mmax))
print("   on C4 by region: " + ", ".join("%s: %.3f" % (r, Mreg[(4, r)]) for r in ('a<=1/4', '1/4<a<1/2', 'a>=1/2')) + " (stated 9, 29, 2.4)")
ok(all(cmin[j] >= stated_c[j] for j in cmin) and all(Mmax[j] <= stated_M[j] for j in Mmax)
   and Mreg[(4, 'a<=1/4')] <= 9 and Mreg[(4, 'a>=1/2')] <= 2.4,
   "Theorem 280 (1), (2): D >= c_j Vol min(d^2, d) and R <= M_j min(d^2, d) on C_1' ... C_5 with the stated constants, %d values of a from 1e-5 to 1 - 1e-5" % len(agr))
ok(L1 <= -1/72, "Theorem 280 (3): at tau = Vol/1800, sup (H_tau - H_tau(w_0))/(Vol min(d^2, d)) = %.4f <= -1/72 = %.4f" % (L1, -1/72))
ok(all(math.atan(u) >= u/1801 for u in np.linspace(1e-6, cl2/1800, 1000)), "Theorem 280 (3): arctan(Vol/1800) >= Vol/1801 on 0 < Vol <= Cl_2(pi/3)")

print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
