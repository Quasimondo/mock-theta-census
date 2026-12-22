"""Independent check of addendum v259 (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from lattice.py, and no
psi_star/v254/faddeev.py: the state integrals at real x use the independent Phi_b of psi_star/v258/phib_indep.py.
 1. Theorem 289 (0)-(3) at real x by quadrature, including I(1/b) and non-integer 1/x (x = 1, 0.61, 0.37, 1/7, 1/15).
 2. Theorem 290: I(m b + n/b)/I(0) for |m|, |n| <= 2 against lambda_{m,n} from the two recurrences (x = 0.37, 1/9).
 3. Lemma P352: the matrix of gamma acting on (g, h), from own evaluations of the Rogers-Ramanujan functions at
    tau_2 and tau_1 = gamma(tau_2), for three tau_2 in the upper half-plane.
 4. Corollary 123: the two relations without J from own series of psi_1, f_1, psi_0, f_0 and phi_0, phi_1, F_0, F_1
    at complex x. Also printed: the 'Watson relations' quoted in v259 section 5 (they fail).
 5. Corollary 122: the zeros of phi j_k - l_k for odd X <= 75 and the minimum 0.43, own mpmath recurrence; and
    Corollary 121 (3): c_X(1/X), c_X(0) against quadrature.
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
import numpy as np
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v258'))
from phib_indep import PhibFast
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; PHI = (1 + 5**0.5)/2

# ---- state integrals at real x = 1/X (X > 0 real), own Phi_b
_FC = {}
def Fb(X):
    if X not in _FC: _FC[X] = PhibFast(X**-0.5)
    return _FC[X]
def I_line(u, X, c, h=None):
    """I(u) = int e^{-i pi y^2 + 2 pi u y}/Phi_b(y) dy, in w = 2 pi b y: (1/(2 pi b)) int e^{(-w^2/2 - 2 pi i alpha w)/t}/Phi_b dw,
    alpha = u b; on the -45 degree line {Re w + Im w = c}"""
    b = X**-0.5; alpha = u*b; d = cmath.exp(-1j*PI/4)
    T = 12*math.sqrt(4*PI/X) + 6
    h = h or min(0.01, 0.2/math.sqrt(X))/2
    tt = np.arange(-T, T + h/2, h); w = c + d*tt
    lg = (-w*w/2 - 2j*PI*alpha*w)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b))
    m = lg.real.max(); val = np.exp(m)*np.sum(np.exp(lg - m))*h*d/(2*PI*b)
    return val, m - math.log(abs(val))
def I(u, X):
    cs = np.linspace(-2.9, 2.5, 28)
    loss = [I_line(u, X, c, h=min(0.02, 0.4/math.sqrt(X)))[1] for c in cs]
    return I_line(u, X, cs[int(np.argmin(loss))])
def I0_formula(x):
    return cmath.exp(-1j*PI/4)*cmath.exp(-1j*PI*(x + 1/x)/30)/(2*math.sin(PI/5))

# ---------------------------------------------------------------- 1
e1 = 0; loss1 = 0
print("   x        |I(0)/formula - 1|   I(1/b)    I(b)      I(b+1/b)   (relative errors of (1), (2), (3))")
for x in (1.0, 0.61, 0.37, 1/7, 1/15):
    X = 1/x; b = math.sqrt(x)
    i0, l0 = I(0.0, X); i1, l1 = I(1/b, X); ib, l2 = I(b, X); ibb, l3 = I(b + 1/b, X)
    f0 = I0_formula(x)
    r = [abs(i0/f0 - 1), abs(i1/(cmath.exp(-3j*PI/(5*x))/PHI*i0) - 1), abs(ib/(cmath.exp(-3j*PI*x/5)/PHI*i0) - 1),
         abs(ibb/(-cmath.exp(-3j*PI*(x + 1/x)/5)*i0) - 1)]
    e1 = max(e1, *r); loss1 = max(loss1, l0, l1, l2, l3)
    print("   %.4f   %.1e            %.1e   %.1e   %.1e   (max cancellation e^%.1f)" % (x, *r, max(l0, l1, l2, l3)))
ok(e1 < 1e-10, "1. Theorem 289 (0)-(3) at real x = 1, 0.61, 0.37, 1/7, 1/15 by quadrature with an independent Phi_b (max rel. err %.1e)" % e1)

# ---------------------------------------------------------------- 2
def lam_table(x, R=2):
    q = lambda s: cmath.exp(2j*PI*s*x); p = lambda s: cmath.exp(-1j*PI*s/x)
    L = {}
    row = {0: 1.0 + 0j, 1: q(-0.3)/PHI}; row1 = {0: p(0.6)/PHI, 1: -q(-0.3)*p(0.6)}
    for rr in (row, row1):
        for m in range(1, R + 1):          # forwards: l_{m+1} = q^{-1/2}(q^{-(m-1)-1/2} l_{m-1} - l_m)
            rr[m + 1] = q(-0.5)*(q(-(m - 1) - 0.5)*rr[m - 1] - rr[m])
        for m in range(0, -R - 1, -1):     # backwards: l_{m-1} = q^{m-1/2}(l_m + q^{1/2} l_{m+1})
            rr[m - 1] = q(m - 1 + 0.5)*(rr[m] + q(0.5)*rr[m + 1])
    for m in range(-R, R + 1):
        col = {0: row[m], 1: row1[m]}
        for n in range(1, R + 1):          # l_{n+1} = p(l_{n-1} p^{2(n-1)+1} ... ) from l_n = p^{-2n-1}(l_{n+1} + p^{-1} l_{n+2})
            col[n + 1] = p(-1)*(p(-(2*(n - 1) + 1))**-1*0 + 0) if False else (col[n - 1]*p(2*(n - 1) + 1) - col[n])*p(1)
        for n in range(0, -R - 1, -1):
            col[n - 1] = p(-2*(n - 1) - 1)*(col[n] + p(-1)*col[n + 1])
        for n in range(-R, R + 1): L[(m, n)] = col[n]
    return L
e2 = 0; worst2 = None; skipped = []; tested = 0
for x in (0.37, 1/9):
    X = 1/x; b = math.sqrt(x); L = lam_table(x); i0 = I(0.0, X)[0]
    for m in range(-2, 3):
        for n in range(-2, 3):
            if abs(m) + abs(n) > 3: continue
            v, loss = I(m*b + n/b, X)
            if loss > 25:                            # not computable to any accuracy by this quadrature
                skipped.append((round(x, 4), m, n, round(loss, 1))); continue
            err = abs(v/i0 - L[(m, n)])/abs(L[(m, n)]); tested += 1
            sc = err/(1e-13*math.exp(loss))          # error in units of the cancellation-limited accuracy
            if sc > e2: e2, worst2 = sc, (x, m, n, err, loss)
print("   worst lattice value: x = %.4f, (m, n) = (%d, %d), rel. err %.1e with cancellation e^%.1f" % worst2)
print("   not testable here (cancellation above e^25 on every line tried): %s" % skipped)
ok(e2 < 1, "2. Theorem 290: I(m b + n/b)/I(0) = lambda_{m,n}, |m| + |n| <= 3, x = 0.37, 1/9: %d values, each within 10^-13 e^{cancellation} (max ratio %.2f)" % (tested, e2))

# ---------------------------------------------------------------- 3
mp.mp.dps = 40
PHIm = (1 + mp.sqrt(5))/2
def GH(tau):
    qq = mp.exp(2j*mp.pi*tau); G = mp.mpc(0); H = mp.mpc(0); pr = mp.mpc(1)
    for n in range(0, 400):
        if n: pr *= (1 - qq**n)
        G += qq**(n*n)/pr; H += qq**(n*n + n)/pr
        if abs(qq**(n*n)) < mp.mpf(10)**-45: break
    return mp.exp(-2j*mp.pi*tau/60)*G, mp.exp(2j*mp.pi*11*tau/60)*H
s1 = mp.sin(mp.pi/5); s2 = mp.sin(2*mp.pi/5); c5 = 2/mp.sqrt(5); E = lambda t: mp.exp(2j*mp.pi*mp.mpf(t))
e3 = 0
for t2 in (mp.mpc(0.13, 0.9), mp.mpc(-0.4, 1.3), mp.mpc(0.31, 0.62)):
    t1 = (t2 - 1)/(2*t2 - 1)
    g2, h2 = GH(t2); g1, h1 = GH(t1)
    e3 = max(e3, abs(g1 - c5*(s1*g2 + s2*E(-mp.mpf(1)/10)*h2)), abs(h1 - c5*(s2*E(mp.mpf(1)/10)*g2 - s1*h2)))
    # the S-transformation itself (M), at tau = t2
    gS, hS = GH(-1/t2)
    e3 = max(e3, abs(gS - c5*(s2*g2 + s1*h2)), abs(hS - c5*(s1*g2 - s2*h2)))
ok(e3 < 1e-30, "3. Lemma P352 (the matrix of gamma) and (M) from own Rogers-Ramanujan series at three points (max err %.1e)" % float(e3))

# ---------------------------------------------------------------- 4
def series(x, N=200):
    q = mp.exp(2j*mp.pi*x); p = mp.exp(-1j*mp.pi/x); out = {}
    def poch(a, Q, n):
        r = mp.mpc(1)
        for i in range(n): r *= 1 - a*Q**i
        return r
    out['psi0'] = sum(q**((n + 1)*(n + 2)//2)*poch(-q, q, n) for n in range(N))
    out['psi1'] = sum(q**(n*(n + 1)//2)*poch(-q, q, n) for n in range(N))
    out['f0'] = sum(q**(n*n)/poch(-q, q, n) for n in range(N))
    out['f1'] = sum(q**(n*n + n)/poch(-q, q, n) for n in range(N))
    mp_ = -p
    out['phi0'] = sum(mp_**(n*n)*poch(-mp_, mp_**2, n) for n in range(N))
    out['phi1'] = sum(mp_**((n + 1)**2)*poch(-mp_, mp_**2, n) for n in range(N))
    out['F0'] = sum(p**(2*n*n)/poch(p, p**2, n) for n in range(N))
    out['F1'] = sum(p**(2*n*n + 2*n)/poch(p, p**2, n + 1) for n in range(N))
    out['th4'] = 1 + 2*sum((-1)**n*q**(n*n) for n in range(1, N))
    G = sum(q**(n*n)/poch(q, q, n) for n in range(N)); H = sum(q**(n*n + n)/poch(q, q, n) for n in range(N))
    out['G'], out['H'] = G, H
    return out, q, p
e4 = 0; e4w = 0
for x in (mp.mpc('0.21', '0.55'), mp.mpc('-0.33', '0.8'), mp.mpc('0.05', '0.4')):
    S, q, p = series(x); t = -2j*mp.pi*x; b = mp.sqrt(x)
    P = 2**mp.mpf(-0.5)*mp.exp(mp.pi**2/(12*t) + t/6)/b
    I0 = mp.exp(-1j*mp.pi/4)*mp.exp(-1j*mp.pi*(x + 1/x)/30)/(2*mp.sin(mp.pi/5))
    Ib = mp.exp(-3j*mp.pi*x/5)/PHIm*I0
    lhs1 = S['psi1'] + S['f1']/2
    rhs1 = 1j*P*I0*(S['phi0'] - 1 + S['F0'] + (mp.exp(2j*mp.pi/(5*x))*S['phi1'] - mp.exp(-3j*mp.pi/(5*x))*S['F1'])/PHIm)
    lhs2 = (S['psi0'] + S['f0']/2)/mp.sqrt(q)
    rhs2 = 1j*P*Ib*(S['phi0'] - 1 + S['F0'] - PHIm*(mp.exp(2j*mp.pi/(5*x))*S['phi1'] - mp.exp(-3j*mp.pi/(5*x))*S['F1']))
    e4 = max(e4, abs(lhs1/rhs1 - 1), abs(lhs2/rhs2 - 1))
    e4w = max(e4w, abs(S['f1'] + 2*S['psi1'] - S['th4']*S['H']), abs(S['f0'] + 2*S['psi0'] - S['th4']*S['G']))
qr = mp.mpf('0.3'); Sr, _, _ = series(mp.log(qr)/(2j*mp.pi))
wat = (abs(Sr['f0'] + 2*Sr['psi0'] - Sr['th4']*Sr['G']), abs(Sr['f1'] + 2*Sr['psi1'] - Sr['th4']*Sr['H']))
print("   v259 section 5 quotes f_1 + 2 psi_1 = theta_4 H and f_0 + 2 psi_0 = theta_4 G (not used in any proof): at q = 0.3 the differences are %.4f and %.4f, so these are false as stated" % (float(wat[0]), float(wat[1])))
ok(e4 < 1e-25, "4. Corollary 123: the two relations without J from own series at three complex x (max rel. err %.1e)" % float(e4))

# ---------------------------------------------------------------- 5
mp.mp.dps = 34
minratio = 10; zeros = []; maxzero = 0
for X in range(3, 77, 2):
    zh = mp.exp(1j*mp.pi/X); phi = (1 + mp.sqrt(5))/2
    j = [mp.mpc(1), mp.exp(-3j*mp.pi/(5*X))/phi]; l = [mp.exp(-3j*mp.pi*X/5)/phi, -mp.exp(-3j*mp.pi*(X + mp.mpf(1)/X)/5)]
    for m in range(0, X):
        for y in (j, l):
            y.append((y[m]*zh**(-2*m - 1) - y[m + 1])/zh)
    for k in range(X):
        v = abs(phi*j[k] - l[k]); nrm = phi*abs(j[k]) + abs(l[k])
        if v < mp.mpf(10)**-25*nrm: zeros.append((X, k)); maxzero = max(maxzero, float(v/nrm))
        else: minratio = min(minratio, float(v/nrm))
exp_zeros = [(X, 1) for X in range(5, 77, 10)]
print("   zeros (X, k): %s; min |phi j - l|/(phi|j| + |l|) elsewhere: %.4f" % (zeros, minratio))
e5 = 0
for X in (7, 9, 15, 25):
    x = 1/X; b = math.sqrt(x); i0 = I(0.0, X)[0]
    cq1 = PHI*I(b, X)[0] - I(b + 1/b, X)[0]; cq0 = PHI*i0 - I(1/b, X)[0]
    cf1 = (1 + cmath.exp(-3j*PI*X/5))*cmath.exp(-3j*PI/(5*X))*i0; cf0 = (PHI - cmath.exp(-3j*PI*X/5)/PHI)*i0
    e5 = max(e5, abs(cq1 - cf1)/abs(i0), abs(cq0 - cf0)/abs(i0))
ok(zeros == exp_zeros and minratio > 0.43 and e5 < 1e-10, "5. Corollary 122: zeros exactly at k = 1, 5 | X for odd X <= 75, minimum ratio %.4f elsewhere; Corollary 121 (3) against quadrature, X = 7, 9, 15, 25 (%.1e)" % (minratio, e5))
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
