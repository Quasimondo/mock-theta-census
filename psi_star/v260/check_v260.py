"""Independent check of addendum v260 (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from fixed_numerator.py.
Faddeev's function is psi_star/v258/phib_indep.py (also Opus's; fixed_numerator.py imports it too), but the
quadrature, the contours and J are written here.
 1. Lemma P353 off the radial path: tau with |Im tau| = K|tau|^2, K = 3 (the radial path has K = x_0/pi < 1/3), and K = 0,
    h = 3, 5, 7, 9, 11, |tau| down to 1e-5: max_{n >= (h+1)/2} |(p; p^2)_n|/|tau| (levels off only below |tau| ~ 1e-4 for
    h >= 7) and max_{|T| = e^{Re tau}} |W - W_[h]|/|tau|^{1/2}.
 2. Theorem 291 by quadrature of I((a-1)/b), I(a/b) (lines of least cancellation) and J(a/b) (the -45 degree line
    through 0, the only lines allowed for J), against the finite sum F_k(z): eight cases, h = 3, 5, 7, 9, a > 1/2 included.
 3. Theorem 292 with the complex first correction: (k/h)(F_k/(W_[h] Pi) - 1) -> K(a) of v252 Theorem 279 (3),
    h = 3 and 9, a = 0.3, 0.62 (F_k in ball arithmetic).
 4. Corollary 124 (3): min |W_[3]| over the circle and both primitive cube roots = sqrt3 - 1.
"""
import sys, os, time, math, cmath, warnings
warnings.filterwarnings("ignore")
import numpy as np
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v258'))
from phib_indep import PhibFast
from flint import acb, arb, ctx
from scipy.special import spence
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi
def Wh(T, p, h):
    s = 0; pr = 1
    for n in range((h - 1)//2 + 1):
        if n: pr *= 1 - p**(2*n - 1)
        s += (-T)**n*p**(n*(n + 1))*pr
    return s

# ---------------------------------------------------------------- 1
mp.mp.dps = 30
def p353(h, tabs, K, nT=24):
    """max_{n >= (h+1)/2} |(p;p^2)_n|/|tau| and max_{|T| = e^{Re tau}} |W - W_[h]|/|tau|^{1/2} (numpy, in logs)"""
    p0 = cmath.exp(-2j*PI*((h + 1)//2)/h)              # a primitive h-th root (k/2 = (h+1)/2 is prime to h)
    tau = tabs*cmath.exp(-1j*math.asin(K*tabs)); N = int(40/tau.real); n = np.arange(N)
    f = 1 - p0**(2*n + 1)*np.exp(-(2*n + 1)*tau)
    L = np.concatenate([[0], np.cumsum(np.log(f))])    # log (p;p^2)_n, n = 0 .. N
    n0 = (h + 1)//2; m1 = np.exp(L[n0:].real).max()/tabs
    nn = np.arange(N + 1); lp = math.log(abs(p0))*0 + 1j*cmath.phase(p0) - tau   # log p
    md = 0
    for th in np.linspace(0, 2*PI, nT, endpoint=False):
        lT = tau.real + 1j*th
        lt = nn*(lT + 1j*PI) + nn*(nn + 1)*lp + L     # log of (-T)^n p^{n(n+1)} (p;p^2)_n
        md = max(md, abs(np.exp(lt[n0:]).sum()))
    return m1, md/math.sqrt(tabs)
print("   h   K    max|(p;p^2)_n|/|tau| at |tau| = 1e-3, 1e-4, 1e-5      max|W - W_[h]|/|tau|^{1/2}")
r1 = {}
for h in (3, 5, 7, 9, 11):
    for K in (0, 3):
        v = [p353(h, t, K) for t in (1e-3, 1e-4, 1e-5)]
        r1[(h, K)] = v
        print("   %2d  %d    %8.1f %8.1f %8.1f                  %.3f %.3f %.3f" % (h, K, v[0][0], v[1][0], v[2][0], v[0][1], v[1][1], v[2][1]))
ok(all(abs(r1[k][2][0]/r1[k][1][0] - 1) < 0.02 and r1[k][2][1] <= r1[k][1][1]*1.01 for k in r1),
   "1. Lemma P353 off the radial path (K = 3) and on it (K = 0): |(p;p^2)_n|/|tau| levels off (within 2% from 1e-4 to 1e-5) and |W - W_[h]|/|tau|^{1/2} does not grow, h = 3, ..., 11")

# ---------------------------------------------------------------- 2
_FC = {}
def Fb(X):
    if X not in _FC: _FC[X] = PhibFast(X**-0.5)
    return _FC[X]
def line(alpha, X, c, kernel=False, h=None):
    b = X**-0.5; d = cmath.exp(-1j*PI/4); T = 12*math.sqrt(4*PI/X) + 6
    h = h or min(0.01, 0.2/math.sqrt(X))/2
    tt = np.arange(-T, T + h/2, h); w = c + d*tt
    lg = (-w*w/2 - 2j*PI*alpha*w)*(1j*X/(2*PI)) - Fb(X).log(w/(2*PI*b))
    if kernel:
        s = X*w; lg = lg - np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))
    m = lg.real.max(); val = np.exp(m)*np.sum(np.exp(lg - m))*h*d/(2*PI*b)
    return val, m - math.log(abs(val))
def I(alpha, X):
    cs = np.linspace(-2.9, 2.5, 28)
    loss = [line(alpha, X, c, h=min(0.02, 0.4/math.sqrt(X)))[1] for c in cs]
    return line(alpha, X, cs[int(np.argmin(loss))])
def Fk(a, h, k, prec=None):
    ctx.prec = prec or (2*k + 200)
    Ii = acb(0, 1); q = (2*arb.pi()*Ii*arb(h)/k).exp(); z = (2*arb.pi()*Ii*arb(a)).exp()
    tot = acb(0); p = acb(1); zn = acb(1); qt = acb(1); qn = acb(1)
    for n in range(k//2):
        tot += zn*qt*p; qn *= q; p *= 1 + qn; zn *= z; qt *= qn
    return complex(tot)
e2 = 0; loss2 = 0
for h, k, a in ((3, 8, 0.3), (3, 10, 0.62), (5, 12, 0.41), (5, 16, 0.77), (7, 16, 0.2), (7, 18, 0.55), (9, 20, 0.35), (9, 22, 0.86)):
    x0 = h/k; X = k/h; b = math.sqrt(x0); t = -2j*PI*x0
    P = 2**-0.5/b*cmath.exp(PI**2/(12*t) + t/6)
    p0 = cmath.exp(-1j*PI*k/h); T0_ = cmath.exp(1j*PI*(2*a - 1)*k/h)
    Im, l1 = I(a - 1, X); I0, l2 = I(a, X); J, l3 = line(a, X, 0.0, kernel=True)
    rhs = 1j*P*cmath.exp(-1j*PI*a)*(J - Im*Wh(T0_, p0, h) + p0*T0_*I0*Wh(p0**2*T0_, p0, h))
    lhs = Fk(a, h, k)
    e2 = max(e2, abs(lhs - rhs)/max(1.0, abs(lhs))); loss2 = max(loss2, l1, l2, l3)
ok(e2 < 1e-9, "2. Theorem 291: eight cases, h = 3, 5, 7, 9, k <= 22, a up to 0.86 (max rel. err %.1e, max cancellation e^%.1f)" % (e2, loss2))

# ---------------------------------------------------------------- 3
def Wof(a):
    s = cmath.sqrt(1 + 4*cmath.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return W1 if W1.imag > 0 else W2
def logPi(a, x):
    W = Wof(a); w0 = cmath.log(W); t = -2j*PI*x
    V = -w0*w0/2 - 2j*PI*(a - 1)*w0 + complex(spence(1 + cmath.exp(w0)))
    return cmath.log(1 + W) + 0.5*cmath.log(W) + 0.5*cmath.log(PI/(t*(1 + 2*W))) + (V + PI**2/12)/t
def Kc(a):
    W = Wof(a); return -PI*1j*(W + 1)*(20*W*W + 9*W + 2)/(6*(2*W + 1)**3)
print("   h    a     (k/h)(F_k/(W_[h] Pi) - 1) at the largest k, and its distance to K(a), for growing k")
r3 = []
for h in (3, 9):
    for a in (0.3, 0.62):
        ds = []
        for k in ([202, 404, 808] if h == 3 else [200, 400, 800]):
            if math.gcd(h, k) != 1 or k % 2: k += 2
            p0 = cmath.exp(-1j*PI*k/h); T0_ = cmath.exp(1j*PI*(2*a - 1)*k/h); x0 = h/k
            v = (k/h)*(Fk(a, h, k)/(Wh(T0_, p0, h)*cmath.exp(logPi(a, x0))) - 1)
            ds.append(abs(v - Kc(a)))
        r3.append(ds)
        print("   %d   %.2f   %.5f%+.5fi  K = %.5f%+.5fi   |.-K| = %s" % (h, a, v.real, v.imag, Kc(a).real, Kc(a).imag, ", ".join("%.2e" % d for d in ds)))
ok(all(d[2] < 0.6*d[0] and d[2] < 0.05 for d in r3), "3. Theorem 292: the first correction is K(a)(h/k) as a complex number, for h = 3 and 9 (distance falling with k)")

# ---------------------------------------------------------------- 4
m4 = min(abs(Wh(cmath.exp(1j*th), cmath.exp(2j*PI*j/3), 3)) for th in np.linspace(0, 2*PI, 20001) for j in (1, 2))
ok(abs(m4 - (3**0.5 - 1)) < 1e-7, "4. Corollary 124 (3): min |W_[3]| on the circle = %.8f = sqrt3 - 1" % m4)
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
