"""Independent check of docs/addendum-v265.md (Claude Opus 5.5, 22 Dec 2026). Own code; nothing from kernel_angle.py.
Faddeev's function at complex b (Im x > 0) from its product formula, written here:
    Phi_b(w/(2 pi b)) = (-e^{i pi x} e^{w}; e^{2 pi i x})_inf / (-e^{-i pi/x} e^{w/x}; e^{-2 pi i/x})_inf,
which satisfies Phi_b(z - i b/2) = (1 + e^{2 pi b z}) Phi_b(z + i b/2) (tested below).
  1. The product formula: functional equations in both directions, |x| = 1/40, eps = 30 degrees.
  2. Theorem 298 at points not used in v265: case (a) at a = 0.03, eps = 40 (theta_s = 70) and a = 0.3, eps = 60
     (theta_s = 80); case (b) at a = 0.5, eps = 30 (theta_s = 50) and a = 0.9, eps = 55 (theta_s = 70); each on two
     admissible lines (they must agree), |x| = 1/40, 1/80, 1/160: D := (left side) - 1/(1 - 2z) against c_1 t as complex
     numbers, c_1 = -3z/(1 - 2z)^3.
  3. Corollary 133 on a finer grid than v265 (a step 0.002, eps step 0.25 degrees): r_k <= 0 where tan(eps) < a/gamma,
     with r_k := 2 pi |x| Re((V_a(w_1) + pi^2/12)/t), computed from the definition (no Vol needed).
  4. Corollary 133, the other side: r_k > 0 occurs for a < gamma tan(eps) (so the condition is not empty), and K = O(|x|):
     at a = 0.5, eps = 45 (both cases of Theorem 298 apply) the difference of the two kernel integrals is K and
     |K|/|x| stays bounded.
"""
import time, math, warnings
warnings.filterwarnings('ignore')
import time, cmath, numpy as np, mpmath as mp
T0 = time.time(); N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
PI = math.pi; G = math.log(2)/(2*PI)
def l1pe(lu):                       # log(1 + e^{lu}), stable
    return np.where(lu.real > 0, lu + np.log1p(np.exp(-lu)), np.log1p(np.exp(lu)))
def Lam(w, x):                      # log Phi_b(w/(2 pi b)), product formula, Im x > 0
    w = np.asarray(w, complex); lq = 2j*PI*x; lqt = -2j*PI/x          # logs of the nomes (q~ may underflow)
    K1 = int(40/(-lq.real)) + 5; K2 = int(40/(-lqt.real)) + 5
    num = sum(l1pe(w + 1j*PI*x + k*lq) for k in range(K1))
    den = sum(l1pe(w/x - 1j*PI/x + k*lqt) for k in range(K2))
    return num - den
# ---------------------------------------------------------------- 1
x = cmath.exp(1j*math.radians(30))/40; b = cmath.sqrt(x)
w = np.array([0.3 - 0.2j, -0.7 + 0.4j, 1.1 + 0.9j])
# z = w/(2 pi b); z -+ i b/2  <->  w -+ i pi x ;  z -+ i/(2b)  <->  w -+ i pi
e1 = np.max(np.abs(Lam(w - 1j*PI*x, x) - Lam(w + 1j*PI*x, x) - l1pe(w)))
e2 = np.max(np.abs(np.exp(Lam(w - 1j*PI, x) - Lam(w + 1j*PI, x))/(1 + np.exp(w/x)) - 1))
ok(e1 < 1e-9 and e2 < 1e-9, "1. product formula: both functional equations, |x| = 1/40, eps = 30 (%.1e, %.1e)" % (e1, e2))
# ---------------------------------------------------------------- 2
def kernel_term(a, x, theta, case, T=7.0):
    b = cmath.sqrt(x); t = -2j*PI*x; e = cmath.exp(-1j*math.radians(theta))
    h = abs(x)/12; tt = np.arange(-T, T + h/2, h); w = e*tt
    lg = -w*w/(2*t) + a*w/x - Lam(w, x) - cmath.log(2*PI*b)
    s = w/x
    if case == 'a': lg = lg + np.where(s.real > 0, -np.log1p(np.exp(-s)), s - np.log1p(np.exp(s)))      # sigma(s)
    else:           lg = lg - l1pe(s)                                                                    # 1/(1 + e^s)
    m = lg.real.max(); val = np.exp(m)*np.sum(np.exp(lg - m))*h*e
    if case == 'a': val = -val                        # J - I = - int f sigma
    P = 2**-0.5/b*cmath.exp(PI**2/(12*t) + t/6)
    return 1j*P*cmath.exp(-1j*PI*a)*val
cases = [('a', 0.03, 40, (30, 38)), ('a', 0.3, 60, (20, 24)), ('b', 0.5, 30, (20, 12)), ('b', 0.9, 55, (15, 10))]
print("   case  a     eps   |x|     two lines agree   |D - c_1 t|/|c_1 t|")
good = True
for case, a, eps, ths in cases:
    ts = math.degrees(math.atan(a/G))
    for th in ths:
        s_ = th + eps
        assert (case == 'a' and math.tan(math.radians(s_)) > a/G and s_ <= 85) or (case == 'b' and math.tan(math.radians(s_)) < a/G), (case, a, eps, th)
    rel = []
    for N in ((40, 80, 160, 320) if a < 0.1 else (40, 80, 160)):
        x = cmath.exp(1j*math.radians(eps))/N; z = cmath.exp(2j*PI*a); t = -2j*PI*x
        v1, v2 = (kernel_term(a, x, th, case) for th in ths)
        D = v1 - 1/(1 - 2*z); c1t = -3*z/(1 - 2*z)**3*t
        rel.append(abs(D - c1t)/abs(c1t))
        print("   (%s)  %.2f  %2d  1/%-4d  %.1e        %.4f" % (case, a, eps, N, abs(v1 - v2)/abs(v1), rel[-1]), flush=True)
        good &= abs(v1 - v2) < 1e-8*abs(v1)
    good &= rel[-1] < 0.7*rel[-2] < 0.49*rel[-3] and rel[-1] < 0.2
ok(good, "2. Theorem 298 (a) and (b) at four new points: two lines agree, and D = c_1 t (1 + O(|x|)) as complex numbers")
# ---------------------------------------------------------------- 3
from scipy.special import spence
def Wroots(a):
    s = np.sqrt(1 + 4*np.exp(-2j*PI*a)); W1 = (-1 + s)/2; W2 = (-1 - s)/2
    return np.where(W1.imag > 0, W1, W2), np.where(W1.imag > 0, W2, W1)     # W0 (Im > 0), W1 (Im < 0)
def rk(a, eps):
    _, W1 = Wroots(a); w1 = np.log(W1)
    V = -w1*w1/2 - 2j*PI*a*w1 + spence(1 + W1)          # Li_2(-e^{w1}) = Li_2(-W1) = spence(1 + W1)
    return ((V + PI**2/12)*1j*np.exp(-1j*eps)).real      # 2 pi |x| Re(./t), 1/t = i e^{-i eps}/(2 pi |x|)
A = np.arange(0.002, 1.0, 0.002); E = np.radians(np.arange(0.25, 60.001, 0.25))
AA, EE = np.meshgrid(A, E); R = rk(AA, EE); dom = np.tan(EE) < AA/G
ok(R[dom].max() < 0, "3. Corollary 133: r_k <= 0 on %d grid points with tan(eps) < a/gamma, eps <= 60 (max %.4f)" % (dom.sum(), R[dom].max()))
pos = (~dom) & (R > 0)
print("   r_k > 0 at %d grid points, all with a < gamma tan(eps): %s; smallest such eps %.2f degrees" % (pos.sum(), bool(np.all(AA[pos] < G*np.tan(EE[pos]))), np.degrees(EE[pos].min()) if pos.any() else -1))
# ---------------------------------------------------------------- 4
Ks = []
for N in (40, 80, 160):
    x = cmath.exp(1j*math.radians(45))/N      # both cases apply: (a) theta_s = 80 (theta = 35), (b) theta_s = 60 (theta = 15)
    for th_, cs_ in ((35, 'a'), (15, 'b')):
        s_ = math.radians(th_ + 45); assert (cs_ == 'a') == (math.tan(s_) > 0.5/G) and (math.tan(s_) < 1.5/G)
    Kv = kernel_term(0.5, x, 15, 'b') - kernel_term(0.5, x, 35, 'a')     # (J) - (J - I) = I, times i P e^{-pi i a}
    Ks.append(abs(Kv)*N)
print("   a = 0.5, eps = 45: |K|/|x| = %s" % ", ".join("%.2e" % k for k in Ks))
ok(pos.any() and np.all(AA[pos] < G*np.tan(EE[pos])) and max(Ks) < 10, "4. r_k > 0 occurs only where a < gamma tan(eps); K = O(|x|) where both cases apply (a = 0.5, eps = 45)")
print("%d of %d checks passed in %.0f s" % (N_OK, N_ALL, time.time() - T0))
