"""Independent check of addendum v290 (Claude Opus 5.5, 27 Dec 2026).

Own code; nothing imported from psi_star/v290/verify_borel_exact.py.
The integrands of I_+, I_- are evaluated through the product form of the strip factor
(the remark after Lemma P412):  (1 - z)^{-1/2} e^{Li2(z)/(2 tau)} B_theta = (z0~; p^2)_inf / (z; Q)_inf,
and for Re tau < 0 through the same products with (x; q)_inf := 1/(x/q; 1/q)_inf (|q| > 1).
That this is the continuation is TESTED (Cauchy's formula on circles that cross i R_+), not assumed.
beta_j come from my own recipe_ball (psi_star/v214/check_v214.py).  numpy double precision.
"""
import os, time
import numpy as np

T0 = time.time()
ok_all = True
here = os.path.dirname(os.path.abspath(__file__))


def report(name, ok, info=""):
    global ok_all
    ok_all &= bool(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {info}", flush=True)


V = 1.0149416064096536
deg = np.pi / 180


def qpoch_inf(x, q, tol=1e-18, kmax=200000):
    """(x; q)_inf for |q| < 1, or 1/(x/q; 1/q)_inf for |q| > 1; x may be an array."""
    x = np.asarray(x, dtype=complex)
    if abs(q) > 1:
        return 1.0 / qpoch_inf(x / q, 1 / q, tol, kmax)
    r = np.ones_like(x); t = x.copy(); k = 0
    while k < kmax:
        r = r * (1 - t)
        t = t * q; k += 1
        if np.max(np.abs(t)) < tol:
            break
    return r


def sqrt_tau(tau):       # branch with arg tau in (-pi/2, 3pi/2)
    ph = np.angle(tau)
    if ph < -np.pi / 2: ph += 2 * np.pi
    return np.sqrt(abs(tau)) * np.exp(0.5j * ph)


def c0(tau):
    return 1 / (np.sqrt(2 * np.pi) * sqrt_tau(tau)) * np.exp(tau / 8)


def log_qpoch_inf(logx, q, tol=1e-18, kmax=400000):
    """log (x; q)_inf from log x (array): |q| < 1 directly, |q| > 1 as -log (x/q; 1/q)_inf."""
    logx = np.asarray(logx, dtype=complex)
    lq = np.log(q + 0j)
    if abs(q) > 1:
        return -log_qpoch_inf(logx - lq, 1 / q, tol, kmax)
    r = np.zeros_like(logx); lt = logx.copy(); k = 0
    while k < kmax:
        t = np.exp(lt)
        r = r + np.log(1 - t)
        lt = lt + lq; k += 1
        if np.max(lt.real) < np.log(tol):
            break
    return r


def logRfac(uh, tau):
    Q = np.exp(-2 * tau); p = np.exp(-np.pi ** 2 / tau)
    return log_qpoch_inf(-np.pi * uh / tau, p * p) - log_qpoch_inf(1j * uh, Q)


def Rfac(uh, tau):
    return np.exp(logRfac(uh, tau))


def Theta(phi):
    return max(0.0, phi - np.pi / 2), min(np.pi, (phi + np.pi / 2) / 2)


def I_pm(tau, sign, theta=None, L=None, n=4001):
    phi = np.angle(tau)
    if phi < -np.pi / 2: phi += 2 * np.pi
    a, b = Theta(phi)
    if theta is None:   # steepest-descent direction at the saddle, clipped into Theta(phi) (avoids cancellation in double precision)
        th0 = (phi - sign * np.pi / 6) / 2
        theta = min(max(th0, a + 0.05 * (b - a)), b - 0.05 * (b - a))
    assert a < theta < b, (phi / deg, theta / deg, a / deg, b / deg)
    d = np.exp(1j * theta)
    if L is None:
        cc = np.cos(2 * theta - phi)
        L = np.sqrt(2 * 40 * abs(tau) / (0.25 * cc)) + 1
    lam = np.linspace(-L, L, n)
    if sign > 0:
        uh = np.pi / 3 + lam * d; u = uh - np.pi / 2
        f = np.exp(1j * u / 2 + logRfac(uh, tau) - u ** 2 / (2 * tau))
        pref = c0(tau)
    else:
        uh = 5 * np.pi / 3 + lam * d; u = uh - np.pi / 2
        f = np.exp(1j * u / 2 + logRfac(uh, tau) + (-u ** 2 / 2 + np.pi * uh - np.pi ** 2) / tau)
        pref = -1j * c0(tau)
    h = lam[1] - lam[0]
    return pref * d * h * (np.sum(f) - 0.5 * (f[0] + f[-1]))


# ---------- K_+, K_- from the q-series ----------
def Gser(s, q, M=4000):
    tot = 0; term_den = 1 + 0j
    for m in range(M):
        if m > 0: term_den *= (1 - q ** (2 * m))
        t = s ** m * q ** (m * (m + 1) / 2) / term_den
        tot += t
        if m > 20 and abs(t) < 1e-22 * max(1, abs(tot)): break
    return tot


def parts(s, p, M=200):
    e = o = 0; den = 1 + 0j
    for n in range(M):
        if n > 0: den *= (1 - p ** (2 * n))
        t = s ** n * p ** (n * (n + 1) / 2) / den
        if n % 2 == 0: e += t
        else: o += t
        if n > 4 and abs(t) < 1e-30: break
    return e, o


def Kpm(tau):
    q = np.exp(-tau); p = np.exp(-np.pi ** 2 / tau)
    e1, o1 = parts(1j, p); e2, o2 = parts(1j * p, p)
    Gi, Gm = Gser(1j, q), Gser(-1j, q)
    return e2 * Gi + o2 * Gm, o1 * Gi + e1 * Gm, (e1, o1, e2, o2, Gi, Gm)


# 1. Lemma P412 (3), (4) on Re tau > 0
e = []
for tau in (0.35 * np.exp(45j * deg), 0.4 * np.exp(75j * deg), 0.3 * np.exp(-30j * deg), 0.5 * np.exp(10j * deg)):
    Kp, Km, (e1, o1, e2, o2, Gi, Gm) = Kpm(tau)
    Ip, Im_ = I_pm(tau, +1), I_pm(tau, -1)
    e.append(abs(Im_ / Km - 1))
    if np.angle(tau) > 0: e.append(abs(Ip / (Kp + 1j * Km) - 1))
report("P412 (3): I_- = K_-, I_+ = K_+ + iK_- on Re tau > 0 (I from the product integrand, K from G(+-i;q), e_j, o_j)", max(e) < 1e-9,
       f"max rel err {max(e):.1e}")
e = []
for tau in (0.35 * np.exp(45j * deg), 0.3 * np.exp(-60j * deg)):
    Kp, Km, (e1, o1, e2, o2, Gi, Gm) = Kpm(tau)
    J1 = e1 * Gi - o1 * Gm; Jm1 = -o2 * Gi + e2 * Gm
    Kpb, Kmb, _ = Kpm(np.conj(tau))
    e += [abs(e1 * e2 - o1 * o2 - 1), abs(J1 - np.conj(Kmb)), abs(Jm1 - np.conj(Kpb)),
          abs(Kp - ((e2 ** 2 + o2 ** 2) * J1 + (e2 * o1 + o2 * e1) * Jm1)), abs(Km - ((o1 * e2 + e1 * o2) * J1 + (o1 ** 2 + e1 ** 2) * Jm1))]
report("P412 (4): e1e2 - o1o2 = 1, J_1 = conj K_-(conj tau), J_-1 = conj K_+(conj tau), and both matrix formulas", max(e) < 1e-10,
       f"max err {max(e):.1e}")

# 2. independence of theta at points with Re tau < 0
e = []
for tau, th in ((0.4 * np.exp(150j * deg), (70, 110)), (0.4 * np.exp(200j * deg), (115, 140)), (0.35 * np.exp(255j * deg), (170, 168.5)),
                (0.4 * np.exp(120j * deg), (35, 100))):
    for sgn in (+1, -1):
        v = [I_pm(tau, sgn, theta=t * deg) for t in th]
        e.append(abs(v[0] / v[1] - 1))
report("P412 (3): I_+, I_- independent of theta in Theta(phi) at arg tau = 120, 150, 200, 255 deg (Re tau < 0)", max(e) < 1e-9,
       f"max rel err {max(e):.1e}")

# 3. holomorphy across i R_+ (the continuation is the product form): Cauchy's formula on circles crossing the axis
e = []
for (c, r) in ((0.55j, 0.25), (0.45 * np.exp(100j * deg), 0.2)):
    N = 96
    angs = (np.arange(N) + 0.5) * 2 * np.pi / N
    pts = c + r * np.exp(1j * angs)
    for sgn in (+1, -1):
        vals = np.array([I_pm(t, sgn) for t in pts])
        for t1 in (c + 0.4 * r, c - 0.4 * r):     # one point on each side of the axis
            cauchy = np.mean(vals * (pts - c) / (pts - t1))
            e.append(abs(cauchy / I_pm(t1, sgn) - 1))
report("P412 (3): Cauchy's formula on two circles crossing i R_+ reproduces I_+-, I_- on both sides (holomorphic continuation)", max(e) < 1e-7,
       f"max rel err {max(e):.1e}")

# 4. beta_j from my recipe_ball
import flint
from flint import arb, acb
src = open(os.path.join(here, '..', 'v214', 'check_v214.py')).read()
cut = src.index("t = time.time(); al = recipe_ball")
ns = {}
exec(compile(src[:cut], 'check_v214_head', 'exec'), ns)
flint.ctx.prec = 200
JM = 30
be = ns['recipe_ball'](acb(arb(-1) / 2, -arb(3).sqrt() / 2), JM)
beta = np.array([complex(float(b.real.mid()), float(b.imag.mid())) for b in be])
report("beta_0 = 1, beta_1 = -17 sqrt3/216 i (from my recipe)", abs(beta[0] - 1) < 1e-14 and abs(beta[1] + 17 * np.sqrt(3) / 216 * 1j) < 1e-14,
       f"beta_1 = {beta[1]:.12f}")


def asym_rem(tau, sgn, J):
    I = I_pm(tau, sgn, n=8001)
    lead = np.sqrt(2 / np.sqrt(3)) * np.exp(sgn * 1j * V / (2 * tau))
    co = beta if sgn > 0 else np.conj(beta)
    S = sum(co[j] * tau ** j for j in range(J))
    return abs(I / lead - S), abs(co[J] * tau ** J)


# Lemma P413 (2), P414: the expansions in the certified ranges, including Re tau < 0.
# Allowed: 3 x next term, plus for I_+ the term iK_- inside it (relative size e^{-V sin(phi)/|tau|}), plus 1e-12 (double precision).
rows = []; ok = True
for sgn, phis in ((-1, ((-80, 0.03), (0, 0.07), (89, 0.07), (180, 0.07), (230, 0.07), (260, 0.03))),
                  (+1, ((10, 0.015), (10, 0.008), (89, 0.07), (170, 0.07), (200, 0.07), (230, 0.07)))):
    for ph, rad in phis:
        tau = rad * np.exp(1j * ph * deg)
        ex = np.exp(-V * np.sin(ph * deg) / rad) if sgn > 0 else 0.0
        out = []
        for J in (3, 5, 7):
            rem, nxt = asym_rem(tau, sgn, J)
            out.append(rem / nxt)
            ok &= rem <= 3 * nxt + 2 * ex + 1e-12
        rows.append(f"{'+' if sgn > 0 else '-'}{ph}/{rad}: " + " ".join(f"{x:.2f}" for x in out))
report("P413 / P414: I_+- / ((2/sqrt3)^{1/2} e^{+-iV/2tau}) minus sum_{j<J} beta_j tau^j (conj for I_-) is at most 3 x the next term (+ the iK_- part of I_+ near arg 0, + double-precision floor); ratios rem/next for J = 3, 5, 7",
       ok, "; ".join(rows))

# Theorem 339: Borel radius of S_+ at most V; growth of beta_j
rat = [abs(beta[j + 1] / beta[j]) / (j + 1) for j in range(15, JM - 1)]
print(f"   |beta_(j+1)/beta_j|/(j+1), j = 15..{JM-2}: " + " ".join(f"{x:.4f}" for x in rat[::3]), f"  (1/V = {1/V:.4f})")
report("T339: |beta_{j+1}/beta_j| / (j+1) -> about 1/V, consistent with Borel radius V (R_conv <= V)", abs(rat[-1] * V - 1) < 0.1, f"last ratio * V = {rat[-1]*V:.4f}")

# Stokes jump on the imaginary axis: K_+ (continued) - (K_+ + iK_-) = -iK_-, both sides from the integrals
tau = 0.12 * np.exp(1j * 89.5 * deg)
Ip, Im_ = I_pm(tau, +1), I_pm(tau, -1)
report("T339: near tau = iy (arg 89.5 deg) the two lateral functions differ by i K_- = i I_- (here |I_-/I_+| = e^{-V/y} scale)",
       abs(abs(Im_ / Ip) - np.exp(-V / 0.12)) / np.exp(-V / 0.12) < 0.05, f"|I_-/I_+| = {abs(Im_/Ip):.3e}, e^(-V/y) = {np.exp(-V/0.12):.3e}")


# ---------- Lemma P414: the descent patches, sampled densely (not a certificate; the author's Arb run is the certificate) ----------
from scipy.special import spence
def Li2(w): return spence(1 - w)
def Phi(u):
    uh = u + np.pi / 2
    w = np.exp(1j * uh)
    up = -u ** 2 / 2 + 0.5 * Li2(w)
    dn = -uh ** 2 / 4 + np.pi ** 2 / 24 - 0.5 * Li2(np.exp(-1j * uh))
    return np.where(uh.imag >= 0, up, dn)
def F(u, sg):
    return Phi(u) if sg > 0 else Phi(u) + np.pi * (u + np.pi / 2) - np.pi ** 2
print("   saddle values: F_+(u_+) =", np.round(F(np.array([-np.pi / 6 + 0j]), 1)[0], 12), " F_-(u_-) =", np.round(F(np.array([7 * np.pi / 6 + 0j]), -1)[0], 12), " iV/2 =", round(V / 2, 12))
T1 = [(0.5, -88, -84, .01, 517), (1.5, -84, -76, .02, 135), (4, -76, -55, .05, 45), (12, -55, 10, .1, 14), (45, 10, 100, .1, 10), (90, 100, 175, .1, 10),
      (128, 175, 215, .1, 10), (145, 215, 232, .08, 10), (157, 232, 244, .05, 10), (165, 244, 253, .04, 13), (171, 253, 260, .02, 30),
      (174.5, 260, 264, .015, 48), (176.8, 264, 266.5, .01, 100), (178.1, 266.5, 268, .005, 182)]
T2 = [(0.1, 0.2, 1, .0008, 574), (0.5, 1, 10, .004, 116), (3, 10, 35, .02, 30), (15, 35, 90, .05, 10), (50, 90, 130, .1, 10), (75, 130, 160, .1, 10),
      (95, 160, 183, .1, 10), (110, 183, 198, .08, 10), (121, 198, 209, .05, 10), (130, 209, 218, .03, 10), (137, 218, 225, .015, 10),
      (140.5, 225, 229, .008, 10), (143, 229, 232, .004, 10), (145, 232, 234.5, .002, 10), (146.2, 234.5, 235.5, .0005, 10)]
worst = []; okP = True
for sg, tab in ((-1, T1), (+1, T2)):
    us = -np.pi / 6 if sg > 0 else 7 * np.pi / 6
    F0 = F(np.array([us + 0j]), sg)[0]
    for (th, p1, p2, ka, l1) in tab:
        lam = np.concatenate([np.linspace(-3 * l1, 3 * l1, 400001)])
        lam = lam[np.abs(lam) > 1e-4]   # avoid roundoff at lambda ~ 0 (h ~ kappa-free lambda^2 there)
        fl = F0 - F(us + lam * np.exp(1j * th * deg), sg)
        mins = []
        for ph in (p1, p2):
            h = (np.exp(-1j * ph * deg) * fl).real
            r = h / (ka * np.minimum(lam ** 2, np.abs(lam)))
            mins.append(r.min())
            okP &= np.cos((ph - th) * deg) > 0
        worst.append(min(mins)); okP &= min(mins) >= 1 - 1e-6
print("   min over each patch of h/(kappa min(l^2,|l|)) on |lambda| <= 3 lambda_1 (I_-, then I_+):", " ".join(f"{x:.2f}" for x in worst))
report("P414 (1), (2): all 29 descent patches hold on a dense sample (both endpoints; reduction to endpoints as in v228 P293)", okP)
# (3): the pure-paper wedge
okW = True; mn = []
for ph in (0.2, 0.1, 0.02):
    th = ph / 2; r = np.linspace(1e-4, 12, 200001)
    fl = F(np.array([-np.pi / 6 + 0j]), 1)[0] - F(-np.pi / 6 - r * np.exp(1j * th * deg), 1)
    h = (np.exp(-1j * ph * deg) * fl).real
    q = h / (ph * deg * np.minimum(r ** 2, r)); mn.append(q.min()); okW &= q.min() >= 0.38
report("P414 (3): h(-r) >= 0.38 phi min(r^2, r) at phi = 0.2, 0.1, 0.02 deg, theta = phi/2 (sampled)", okW, "minima " + " ".join(f"{x:.3f}" for x in mn))
print(f"\nALL {'PASS' if ok_all else 'FAIL'}  ({time.time() - T0:.1f} s)")
