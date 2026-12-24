"""Round 23b, Priority 3: the kernel term at an angle (v265 Theorem 298) and F itself inside the disc
(v265 Corollary 132, v267-v270 Corollaries 134, 136, 137). Own code.

In y (w = 2 pi b y): g(y) = e^{-pi i y^2 + 2 pi (a/b) y}/Phi_b(y), s = 2 pi y/b,
  J - I = - int g sigma(s) dy  (Lemma P345 form, one integral),  J = int g/(1 + e^s) dy,  I(u) as in p2.py.
Lines through 0 in the y-plane, direction e^{-i theta_y}; two values of theta_y, both in (0, pi/2 - arg b) (so the
turn from the line of v12 sweeps no pole of the kernel, which lie on i b R, nor of 1/Phi_b).
Theorem 298: (K - 1/(1 - 2z))/t with K = i P e^{-pi i a}(J - I) [form (a)] or i P e^{-pi i a} J [form (b)],
compared with c1 = -3z/(1 - 2z)^3 (the first correction in t; v33, as in v262/v263).
F(z; q) from its series (mpmath, digits adapted to the largest term, confirmed at +15 digits).
"""
import sys, time, math
import numpy as np
import mpmath as mp
from phib import logphib
import p2

T0 = time.time()
GAM = math.log(2) / (2 * math.pi)


def pr(s):
    print(s, flush=True)


def softplus(s):
    with np.errstate(over="ignore", invalid="ignore"):
        return np.where(s.real > 0, s + np.log1p(np.exp(-s)), np.log1p(np.exp(s)))


def line0(lf, b, theta, step_div=40.0):
    """int over y = rho e^{-i theta} of exp(lf(y)), returned as (log of the value)"""
    cb = ((b + 1 / b) / 2).real
    d = np.exp(-1j * theta)
    R = max(0.88 * cb / np.sin(theta), 8.0 / np.sqrt(np.sin(2 * theta)))
    h = min(abs(b), 1.0) / step_div
    rho = np.arange(-np.floor(R / h), np.floor(R / h) + 1) * h
    y = rho * d
    lv = lf(y)
    sh = np.max(lv.real)
    v = np.exp(lv - sh)
    m = np.abs(v)
    return np.log(np.sum(v) * h * d) + sh, max(m[0], m[-1]) / m.max()


def lg(y, b, a):
    return -1j * np.pi * y * y + 2 * np.pi * (a / b) * y - logphib(y, b)


def kern(a, x, form):
    """the y-angle theta_y = theta_s - eps/2, with theta_s the angle of v265 (the w-line e^{-i theta} R, theta_s = theta + eps):
    form (a) needs tan(theta_s) > a/gamma and theta_s <= 85 deg, form (b) tan(theta_s) < a/gamma; two values inside the
    allowed range, which also has to keep 0 < theta_y < pi/2 - arg b."""
    b = np.sqrt(complex(x)); beta = np.angle(b); eps = 2 * beta
    th_c = math.atan2(a, GAM)
    if form == "a":
        lo_s, hi_s = th_c, math.radians(85)
    else:
        lo_s, hi_s = 0.0, th_c
    lo_y = max(lo_s - eps / 2, 0.0); hi_y = min(hi_s - eps / 2, np.pi / 2 - beta)
    if hi_y <= lo_y:
        raise ValueError("no admissible line")
    th1 = lo_y + 0.4 * (hi_y - lo_y); th2 = lo_y + 0.7 * (hi_y - lo_y)
    if form == "a":
        lf = lambda y: lg(y, b, a) + 2 * np.pi * y / b - softplus(2 * np.pi * y / b) + 1j * np.pi   # minus sign as e^{i pi}
    else:
        lf = lambda y: lg(y, b, a) - softplus(2 * np.pi * y / b)
    r1, e1 = line0(lf, b, th1); r2, e2 = line0(lf, b, th2)
    t = -2j * np.pi * x
    lP = -0.5 * np.log(2) + np.pi ** 2 / (12 * t) + t / 6 - np.log(b)
    K = np.exp(np.log(1j) + lP - 1j * np.pi * a + r1)
    return K, abs(np.exp(r1 - r2) - 1), max(e1, e2)


def triv(a):
    z = np.exp(2j * np.pi * a); return 1 / (1 - 2 * z)


def c1(a):
    z = np.exp(2j * np.pi * a); return -3 * z / (1 - 2 * z) ** 3


def forms(a, eps):
    out = []
    ang = math.degrees(math.atan2(a, GAM))
    if ang < min(eps + 45, 85):
        out.append("a")
    if ang > eps:
        out.append("b")
    return out


def block_298():
    pr("-- Theorem 298 (v265): (K - 1/(1-2z))/t against c1 = -3z/(1-2z)^3, at |x| = 1/20, 1/40, 1/80, 1/160, 1/300 --")
    pts = [(0.01, 30), (0.01, 60), (0.05, 45), (0.2, 15), (0.3, 60), (0.5, 30), (0.8, 45), (1.0, 60), (1.0, 0), (0.11, 0)]
    for a, eps in pts:
        for form in forms(a, eps):
            vals = []; dls = []
            for X in (20, 40, 80, 160, 300):
                x = np.exp(1j * math.radians(eps)) / X; t = -2j * np.pi * x
                K, dl, ed = kern(a, x, form)
                vals.append((K - triv(a)) / t); dls.append(dl)
            pr("  a = %.2f, eps = %2d, form (%s): (K - triv)/t = %s; c1 = %.4f%+.4fi; |last - c1| = %.4f; lines %.0e   [%.0f s]" % (
                a, eps, form, " ".join("%.3f%+.3fi" % (v.real, v.imag) for v in vals), c1(a).real, c1(a).imag,
                abs(vals[-1] - c1(a)), max(dls), time.time() - T0))


def Fseries(a, x):
    def run(dps):
        mp.mp.dps = dps
        z = mp.expjpi(2 * mp.mpf(a)); q = mp.exp(2j * mp.pi * mp.mpc(x))
        tot = mp.mpc(0); term = mp.mpc(1); qn = mp.mpc(1); n = 0; big = mp.mpf(0)
        while True:
            tot += term; big = max(big, abs(term))
            qn *= q; term *= z * qn * (1 + qn); n += 1
            if n > 20 and abs(term) < mp.mpf(10) ** (-dps + 3) * max(abs(tot), 1e-30) and abs(qn) < 0.5:
                return tot, big
    tot, big = run(20)
    dps = 30 + max(0, int(mp.log10(big)) + 1)
    t1, _ = run(dps); t2, _ = run(dps + 15)
    assert abs(t2 / t1 - 1) < 1e-14
    return complex(t2)


def logK_dec(a, x):
    """K = i P e^{-pi i a} I(a/b), the decaying integral"""
    t = -2j * np.pi * x; b = np.sqrt(complex(x))
    lI, dl, cf = p2.Ilog(a / b, x)
    lP = -0.5 * np.log(2) + np.pi ** 2 / (12 * t) + t / 6 - np.log(b)
    return np.log(1j) + lP - 1j * np.pi * a + lI, dl


def block_F():
    pr("-- F(z; q) from the series against the decomposition of Corollary 132 and the law with T_grow (Cor. 134, 136, 137) --")
    pr("   R1 = F - G - S - 1/(1-2z) (G, K by quadrature), R2 = F - T_grow(1 + r t) - S - 1/(1-2z) with r = 0 (the law to O(|x|) T_grow);")
    pr("   S = K (form (a) of Thm 298 applies) or p T K (form (b) only); reported |R|/(|x| (1 + |G|)) at |x| = 1/20, 1/40, 1/80")
    pts = [(0.3, 30), (0.5, 15), (0.5, 60), (0.62, 45), (0.8, 40), (0.95, 50), (0.97, 45), (0.99, 55), (1.0, 45), (1.0, 60), (0.1, 30)]
    for a, eps in pts:
        out1 = []; out2 = []; info = []
        for X in (20, 40, 80):
            x = np.exp(1j * math.radians(eps)) / X; t = -2j * np.pi * x
            F = Fseries(a, x)
            lG, dl, cf = p2.logG(a, x); G = np.exp(lG)
            lK, dlk = logK_dec(a, x); K = np.exp(lK)
            fm = forms(a, eps)
            if "a" in fm:
                S = K
            else:
                p_ = np.exp(-1j * np.pi / x); T = np.exp(1j * np.pi * (2 * a - 1) / x)
                S = p_ * T * K
            TG = np.exp(p2.logTgrow(a, x))
            R1 = F - G - S - triv(a); R2 = F - TG - S - triv(a)
            sc = abs(x) * (1 + abs(G))
            out1.append(abs(R1) / sc); out2.append(abs(R2) / sc)
            info.append("|F| %.2e |G| %.2e |S| %.1e" % (abs(F), abs(G), abs(S)))
        pr("  a = %.2f, eps = %2d (forms %s): |R1|/(|x|(1+|G|)) = %s; |R2|/(|x|(1+|G|)) = %s; %s   [%.0f s]" % (
            a, eps, "".join(forms(a, eps)), " ".join("%.3f" % v for v in out1), " ".join("%.3f" % v for v in out2), info[-1], time.time() - T0))


def block_Fx():
    pr("-- the point a = 0.10, eps = 30 deg further: R1 against the kernel term computed directly (Theorem Z at an angle, Lemma P358) --")
    a = 0.1; eps = 30
    for X in (80, 160, 300):
        x = np.exp(1j * math.radians(eps)) / X; t = -2j * np.pi * x
        F = Fseries(a, x); G = np.exp(p2.logG(a, x)[0]); K = np.exp(logK_dec(a, x)[0])
        Kk = kern(a, x, "a")[0]
        R = F - G - K - triv(a)
        pr("  X = %d: |R1|/|x| = %.3f; R1/t = %.4f%+.4fi; (i P e^{-pi i a}(J - I) - 1/(1-2z))/t = %.4f%+.4fi; relative difference %.1e; c1 = %.4f%+.4fi   [%.0f s]" % (
            X, abs(R) / abs(x), (R / t).real, (R / t).imag, ((Kk - triv(a)) / t).real, ((Kk - triv(a)) / t).imag,
            abs((R - (Kk - triv(a))) / (Kk - triv(a))), c1(a).real, c1(a).imag, time.time() - T0))


def block_133():
    pr("-- Corollary 133 (v265): r_k(a, eps) = sin(eps) Re(V_a(w1) + pi^2/12) - cos(eps) Vol <= 0 where tan eps < a/gamma, eps <= 60 --")
    pr("   r_k/cos(eps) = -Vol + tan(eps) Re(V_a(w1) + pi^2/12) is linear in tan(eps), so for each a its sup over the allowed eps is")
    pr("   at eps = 0 (-Vol < 0) or at eps_max = min(60 deg, arctan(a/gamma)); the grid is then one-dimensional in a.")
    mp.mp.dps = 25
    res = {}
    for i in range(1, 9991):
        a = i / 10000
        z = mp.expjpi(2 * mp.mpf(a)); r = mp.sqrt(1 + 4 / z)
        W0 = (-1 + r) / 2
        if W0.imag <= 0:
            W0 = (-1 - r) / 2
        W1 = -1 - W0
        w1 = mp.log(W1); w0 = mp.log(W0)
        Va1 = -w1 * w1 / 2 - 2j * mp.pi * a * w1 + mp.polylog(2, -mp.exp(w1))
        V0 = -w0 * w0 / 2 - 2j * mp.pi * (a - 1) * w0 + mp.polylog(2, -mp.exp(w0))
        Vol = float(-V0.imag)
        em = min(math.radians(60), math.atan2(a, GAM))
        rk = math.sin(em) * float((Va1 + mp.pi ** 2 / 12).real) - math.cos(em) * Vol
        rk = max(rk, -Vol)
        for lo, hi in ((0.0, 0.01), (0.01, 0.99), (0.99, 1.0)):
            if lo < a <= hi or (lo == 0 and a <= hi):
                if (lo, hi) not in res or rk > res[(lo, hi)][0]:
                    res[(lo, hi)] = (rk, a, math.degrees(em))
    for k, v in sorted(res.items()):
        pr("  a in (%.2f, %.2f], step 1e-4: sup r_k = %.5f at a = %.4f (eps -> %.2f deg)" % (k[0], k[1], v[0], v[1], v[2]))
    pr("   [%.0f s]" % (time.time() - T0))


if __name__ == "__main__":
    pr("== 23b.3 the kernel term and F inside the disc ==")
    for s in sys.argv[1:]:
        dict(t298=block_298, F=block_F, Fx=block_Fx, c133=block_133)[s]()
