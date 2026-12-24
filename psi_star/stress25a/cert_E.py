# 25a, Priority 1: the certificates of Lemma P275 (a), (b) of v220 and Lemma P278 (a)-(c) of v221.
# Own code. E+(Y; s) = -Y^2/8 - 1/2 Re[(Li2(-e^{-Y tau1}) + pi^2/12)/tau1],
#           E-(Y; s) = -Y^2/8 + 1/2 Re[(pi^2/6 - Li2(e^{-Y tau1}))/tau1],  tau1 = 1 + i s.
# Certification: adaptive bisection of [Y0, 2.62] x [s0, s1]; on a cell the maximum is at most
# E(centre) (ball arithmetic) + |dE/dY|max * hY + |dE/ds|max * hs, with the derivative bounds
#   |dE/dY| <= Y/4 + 1/2 max(log 2, -log(1 - e^{-Y})),  |dE/ds| <= Y/2
# (rederived: dE/dY = -Y/4 - 1/2 log|1 +- e^{-Y tau1}|, and 1 - e^{-Y} <= |1 +- w| <= 2;
#  d/ds log|1 +- e^{-x tau1}| has modulus <= x e^{-x}/(1 - e^{-x}) <= 1).
# Y <= Y0: E <= 1/2 (pi^2/6 - Li2(e^{-Y0})) (exact form of the text's integral bound).
# Y >= 2.62: E <= -Y^2/8 + pi^2/12 < 0.
# Separately the true maxima are located (scan + local maximisation, mpmath 30 digits).
import math, time
import mpmath as mp
from flint import arb, acb, ctx
ctx.prec = 80
PI2 = arb.pi() ** 2

def E_ball(sign, Y, s):
    Y = arb(Y); t1 = acb(1, s)
    w = (-Y * t1).exp()
    if sign > 0:
        v = -Y * Y / 8 - ((-w).polylog(2) + PI2 / 12) / t1 / 2
    else:
        v = -Y * Y / 8 + (PI2 / 6 - w.polylog(2)) / t1 / 2
    return v.real

def dY(Ylo, Yhi):
    return Yhi / 4 + 0.5 * max(math.log(2), -math.log(1 - math.exp(-Ylo)))

def certify(sign, s0, s1, target, Y0):
    small = 0.5 * float(mp.pi ** 2 / 6 - mp.polylog(2, mp.exp(-Y0)))
    stack = []
    # initial cells: geometric in Y, 0.05 in s
    Ys = [Y0]
    while Ys[-1] < 2.62:
        Ys.append(min(2.62, Ys[-1] * 1.05))
    ns = max(1, int(round((s1 - s0) / 0.05)))
    for k in range(len(Ys) - 1):
        for j in range(ns):
            stack.append((Ys[k], Ys[k + 1], s0 + (s1 - s0) * j / ns, s0 + (s1 - s0) * (j + 1) / ns))
    cells = 0; worst = -1e9; fails = 0
    while stack:
        a, b, c, d = stack.pop()
        Yc, sc = (a + b) / 2, (c + d) / 2
        hY, hs = (b - a) / 2, (d - c) / 2
        e = E_ball(sign, Yc, sc)
        ub = float(e.upper()) + dY(a, b) * hY + b / 2 * hs
        if ub < target:
            cells += 1; worst = max(worst, ub)
        elif hY < 1e-7:
            fails += 1
        else:
            if hY / max(a, 1e-9) > hs / 2:  # split the longer side (Y relative)
                stack += [(a, Yc, c, d), (Yc, b, c, d)]
            else:
                stack += [(a, b, c, sc), (a, b, sc, d)]
    return dict(cells=cells, worst_bound=worst, fails=fails, small_Y_bound=small)

def true_max(sign, s0, s1):
    f = lambda Y, s: (-Y**2 / 8 - mp.re((mp.polylog(2, -mp.exp(-Y * (1 + 1j * s))) + mp.pi**2 / 12) / (1 + 1j * s)) / 2) if sign > 0 \
        else (-Y**2 / 8 + mp.re((mp.pi**2 / 6 - mp.polylog(2, mp.exp(-Y * (1 + 1j * s)))) / (1 + 1j * s)) / 2)
    mp.mp.dps = 20
    best = (-1, 0, 0)
    ss = [s0 + (s1 - s0) * k / 300 for k in range(301)]
    Ys = [0.005 * 1.03**k for k in range(200) if 0.005 * 1.03**k < 2.62]
    for s in ss:
        for Y in Ys:
            v = f(Y, s)
            if v > best[0]: best = (v, Y, s)
    # local refinement (stay inside [s0, s1])
    v, Y, s = best
    step = [Y * 0.03, (s1 - s0) / 300]
    for _ in range(60):
        improved = False
        for dy, ds in [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]:
            Y2, s2 = Y + dy * step[0], min(s1, max(s0, s + ds * step[1]))
            if Y2 <= 0: continue
            v2 = f(Y2, s2)
            if v2 > v: v, Y, s, improved = v2, Y2, s2, True
        if not improved:
            step = [step[0] / 2, step[1] / 2]
    mp.mp.dps = 30
    return float(f(mp.mpf(Y), mp.mpf(s))), float(Y), float(s)

if __name__ == "__main__":
    S15 = math.sqrt(15)
    jobs = [
        ("P275 (a)", +1, 0.0, 30.0, 0.03, 0.01, "largest value 0.0133 at s = 15.84, Y = 0.265 (check of v220: 0.01358 at 18.24)"),
        ("P275 (b)", -1, 10.0, 30.0, 0.058, 0.01, "largest value 0.0504 at s = 10, Y = 0.108"),
        ("P278 (a)", +1, 0.0, 70.0, 0.02, 0.003, "largest value 0.0133 at s = 16.04, Y = 0.261"),
        ("P278 (b)", -1, 20.0, 70.0, 0.0275, 0.003, "largest value 0.0253 at s = 20, Y = 0.0555"),
        ("P278 (c)", -1, S15, 70.0, 0.135, 0.003, "largest value 0.1270 at s = 3.86, Y = 0.269 (the cells start at 3.86 < sqrt 15)"),
    ]
    for name, sg, s0, s1, tgt, Y0, txt in jobs:
        t0 = time.time()
        r = certify(sg, s0, s1, tgt, Y0)
        v, Y, s = true_max(sg, s0, s1)
        ok = r["fails"] == 0 and r["small_Y_bound"] < tgt
        print("%s: E%s <= %s for %.4f <= s <= %g: %s. cells %d, largest cell bound %.4f, Y <= %g bound %.4f. True max %.5f at s = %.3f, Y = %.4f (text: %s) [%.0f s]"
              % (name, "+" if sg > 0 else "-", tgt, s0, s1, "CERTIFIED" if ok else "NOT certified", r["cells"], r["worst_bound"], Y0, r["small_Y_bound"], v, s, Y, txt, time.time() - t0))
    # the sign at Y >= 2.62
    print("Y >= 2.62: -2.62^2/8 + pi^2/12 =", -2.62**2 / 8 + math.pi**2 / 12)
    # P275 (c): max of e(Y) = E-(Y; 0) is pi^2/20 at Y = 2 log(golden ratio)
    mp.mp.dps = 30
    e = lambda Y: -Y**2 / 8 + (mp.pi**2 / 6 - mp.polylog(2, mp.exp(-Y))) / 2
    Ym = mp.findroot(lambda Y: mp.diff(e, Y), 1)
    print("P275 (c): max e = %s at Y = %s; pi^2/20 = %s; 2 log phi = %s" % (mp.nstr(e(Ym), 20), mp.nstr(Ym, 15), mp.nstr(mp.pi**2 / 20, 20), mp.nstr(2 * mp.log((1 + mp.sqrt(5)) / 2), 15)))
    # E- for large s against V s / (2(1 + s^2)); the zero of that minus V/36
    V = mp.clsin(2, mp.pi / 3)
    print("V s/(2(1+s^2)) = V/36 at s =", mp.nstr(mp.findroot(lambda s: V * s / (2 * (1 + s * s)) - V / 36, 18), 6))
