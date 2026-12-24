"""Round 24a, Priority 1: v225 Lemma P285 (d) (the statement (K)), (e) (seven inequalities in sigma) and (f).
Own interval code. sigma in [0.35, 20], phi = arctan sigma, m = (1 + sigma^2)^{1/2}, a = V sigma/(2 m^2),
need = a - V/36, gamma = m (max(0, need) + 0.0007); theta* = pi/3, rho* = 0.47 (Lemma P285 (b)).
(K): for u in G'' with Im uh >= 0 and l_phi(u) = Re uh sin phi - Im uh cos phi <= l0 = 0.004, f(u) is not in
Y_phi = {Xi != 0: min(phi, theta*) <= arg Xi <= 90 deg, Re(e^{-i phi} Xi) <= gamma}."""
import sys, time, math, cmath
from flint import arb, acb
from ivlib import *
from c_rect import f_i, fnum

T0 = time.time()
HALFPI = PI / 2
L0 = 0.004
THS = PI / 3


def pr(s):
    print(s, flush=True)


def gam(S):
    m = (1 + S * S).sqrt()
    need = V * S / (2 * m * m) - V / 36
    # max(0, need) on a ball: need > 0 for sigma >= 0.35? check; otherwise use the hull
    if bool(need > 0):
        nn = need
    elif bool(need < 0):
        nn = arb(0)
    else:
        nn = arb(0).union(need)
    return m * (nn + arb("0.0007"))


def block_e():
    pr("-- v225 Lemma P285 (e), (f): the inequalities in sigma, on 2000 intervals of sigma (and 200 of x for (e5)) --")
    fxb = f_i(acb(-1.47))
    worst = {}
    N = 2000
    s_lo, s_hi = 0.35, 20.0
    fails = {}
    for k in range(N):
        a = s_lo + (s_hi - s_lo) * k / N; b = s_lo + (s_hi - s_lo) * (k + 1) / N
        S = iv(a, b)
        ph = S.atan(); c = ph.cos(); s = ph.sin(); g = gam(S)
        e = acb(c, -s)
        items = {
            "e1": (e * fxb).real - g - arb("0.03"),
            "e2": arb("0.47") * (THS - ph).cos() - g - arb("0.06"),
            "e3": arb("0.468") * min_ball((arb("59.7") * PI / 180 - ph).cos(), (arb("66.0") * PI / 180 - ph).cos()) - g - arb("0.06"),
            "e4": (PI ** 2 / 3) * c - g - arb("0.09"),
            "e6": arb("0.411") * c + V / 2 * s - g - arb("0.2"),
            "e7": arb("6.5") * c - g - arb("0.3"),
            "f1": arb("0.3975") - g,
        }
        for nm, v in items.items():
            lo = float(v.lower())
            if lo <= 0:
                fails[nm] = fails.get(nm, 0) + 1
            worst[nm] = min(worst.get(nm, 9), lo)
        # (e5): x in [-1.47, -pi/6]: Re(e^{-i phi} f(x)) + pi xh cos phi >= gamma + 0.007
        M = 50
        lo5 = 9
        for j in range(M):
            xa = -1.47 + (-math.pi / 6 + 1.47) * j / M; xb = -1.47 + (-math.pi / 6 + 1.47) * (j + 1) / M
            X = iv(xa, xb)
            v = refine5(X, S, c, s, g, 0)
            lo5 = min(lo5, v)
        if lo5 <= 0:
            fails["e5"] = fails.get("e5", 0) + 1
        worst["e5"] = min(worst.get("e5", 9), lo5)
        # (f): the Y sets lie in |Xi| <= 0.46: |Xi| <= gamma / min(cos(90 deg - phi), cos(theta* - phi)) (and cos(phi - phi) = 1 for Y1)
        bound = g / min_ball((PI / 2 - ph).cos(), (THS - ph).cos())
        vY = arb("0.46") - bound
        if float(vY.lower()) <= 0:
            fails["fY"] = fails.get("fY", 0) + 1
        worst["fY"] = min(worst.get("fY", 9), float(vY.lower()))
    for nm in ("e1", "e2", "e3", "e4", "e5", "e6", "e7", "f1", "fY"):
        pr("  %s: certified smallest margin %.4f; failing intervals: %d%s" % (nm, worst[nm], fails.get(nm, 0),
           "  (interval dependency on this grid; certified by bisection in c_285f1.py)" if nm == "f1" and fails.get(nm, 0) else ""))
    # (f): Im((uh - 2 pi) e^{-i phi}) >= 0.17 on G'' (sigma >= 0.35) and l_phi >= 0.0102 for Im uh <= 0:
    # both are linear in uh: the extremes are at the corners of G''; and in phi, at the ends (checked on the grid)
    m1 = 9; m2 = 9
    for k in range(N + 1):
        S = arb(0.35 + (20 - 0.35) * k / N)
        ph = S.atan(); e = acb(ph.cos(), -ph.sin())
        for x in (-1.54, 0.75):
            for y in (-1.2, 1.2):
                uh = acb(x, y) + HALFPI
                m1 = min(m1, float(((uh - 2 * PI) * e).imag.lower()))
            for y in (-1.2, 0.0):
                uh = acb(x, y) + HALFPI
                m2 = min(m2, float((-(uh * e).imag).lower()))
    pr("  f: Im((uh - 2pi) e^{-i phi}) on the corners of G'': min %.4f (needs >= 0.17); l_phi on the corners of G'' with Im uh <= 0: min %.4f (needs >= 0.0102)" % (m1, m2))
    pr("     (sigma on a grid of 2001 points; both expressions are of the form A cos phi + B sin phi, monotone between grid points to within %.1e)" % ((20 - 0.35) / N))


def min_ball(a, b):
    return a if float(a.upper()) <= float(b.lower()) else (b if float(b.upper()) <= float(a.lower()) else arb(min(float(a.lower()), float(b.lower()))).union(arb(min(float(a.upper()), float(b.upper())))))


def refine5(X, S, c, s, g, d):
    fx = f_i(acb(X))
    v = (acb(c, -s) * fx).real + PI * (X + HALFPI) * c - g - arb("0.007")
    lo = float(v.lower())
    if lo > 0 or d > 6:
        return lo
    m = X.mid()
    return min(refine5(arb(X.lower()).union(m), S, c, s, g, d + 1), refine5(arb(m).union(X.upper()), S, c, s, g, d + 1))


def block_K():
    pr("-- v225 Lemma P285 (d): the statement (K), sigma in [0.35, 20] (by phi in steps of 0.25 deg), u in G'' with Im u >= 0 --")
    ph_lo = math.degrees(math.atan(0.35)); ph_hi = math.degrees(math.atan(20))
    nph = int(math.ceil((ph_hi - ph_lo) / 0.25))
    total = 0; failed = []
    for k in range(nph):
        pa = ph_lo + (ph_hi - ph_lo) * k / nph; pb = ph_lo + (ph_hi - ph_lo) * (k + 1) / nph
        PH = iv(pa, pb) * PI / 180
        S = PH.tan()
        g = gam(S)
        c = PH.cos(); s = PH.sin()
        lowarg = min(pa, 60.0)           # min(phi, theta*) in degrees (lower bound)

        def test(enc, z, PH=PH, c=c, s=s, g=g, lowarg=lowarg):
            uh = z + HALFPI
            ell = uh.real * s - uh.imag * c
            if bool(ell > L0):
                return True
            # f(z) outside Y: Re(e^{-i phi} F) > gamma, or F entirely below the ray of argument lowarg, or Re F < 0 entirely
            if bool((acb(c, -s) * enc).real > g):
                return True
            if bool(enc.real < 0):
                return True
            # the sector lowarg <= arg <= 90 deg lies in the half-plane Im(e^{-i lowarg} F) >= 0
            la = arb(lowarg) * PI / 180
            if bool((acb(la.cos(), -la.sin()) * enc).imag < 0):
                return True
            return False
        ok, nb, fails = region_bound(f_i, -1.54, 0.75, 0.0, 1.2, test, maxdepth=22, init=8)
        total += nb
        if not ok:
            failed.append((pa, pb, fails[:2]))
    pr("  (K): %s; %d boxes in all; failing phi-intervals: %s   [%.0f s]" % ("CERTIFIED" if not failed else "FAILED", total, failed[:3] if failed else "none", time.time() - T0))
    # sampled margin: min over sampled (sigma, u) with l_phi <= l0 and arg f in [min(phi, theta*), 90] of Re(e^{-i phi} f) - gamma
    best = (9, None)
    for sg in [0.35 + 0.05 * i for i in range(0, 393)]:
        ph = math.atan(sg); m = math.hypot(1, sg)
        g = m * (max(0, V_f * sg / (2 * m * m) - V_f / 36) + 0.0007)
        la = min(ph, math.pi / 3)
        for i in range(0, 230, 2):
            for j in range(0, 121, 2):
                u = complex(-1.54 + 0.01 * i, 0.01 * j)
                uh = u + math.pi / 2
                if uh.real * math.sin(ph) - uh.imag * math.cos(ph) > L0:
                    continue
                v = fnum(u)
                if v == 0:
                    continue
                ag = cmath.phase(v)
                if la <= ag <= math.pi / 2:
                    mg = (cmath.exp(-1j * ph) * v).real - g
                    if mg < best[0]:
                        best = (mg, (sg, u))
    pr("  (K) sampled: smallest Re(e^{-i phi} f) - gamma over points with l_phi <= l0 and arg f in the sector: %.4f at sigma = %.2f, u = %s (text: certified margin 0.0335)   [%.0f s]" % (
        best[0], best[1][0], best[1][1], time.time() - T0))


V_f = float(V.mid())

if __name__ == "__main__":
    pr("== 24a.1 Lemma P285 (d), (e), (f) ==")
    for s in sys.argv[1:] or ["e", "K"]:
        dict(e=block_e, K=block_K)[s]()
