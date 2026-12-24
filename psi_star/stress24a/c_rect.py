"""Round 24a, Priority 1: the rectangles. v222 Lemma P281 (G'), v225 Lemma P285 (a), (b), (c), (f) (G''),
v230 Lemma P299 (G~). Own interval code (ivlib.py)."""
import sys, time, math, cmath
from flint import arb, acb, ctx
from ivlib import *

T0 = time.time()
HALFPI = PI / 2


def pr(s):
    print(s, flush=True)


# f = A1 - Phi_i,  Phi_i(u) = -u^2/2 + Li2(e^{i uh})/2,  uh = u + pi/2
def f_i(u):
    return I * V / 2 + u * u / 2 - li2e(u + HALFPI) / 2


def df_i(u):
    return u + I / 2 * log1me(u + HALFPI)


def ddf_i(u):
    z = (I * (u + HALFPI)).exp()
    return 1 + z / (2 * (1 - z))


def fnum(u):
    """float evaluation (for sampling)"""
    v = f_i(acb(u.real, u.imag))
    return complex(float(v.real.mid()), float(v.imag.mid()))


def rect_block(name, xlo, xhi, ylo, yhi, thresh, F, dF, fl, deriv_bound, extra=None):
    corners = [complex(xlo, ylo), complex(xhi, ylo), complex(xhi, yhi), complex(xlo, yhi)]
    ok, wind, mlb, nseg = boundary_cert(F, corners, thresh)
    # sampled true minimum of |f| on the boundary
    best = (9, None)
    for k in range(4):
        a, b = corners[k], corners[(k + 1) % 4]
        L = abs(b - a); n = int(L / 2e-4)
        for j in range(n + 1):
            z = a + (b - a) * j / n
            v = abs(fl(z))
            if v < best[0]:
                best = (v, z)
    pr("  %s: |f| > %.3f on the boundary: %s (%d segments; certified lower bound %.4f); winding number %.6f; sampled min |f| = %.4f at %s" % (
        name, thresh, "CERTIFIED" if ok else "FAILED", nseg, mlb, wind, best[0], best[1]))
    if dF is not None:
        mx = [0.0]

        def test(enc, z):
            v = absu(enc)
            if v <= deriv_bound:
                mx[0] = max(mx[0], v)
                return True
            return False
        ok2, nb, fails = region_bound(dF, xlo, xhi, ylo, yhi, test, maxdepth=14)
        pr("  %s: |f'| <= %.2f on the closed rectangle: %s (%d boxes; largest box bound %.3f)" % (name, deriv_bound, "CERTIFIED" if ok2 else "FAILED", nb, mx[0]))
    return ok, wind


def block_281():
    pr("-- v222 Lemma P281: f = A1 - Phi_i on G' = [-1.54, 0.75] x [-1.4, 1.2] (u) --")
    rect_block("P281 (a)", -1.54, 0.75, -1.4, 1.2, 0.482, f_i, df_i, fnum, 6.0)
    x0 = -PI / 6
    pr("  x0 = -pi/6: |f(x0)| <= %.1e, |f'(x0)| <= %.1e, f''(x0) = %s (text: the double zero; s'(x0) = (sqrt3/2)^{1/2} e^{i pi/12})" % (
        absu(f_i(acb(x0))), absu(df_i(acb(x0))), ddf_i(acb(x0))))
    sp = ddf_i(acb(x0)).sqrt()
    pr("  s'(x0) = f''(x0)^{1/2} (principal) = %s; (sqrt3/2)^{1/2} e^{i pi/12} = %s" % (sp, (arb(3).sqrt() / 2).sqrt() * (I * PI / 12).exp()))
    # (c) pi |uh| + |f| >= 0.5 and |uh| >= 0.0307 on G'
    mn = [9.0]

    def test(enc, z):
        uh = z + HALFPI
        lb = float(PI.lower()) * absl(uh) + absl(enc)
        if lb >= 0.5:
            mn[0] = min(mn[0], lb)
            return True
        return False
    ok, nb, fails = region_bound(f_i, -1.54, 0.75, -1.4, 1.2, test, maxdepth=20)
    best = 9
    for i in range(0, 230):
        for j in range(0, 261):
            u = complex(-1.54 + 0.01 * i, -1.4 + 0.01 * j)
            best = min(best, math.pi * abs(u + math.pi / 2) + abs(fnum(u)))
    pr("  P281 (c): pi|uh| + |f| >= 0.5 on G': %s (%d boxes; smallest certified box bound %.4f); sampled min (step 0.01) = %.4f; min |uh| = %.4f (Re uh >= 0.0308)" % (
        "CERTIFIED" if ok else "FAILED", nb, mn[0], best, -1.54 + math.pi / 2))


def block_285():
    pr("-- v225 Lemma P285 (a), (b), (c), (f): G'' = [-1.54, 0.75] x [-1.2, 1.2] --")
    rect_block("P285 (a)", -1.54, 0.75, -1.2, 1.2, 0.482, f_i, None, fnum, None)
    xb = acb(-1.47)
    fx = f_i(xb)
    pr("  P285 (b): f(x_flat = -1.47) = %s: Re > 0: %s, Im > 0: %s, |f| <= %.5f (text 0.4790); x^_flat = %.4f" % (
        fx, bool(fx.real > 0), bool(fx.imag > 0), absu(fx), -1.47 + math.pi / 2))
    p = acb(arb("0.475371213849"), arb("0.347123554234"))
    fp = f_i(p)
    rho = absu(fp); th = math.atan2(float(fp.imag.mid()), float(fp.real.mid()))
    pr("  P285 (b): f(p) = %s: |f(p)| = %.12f (text 0.47 to 1e-9), arg = %.12f (pi/3 = %.12f); Im p > 0.3; Re p^ = %.4f > pi/3" % (
        fp, rho, th, math.pi / 3, 0.475371213849 + math.pi / 2))
    # (c) on the ray p + r e^{i pi/6}: |f| >= 0.468 and 59.7 <= arg f <= 66.0 (deg), r in [0, 60]; and the asymptotic form from r >= 16
    e6 = (I * PI / 6).exp()
    ok = True; n = 0; minabs = 9; amin = 99; amax = -99
    stack = [(k * 0.25, (k + 1) * 0.25, 0) for k in range(240)]
    while stack:
        a, b, d = stack.pop()
        R = iv(a, b)
        fz = f_i(p + R * e6)
        lb = absl(fz)
        ang_lo, ang_hi = arg_range(fz)
        if lb >= 0.468 and ang_lo >= 59.7 and ang_hi <= 66.0:
            n += 1; minabs = min(minabs, lb); amin = min(amin, ang_lo); amax = max(amax, ang_hi); continue
        if d > 25:
            ok = False; continue
        m = (a + b) / 2; stack += [(a, m, d + 1), (m, b, d + 1)]
    pr("  P285 (c): on the ray p + r e^{i pi/6}, 0 <= r <= 60: |f| >= 0.468 and 59.7 <= arg f <= 66.0: %s (%d intervals; certified |f| >= %.4f, arg in [%.2f, %.2f])" % (
        "CERTIFIED" if ok else "FAILED", n, minabs, amin, amax))
    worst = 0
    for k in range(16 * 20, 200 * 20 + 1):
        r = k / 20
        u = complex(0.475371213849, 0.347123554234) + r * cmath.exp(1j * math.pi / 6)
        dl = abs(fnum(u) / ((r * r / 2) * cmath.exp(1j * math.pi / 3)) - 1)
        worst = max(worst, dl)
    pr("  P285 (c): |delta| in f = (r^2/2) e^{i pi/3}(1 + delta), sampled 16 <= r <= 200: max %.4f (text: <= 0.08); beyond, f - (r^2/2)e^{i pi/3} = O(r) analytically" % worst)


def arg_range(fz):
    """argument range (degrees) of a ball not containing 0 and in the right half plane or so"""
    pts = []
    for x in (float(fz.real.lower()), float(fz.real.upper())):
        for y in (float(fz.imag.lower()), float(fz.imag.upper())):
            pts.append(math.degrees(math.atan2(y, x)))
    if float(fz.real.lower()) <= 0:
        return -999, 999
    return min(pts), max(pts)


# v230: f~ = -A0 - Phi^(-1)(uh),  Phi^(-1)(uh) = -(uh - pi)^2/2 + Li2(e^{i uh})/2 on the strip 0 < Re uh < 2 pi
A0 = PI ** 2 / 20


def ft(uh):
    return -A0 + (uh - PI) ** 2 / 2 - li2e_strip(uh) / 2


def dft(uh):
    return (uh - PI) + I / 2 * log1me_strip(uh)


def li2e_strip(uh):
    if not (bool(uh.real > 0) and bool(uh.real < 2 * PI)):
        raise CutError
    return (I * uh).exp().polylog(2)      # principal is analytic on the open strip


def log1me_strip(uh):
    if not (bool(uh.real > 0) and bool(uh.real < 2 * PI)):
        raise CutError
    return (1 - (I * uh).exp()).log()


def ftnum(uh):
    v = ft(acb(uh.real, uh.imag)); return complex(float(v.real.mid()), float(v.imag.mid()))


def block_299():
    pr("-- v230 Lemma P299: f~ = -A0 - Phi^(-1) on G~ = (pi - 2.45, pi + 2.45) x (-3.2, 2.2) (uh) --")
    pr("   (Li2(e^{i uh}) and log(1 - e^{i uh}) principal: on the open strip 0 < Re uh < 2 pi they are analytic, and they agree with the")
    pr("    continuation of v230 for Im uh < 0, by the inversion formula with log(-e^{i uh}) = i(uh - pi))")
    p = math.pi
    rect_block("P299 (a)", p - 2.45, p + 2.45, -3.2, 2.2, 2.0, ft, dft, ftnum, 7.2)
    us = PI - I * ((1 + arb(5).sqrt()) / 2).log()
    pr("  uh^sigma = pi - i log phi: |f~| <= %.1e, |f~'| <= %.1e, f~'' = %s (text 1 - 1/(2 phi) = 0.69098)" % (
        absu(ft(us)), absu(dft(us)), 1 + (I * us).exp() / (2 * (1 - (I * us).exp()))))


if __name__ == "__main__":
    pr("== 24a.1 the rectangles ==")
    for l in selftest():
        pr("  " + l)
    for s in sys.argv[1:] or ["281", "285", "299"]:
        dict(**{"281": block_281, "285": block_285, "299": block_299})[s]()
    pr("   [%.0f s]" % (time.time() - T0))
