"""Certificate for docs/addendum-v270.md (Lemma P365): the contour of the growing integral for 0.95 <= a <= 1, z = 1 included.
Claude Fable 5.2, 22 Dec 2026.  Ball arithmetic (python-flint / Arb). The functions certify_core, certify_2d, certify_point of
psi_star/v267/certify_contour.py are used unchanged; new here: the root W_0 as the analytic branch (-1 + sqrt(1 + 4 e^{-2 pi i a}))/2
(so that a box may contain a = 1, where W_0 = 1/phi is real), and the right-hand end of the contour.

Contour C_a (wedge angle 60 degrees, c = 0.05), from the left:
   left ray  r + i eta_L (eta_L = eta*(a_mid) + 1)  |  the line w_0(a) + s d from the height eta_L DOWN TO THE HEIGHT -h, h = 1,
   through the saddle and across the real axis  |  the ray r - i h, r from the corner to +infinity.
On the ray r - i h (r >= 0, 0 < h <= pi/2):  Im V' = h + eta* - arg(1 + e^{r - ih}) >= h  and  Re V' = -r - log|1 + e^{r - ih}| <= 0,
so the rate there is h for every a, also at a = 1 where the rate eta* = 2 pi (1 - a) of the real axis vanishes.
Certified on C_a:  Im D >= 0.05 min(dist^2, dist)  and  Re D <= 0.
Run: python3 certify_z1.py       (seconds; writes z1.json)
"""
import sys, os, json, time, math, cmath
sys.argv = [sys.argv[0], '0.95', '1.0', '60']
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v267'))
import certify_contour as cc
from flint import arb, acb
PIb = cc.PIb; I1 = cc.I1; up = cc.up; lo = cc.lo; ball = cc.ball
def W0_branch(a):                                # analytic in a near 1; Im W_0 > 0 for a < 1, W_0(1) = 1/phi
    q = 1 + 4*acb(0, -2*PIb*a).exp()
    assert q.real > 1                            # the principal root is the right branch
    return (-1 + q.sqrt())/2
cc.W0 = W0_branch                                # w0, dw0 of the module now use this branch
H = 1.0
def box(a_lo, a_hi):
    am = (a_lo + a_hi)/2; a = ball(am, (a_hi - a_lo)/2)
    Wm = (-1 + cmath.sqrt(1 + 4*cmath.exp(-2j*math.pi*am)))/2
    v2 = -(1 + 2*Wm)/(1 + Wm)
    th = (0.75*math.pi - cmath.phase(v2))/2 - math.radians(4)
    dm = cmath.exp(1j*th)
    if dm.real > 0: dm = -dm
    d = acb(dm.real, dm.imag)
    w = cc.w0(a); eta0 = w.imag
    geo = [eta0 > -arb(1)/100, eta0 < arb(1)/2, w.real < 0]            # the saddle: near the real axis, left of 0
    eta_L = round(2*math.pi*(1 - am) + 1.0, 6); etaL = arb(eta_L)
    sL = (etaL - eta0)/d.imag; wC = w + sL*d; S_L = up(sL) + 1e-6; R_L = up(wC.real) + 1e-6
    geo += [arb(eta_L) < PIb]                                         # the contour stays in the strip: no wedge condition
    mu = lo(etaL - 2*PIb*(1 - arb(a_lo)) - arb(math.exp(R_L)*1.000001).asin())
    geo += [R_L <= -0.5, mu >= 0.05]
    sR = (eta0 + arb(H))/d.imag; S_R = up(sR) + 1e-6
    rR = w.real - sR*d.real; R_k = lo(rR) - 1e-6
    geo += [R_k >= 0]
    if not all(bool(x) for x in geo): return None, "geometry %s" % ([bool(x) for x in geo],)
    s_core = None
    for sc in (1.0, 0.8, 0.6, 0.45, 0.3):
        if cc.certify_core(d, sc, a_lo, a_hi): s_core = sc; break
    if s_core is None: return None, "core fails"
    for (p0, p1) in ((s_core, S_L), (-S_R, -s_core)):
        okk, info = cc.certify_2d('line', d, p0, p1, a_lo, a_hi)
        if not okk: return None, "line fails at %s" % (info,)
    if not cc.certify_point(acb(R_k, -H), a_lo, a_hi): return None, "right ray start fails"
    if not cc.certify_point(acb(R_L, eta_L), a_lo, a_hi): return None, "left start fails"
    return dict(th=math.degrees(cmath.phase(dm)), eta_L=eta_L, s_core=s_core, S_R=S_R, S_L=S_L, R_k=R_k, R_L=R_L, mu=mu, h=H), None
def main():
    t0 = time.time(); HB = 0.0025; table = []; allok = True; n = 20
    print("certificate: a in [0.95, 1], wedge angle 60 degrees, c = 0.05, boxes of width %.4f, right ray on Im w = -%.0f" % (HB, H))
    print("box | direction of d (deg) | eta_L | core |s|<= | line s in [-S_R, S_L] | right ray from | left ray from | mu")
    for k in range(n):
        a_lo = round(0.95 + k*HB, 6); a_hi = round(a_lo + HB, 6)
        info, err = box(a_lo, a_hi)
        if info is None:
            allok = False; print("[%.4f, %.4f]  FAIL: %s" % (a_lo, a_hi, err)); continue
        if k % 4 == 0 or k == n - 1:
            print("[%.4f, %.4f]  %.1f  %.3f  %.2f  [-%.3f, %.3f]  %.3f - i  %.3f  %.2f" % (a_lo, a_hi, info['th'], info['eta_L'], info['s_core'], info['S_R'], info['S_L'], info['R_k'], info['R_L'], info['mu']))
        table.append(dict(a_lo=a_lo, a_hi=a_hi, **info))
    print("boxes evaluated: core %d, line %d, points %d;  %.0f s" % (cc.count['core'], cc.count['line'], cc.count['point'], time.time() - t0))
    if allok:
        print("CERTIFIED: on C_a, Im D >= 0.05 min(dist^2, dist) and Re D <= 0, for all a in [0.95, 1] (z = 1 included)")
        json.dump(dict(eps=60.0, c=0.05, boxes=table), open('z1.json', 'w'), indent=0); print("the table of the contours is written to z1.json")
    else:
        print("NOT CERTIFIED")
if __name__ == "__main__":
    main()
