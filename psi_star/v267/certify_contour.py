"""Certificate for docs/addendum-v267.md (Lemma P362): the contour C_a of the growing integral.   Claude Fable 5.2, 22 Dec 2026.

For every a in [A_LO, A_HI] and the wedge angle EPS (degrees) the script certifies, in ball arithmetic (python-flint / Arb),
that on the contour C_a described in the addendum
        Im D >= c * min(dist^2, dist)      and      Re D <= 0,
D(w; a) = V(w; a) - V(w_0(a); a),  V(w; a) = -w^2/2 - 2 pi i (a - 1) w + Li_2(-e^w),  dist = |w - w_0(a)|,  c = 0.05,
and the geometric facts used in the proof. [a_lo, a_hi] is cut into boxes of width HBOX; in each box the direction d of
the line through w_0(a) and the height eta_L of the left ray are fixed numbers.

Pieces of C_a (from the left):  r + i eta_L (r <= corner);  [case B only: the ray i pi + u e, e = i e^{i EPS}, down to the
point where the line meets it];  the line w_0(a) + s d;  the real axis from the point where the line meets it.

How a piece is certified:
  core of the line (|s| <= s_core):  Im(d^2 V''(w)) >= 2c and Re(d^2 V''(w)) <= 0 on the set swept, V'' = -(1 + 2e^w)/(1 + e^w)
       (then g(s) = int_0^s (s - sigma) d^2 V'' dsigma has Im g >= c s^2, Re g <= 0);
  rest of the line, the ray:  mean value form on boxes (parameter, a), centre value with Li_2 from Arb, the partial
       derivatives (elementary) enclosed on the box; adaptive bisection;
  the two horizontal rays:  the inequalities at their first point (boxes in a) and monotonicity (conditions printed).
Run: python3 certify_contour.py [a_lo a_hi eps_degrees]      (default 0.30 0.95 60; seconds; the default run writes contours.json)
"""
import sys, math, cmath, time
from flint import arb, acb, ctx
ctx.prec = 64
A_LO, A_HI, EPS = (float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])) if len(sys.argv) > 3 else (0.30, 0.95, 60.0)
HBOX = 0.01
C = arb(5)/100                                   # the constant c of (L1)
PIb = arb.pi()
I1 = acb(0, 1)
E = (I1*acb(0, PIb*arb(EPS)/180).exp())          # direction of the ray of zeros, i e^{i eps}
count = {'core': 0, 'line': 0, 'ray': 0, 'point': 0}
NMAX = 3000000                                   # stop a hopeless bisection

def up(x): return float(x.upper())               # x: arb
def lo(x): return float(x.lower())
def ball(c, r): return arb(c, r)

def W0(a):                                       # root of W^2 + W = e^{-2 pi i a} with Im W > 0; a: arb
    cc = acb(0, -2*PIb*a).exp()
    q = 1 + 4*cc
    am = float(a.mid())
    if (1 + 4*cmath.exp(-2j*math.pi*am)).real < 0:
        r = I1*(-q).sqrt()
    else:
        r = q.sqrt()
    W = (-1 + r)/2
    if not (W.imag > 0):
        W = (-1 - r)/2
    assert W.imag > 0
    return W
def dw0(a):                                      # d w_0 / d a = -2 pi i (1 + W)/(1 + 2W)
    W = W0(a); return -2*PIb*I1*(1 + W)/(1 + 2*W)
def w0(a):                                       # w_0 = Log W_0; on a ball of a: mean value form (a tighter enclosure)
    r = float(a.rad())
    if r == 0: return W0(a).log()
    return W0(arb(a.mid())).log() + dw0(a)*arb(0, r*1.0000001)
def Vfun(w, a): return -w*w/2 - 2*PIb*I1*(a - 1)*w + (-(w.exp())).polylog(2)
def V1(w, a): return -w - 2*PIb*I1*(a - 1) - (1 + w.exp()).log()
def V2(w): return -(1 + 2*w.exp())/(1 + w.exp())

def absup(z): return up(abs(z))

def certify_core(d, s_core, a_lo, a_hi):
    """Im(d^2 V''(w_0(a) + sigma d)) >= 2c, Re(...) <= 0 for |sigma| <= s_core, a in [a_lo, a_hi]."""
    stack = [(-s_core, s_core, a_lo, a_hi)]
    while stack:
        s0, s1, a0, a1 = stack.pop()
        a = ball((a0 + a1)/2, (a1 - a0)/2); s = ball((s0 + s1)/2, (s1 - s0)/2)
        q = d*d*V2(w0(a) + s*d); count['core'] += 1
        if (q.imag > 2*C) and (q.real < 0): continue
        if q.imag < 2*C or q.real > 0: return False          # certainly violated somewhere
        if (s1 - s0) < 1e-4 and (a1 - a0) < 1e-5: return False
        if (s1 - s0) > 20*(a1 - a0):
            m = (s0 + s1)/2; stack += [(s0, m, a0, a1), (m, s1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(s0, s1, a0, m), (s0, s1, m, a1)]
    return True

def certify_2d(kind, d, p0, p1, a_lo, a_hi):
    """kind 'line': w = w_0(a) + s d, target Im D >= c min(s^2|d|^2, |s||d|);  kind 'ray': w = i pi + u E, target c dist."""
    stack = [(p0, p1, a_lo, a_hi)]; worst = 1e9
    while stack:
        s0, s1, a0, a1 = stack.pop()
        ac = arb((a0 + a1)/2); sc = arb((s0 + s1)/2)
        ra = (a1 - a0)/2; rs = (s1 - s0)/2
        a = ball((a0 + a1)/2, ra); s = ball((s0 + s1)/2, rs)
        if kind == 'line':
            wc = w0(ac) + sc*d; gc = Vfun(wc, ac) - Vfun(w0(ac), ac)
            w = w0(a) + s*d; v1 = V1(w, a)
            Gs = d*v1; Ga = v1*dw0(a) - 2*PIb*I1*s*d
            dist_hi = max(abs(s0), abs(s1))*absup(d)
            target = C*min(dist_hi*dist_hi, dist_hi)
        else:
            wc = I1*PIb + sc*E; gc = Vfun(wc, ac) - Vfun(w0(ac), ac)
            w = I1*PIb + s*E; v1 = V1(w, a)
            Gs = E*v1; Ga = -2*PIb*I1*(w - w0(a))
            target = C*abs(w - w0(a)).upper()
        g = gc + Gs*ball(0, rs) + Ga*ball(0, ra); count[kind] += 1
        if (g.imag > target) and (g.real < 0):
            worst = min(worst, lo(g.imag - target)); continue
        if (rs < 2e-5 and ra < 2e-6) or count[kind] > NMAX: return False, (s0, s1, a0, a1, str(g))
        es = absup(Gs)*rs; ea = absup(Ga)*ra
        if not (es == es and ea == ea and es < 1e300 and ea < 1e300):       # an enclosure without information: cut the longer side
            es, ea = rs, 20*ra
        if es >= ea:
            m = (s0 + s1)/2; stack += [(s0, m, a0, a1), (m, s1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(s0, s1, a0, m), (s0, s1, m, a1)]
    return True, worst

def certify_point(wfix, a_lo, a_hi):
    """Im D >= c dist and Re D <= 0 at the fixed point wfix for a in [a_lo, a_hi]."""
    stack = [(a_lo, a_hi)]
    while stack:
        a0, a1 = stack.pop(); ac = arb((a0 + a1)/2); ra = (a1 - a0)/2; a = ball((a0 + a1)/2, ra)
        gc = Vfun(wfix, ac) - Vfun(w0(ac), ac)
        Ga = -2*PIb*I1*(wfix - w0(a))
        g = gc + Ga*ball(0, ra); count['point'] += 1
        if (g.imag > C*abs(wfix - w0(a)).upper()) and (g.real < 0): continue
        if ra < 1e-6: return False
        m = (a0 + a1)/2; stack += [(a0, m), (m, a1)]
    return True

def box(a_lo, a_hi):                             # the contour of one box of a and its certificate
    am = (a_lo + a_hi)/2; a = ball(am, (a_hi - a_lo)/2)
    # direction: 4 degrees below the middle of the sector of Lemma P361 (iii), from floats (any fixed d may be used)
    c0 = cmath.exp(-2j*math.pi*am); r = cmath.sqrt(1 + 4*c0); Wm = (-1 + r)/2
    if Wm.imag < 0: Wm = (-1 - r)/2
    v2 = -(1 + 2*Wm)/(1 + Wm)
    th = (0.75*math.pi - cmath.phase(v2))/2 - math.radians(4)
    dm = cmath.exp(1j*th)
    if dm.real > 0: dm = -dm
    d = acb(dm.real, dm.imag)
    w = w0(a); eta0 = w.imag
    assert eta0 > 0 and eta0 < PIb - arb(1)/2          # the saddle is inside the strip, away from its edge
    # right: the line meets the real axis at s = -eta0/Im d
    sR = eta0/d.imag; S_R = up(sR) + 1e-6
    rR = w.real - sR*d.real; R_k = lo(rR) - 1e-6
    okR = R_k >= -0.4 and lo(2*PIb*(1 - a)) >= 0.05
    for dl in (1.0, 1.25, 0.8, 1.5, 0.6):
        eta_L = round(2*math.pi*(1 - am) + dl, 6)
        etaL = arb(eta_L)
        sL = (etaL - eta0)/d.imag; wC = w + sL*d
        above = eta_L > math.pi
        okgeo = True; case = None
        if above:
            sP = (PIb - eta0)/d.imag; reP = (w + sP*d).real
            okgeo = bool(reP < 0)                       # the line crosses the height pi left of i pi
            det = -d.real*E.imag + E.real*d.imag
            sB = ((-w.real)*(-E.imag) + E.real*(PIb - w.imag))/det
            uB = (d.real*(PIb - w.imag) + d.imag*w.real)/det
            lam = ((wC - I1*PIb)/(E/I1)).real           # Re(e^{-i eps}(w_C - i pi))
            hB = PIb + uB*E.imag
            if lam < 0: case = 'A'
            elif (uB > 0) and (sB > 0) and (hB < etaL - arb(1)/100): case = 'B'
        else:
            case = 'A'
        if case is not None and okgeo: break
    if case is None or not okgeo: return None, "geometry undecided"
    if case == 'A':
        S_L = up(sL) + 1e-6; R_L = up(wC.real) + 1e-6
    else:
        S_L = up(sB) + 1e-6; U0 = lo(uB) - 1e-6; U1 = up((etaL - PIb)/E.imag) + 1e-9; R_L = up((I1*PIb + ((etaL - PIb)/E.imag)*E).real) + 1e-9
    mu = lo(etaL - 2*PIb*(1 - arb(a_lo)) - arb(math.exp(R_L)*1.000001).asin())
    okL = R_L <= -0.5 and mu >= 0.05 and eta_L < 3*math.pi - 0.1
    if not (okR and okL): return None, "end conditions fail: R_k=%.3f R_L=%.3f mu=%.3f" % (R_k, R_L, mu)
    # core
    s_core = None
    for sc in (1.0, 0.8, 0.6, 0.45, 0.3, 0.2):
        if certify_core(d, sc, a_lo, a_hi): s_core = sc; break
    if s_core is None: return None, "core fails"
    res = []
    for (p0, p1) in ((s_core, S_L), (-S_R, -s_core)):
        if p1 <= p0: continue
        okk, info = certify_2d('line', d, p0, p1, a_lo, a_hi)
        if not okk: return None, "line fails at %s" % (info,)
        res.append(info)
    if case == 'B':
        okk, info = certify_2d('ray', d, U0, U1, a_lo, a_hi)
        if not okk: return None, "ray fails at %s" % (info,)
        res.append(info)
    if not certify_point(acb(R_k, 0), a_lo, a_hi): return None, "axis start fails"
    if not certify_point(acb(R_L, eta_L), a_lo, a_hi): return None, "left start fails"
    return dict(case=case, th=math.degrees(cmath.phase(dm)), eta_L=eta_L, s_core=s_core, S_R=S_R, S_L=S_L, R_k=R_k, R_L=R_L, mu=mu), None

def main():
    t0 = time.time(); allok = True; last_case = None
    table = []
    n = int(round((A_HI - A_LO)/HBOX))
    print("certificate: a in [%.2f, %.2f], wedge angle %.0f degrees, c = 0.05, %d boxes of width %.3f" % (A_LO, A_HI, EPS, n, HBOX))
    print("box | case | direction of d (deg) | eta_L | core |s|<= | line s in [-S_R, S_L] | axis from | left ray from | mu")
    for k in range(n):
        a_lo = round(A_LO + k*HBOX, 6); a_hi = round(a_lo + HBOX, 6)
        info, err = box(a_lo, a_hi)
        if info is None:
            allok = False; print("[%.2f, %.2f]  FAIL: %s" % (a_lo, a_hi, err), flush=True); continue
        if k % 5 == 0 or k == n - 1 or info['case'] != last_case:
            print("[%.2f, %.2f]  %s  %.1f  %.3f  %.2f  [-%.3f, %.3f]  %.3f  %.3f  %.2f" % (a_lo, a_hi, info['case'], info['th'], info['eta_L'], info['s_core'], info['S_R'], info['S_L'], info['R_k'], info['R_L'], info['mu']), flush=True)
        last_case = info['case']; table.append(dict(a_lo=a_lo, a_hi=a_hi, **info))
    print("boxes evaluated: core %d, line %d, ray %d, points %d;  %.0f s" % (count['core'], count['line'], count['ray'], count['point'], time.time() - t0))
    print("CERTIFIED: on C_a, Im D >= 0.05 min(dist^2, dist) and Re D <= 0, for all a in [%.2f, %.2f], wedge angle %.0f degrees" % (A_LO, A_HI, EPS) if allok else "NOT CERTIFIED")
    if allok and len(sys.argv) <= 3:
        import json
        json.dump(dict(eps=EPS, c=0.05, boxes=table), open('contours.json', 'w'), indent=0)
        print("the table of the contours is written to contours.json")

if __name__ == "__main__":
    main()
