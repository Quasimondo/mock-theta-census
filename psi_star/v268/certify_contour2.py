"""Certificate for docs/addendum-v268.md (Lemma P363): the contour C_a of the growing integral for 0.05 <= a <= 0.30.
Claude Fable 5.2, 22 Dec 2026.  Ball arithmetic (python-flint / Arb), same method as psi_star/v267/certify_contour.py.

For a in [a_lo, a_hi] and the wedge angle EPS (a staircase, see STAIRS) the script certifies on the contour C_a
        Im D >= c * min(dist^2, dist)      and      Re D <= 0,            c = 0.02,
D(w; a) = V(w; a) - V(w_0(a); a),  V(w; a) = -w^2/2 - 2 pi i (a - 1) w + Li_2(-e^w) (principal),  dist = |w - w_0(a)|,
and the geometric facts. Boxes of a of width 0.01; in a box the following are fixed numbers:
   X = i pi + 0.04 e^{i 190 deg}  (just below and left of the branch point i pi),   Y = i pi + 0.15 e,  e = i e^{i EPS},
   d = the direction from w_0(a_mid) to X,   s2 = half of |X - w_0(a_mid)|,   s1 = 0.25,
   R = the point of the real axis seen from w_0(a_mid) - s1 d in the direction -30 degrees,   eta_L = eta*(a_mid) + 1.
Pieces of C_a from the left:
   left ray  r + i eta_L, r <= Re U  (U = the point of the ray i pi + u e at the height eta_L);
   the ray of zeros from U down to Y;    the segment Y -> X;    the segment X -> M(a) = w_0(a) + s2 d;
   the core  w_0(a) + s d, s from s2 down to -s1;    the segment K(a) = w_0(a) - s1 d -> R;    the real axis from R.
Run: python3 certify_contour2.py       (seconds; writes contours2.json)
"""
import sys, math, cmath, time, json
from flint import arb, acb, ctx
ctx.prec = 64
STAIRS = [(0.05, 0.10, 15.0), (0.10, 0.15, 20.0), (0.15, 0.20, 30.0), (0.20, 0.25, 40.0), (0.25, 0.30, 50.0)]
HBOX = 0.01
C = arb(2)/100
PIb = arb.pi(); I1 = acb(0, 1)
count = {'core': 0, 'line': 0, 'moving': 0, 'fixed': 0, 'point': 0}
NMAX = 2000000
def up(x): return float(x.upper())
def lo(x): return float(x.lower())
def ball(c, r): return arb(c, r)
def absup(z): return up(abs(z))
def W0(a):
    cc = acb(0, -2*PIb*a).exp(); q = 1 + 4*cc; am = float(a.mid())
    r = I1*(-q).sqrt() if (1 + 4*cmath.exp(-2j*math.pi*am)).real < 0 else q.sqrt()
    W = (-1 + r)/2
    if not (W.imag > 0): W = (-1 - r)/2
    assert W.imag > 0
    return W
def dw0(a):
    W = W0(a); return -2*PIb*I1*(1 + W)/(1 + 2*W)
def w0(a):
    r = float(a.rad())
    if r == 0: return W0(a).log()
    return W0(arb(a.mid())).log() + dw0(a)*arb(0, r*1.0000001)
def Vfun(w, a): return -w*w/2 - 2*PIb*I1*(a - 1)*w + (-(w.exp())).polylog(2)
def V1(w, a): return -w - 2*PIb*I1*(a - 1) - (1 + w.exp()).log()
def V2(w): return -(1 + 2*w.exp())/(1 + w.exp())
def cplx(z): return acb(z.real, z.imag)

def certify_core(d, sa, sb, a_lo, a_hi):
    """Im(d^2 V''(w_0(a) + sigma d)) >= 2c and Re(...) <= 0 for sa <= sigma <= sb."""
    stack = [(sa, sb, a_lo, a_hi)]
    while stack:
        s0, s1, a0, a1 = stack.pop()
        a = ball((a0 + a1)/2, (a1 - a0)/2); s = ball((s0 + s1)/2, (s1 - s0)/2)
        q = d*d*V2(w0(a) + s*d); count['core'] += 1
        if (q.imag > 2*C) and (q.real < 0): continue
        if q.imag < 2*C or q.real > 0: return False
        if ((s1 - s0) < 1e-4 and (a1 - a0) < 1e-5) or count['core'] > NMAX: return False
        if (s1 - s0) > 20*(a1 - a0):
            m = (s0 + s1)/2; stack += [(s0, m, a0, a1), (m, s1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(s0, s1, a0, m), (s0, s1, m, a1)]
    return True

def certify_piece(kind, A, B, sig, d, a_lo, a_hi):
    """kind 'fixed':  w = (1 - u) A + u B, A, B fixed points.
       kind 'moving': w = (1 - u)(w_0(a) + sig d) + u B, B fixed.           u in [0, 1].
       Target: Im D >= c min(dist^2, dist) with the largest dist on the box, Re D <= 0."""
    stack = [(0.0, 1.0, a_lo, a_hi)]
    while stack:
        u0, u1, a0, a1 = stack.pop()
        ac = arb((a0 + a1)/2); uc = arb((u0 + u1)/2); ra = (a1 - a0)/2; ru = (u1 - u0)/2
        a = ball((a0 + a1)/2, ra); u = ball((u0 + u1)/2, ru)
        if kind == 'fixed':
            wc = (1 - uc)*A + uc*B; w = (1 - u)*A + u*B; v1 = V1(w, a)
            Gu = v1*(B - A); Ga = -2*PIb*I1*(w - w0(a))
        else:
            wc = (1 - uc)*(w0(ac) + sig*d) + uc*B; w = (1 - u)*(w0(a) + sig*d) + u*B; v1 = V1(w, a)
            Gu = v1*(B - w0(a) - sig*d); Ga = v1*(1 - u)*dw0(a) - 2*PIb*I1*(w - w0(a))
        gc = Vfun(wc, ac) - Vfun(w0(ac), ac)
        g = gc + Gu*ball(0, ru) + Ga*ball(0, ra); count[kind] += 1
        dh = abs(w - w0(a)).upper(); dh = float(dh); target = C*min(dh*dh, dh)
        if (g.imag > target) and (g.real < 0): continue
        if (ru < 1e-6 and ra < 2e-6) or count[kind] > NMAX: return False, (u0, u1, a0, a1, str(g), dh)
        eu = absup(Gu)*ru; ea = absup(Ga)*ra
        if not (eu == eu and ea == ea and eu < 1e300 and ea < 1e300): eu, ea = ru, 50*ra
        if eu >= ea:
            m = (u0 + u1)/2; stack += [(u0, m, a0, a1), (m, u1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(u0, u1, a0, m), (u0, u1, m, a1)]
    return True, None

def certify_point(wfix, a_lo, a_hi):
    """Im D >= c dist and Re D <= 0 at the fixed point wfix for a in [a_lo, a_hi]."""
    stack = [(a_lo, a_hi)]
    while stack:
        a0, a1 = stack.pop(); ac = arb((a0 + a1)/2); ra = (a1 - a0)/2; a = ball((a0 + a1)/2, ra)
        g = Vfun(wfix, ac) - Vfun(w0(ac), ac) + (-2*PIb*I1*(wfix - w0(a)))*ball(0, ra); count['point'] += 1
        if (g.imag > C*abs(wfix - w0(a)).upper()) and (g.real < 0): continue
        if ra < 1e-6: return False
        m = (a0 + a1)/2; stack += [(a0, m), (m, a1)]
    return True

def box(a_lo, a_hi, eps):
    am = (a_lo + a_hi)/2; a = ball(am, (a_hi - a_lo)/2)
    Wm = (-1 + cmath.sqrt(1 + 4*cmath.exp(-2j*math.pi*am)))/2
    if Wm.imag < 0: Wm = -1 - Wm
    w0m = cmath.log(Wm)
    ef = 1j*cmath.exp(1j*math.radians(eps)); E = I1*acb(0, PIb*arb(eps)/180).exp()
    Xf = 1j*math.pi + 0.04*cmath.exp(1j*math.radians(190)); X = cplx(Xf)       # fixed points are the floats themselves
    Y = I1*PIb + arb(0.15)*E
    df = (Xf - w0m)/abs(Xf - w0m); d = cplx(df)
    s2 = round(0.5*abs(Xf - w0m), 6); s1 = 0.25
    Kf = w0m - s1*df; Rf = round(Kf.real + Kf.imag/math.tan(math.radians(30)), 6); R = acb(Rf, 0)
    eta_L = round(2*math.pi*(1 - am) + 1.0, 6); etaL = arb(eta_L)
    uL = (etaL - PIb)/E.imag; U = I1*PIb + uL*E
    w = w0(a)
    # geometry
    lam = lambda z: (z - I1*PIb)/(E/I1)
    geo = [w.imag > 0, w.imag < PIb - arb(8)/100,                    # the saddle in the strip, away from its edge
           (w + arb(s2)*d).imag < PIb, X.imag < PIb, X.real < 0, Y.real < 0, lam(X).real < 0,      # below the cut / left of it; X outside the wedge
           (w - arb(s1)*d).imag > 0, (w - arb(s1)*d).imag < PIb, arb(Rf) > -arb(4)/10,
           arb(eta_L) < 3*PIb - arb(1)/10, uL > arb(0.15), 2*PIb*(1 - a) > C]
    R_L = up(U.real) + 1e-9
    mu = lo(etaL - 2*PIb*(1 - arb(a_lo)) - arb(math.exp(R_L)*1.000001).asin())
    geo += [R_L <= -0.5, mu >= 0.02]
    if not all(bool(x) for x in geo): return None, "geometry: %s" % ([bool(x) for x in geo],)
    # the core: by the sign of d^2 V'' as far as it goes, the rest of it as part of the neighbouring segments
    if not certify_core(d, -s1, s2, a_lo, a_hi): return None, "core fails"
    for name, kind, A, B, sig in (('ray', 'fixed', U, Y, None), ('Y->X', 'fixed', Y, X, None), ('X<-M', 'moving', None, X, arb(s2)), ('K->R', 'moving', None, R, -arb(s1))):
        okk, info = certify_piece(kind, A, B, sig, d, a_lo, a_hi)
        if not okk: return None, "%s fails at %s" % (name, info)
    if not certify_point(R, a_lo, a_hi): return None, "axis start fails"
    if not certify_point(acb(arb(R_L), etaL), a_lo, a_hi): return None, "left start fails"
    return dict(eps=eps, th=math.degrees(cmath.phase(df)), s1=s1, s2=s2, X=[Xf.real, Xf.imag], R=Rf, eta_L=eta_L, R_L=R_L, mu=mu), None

def main():
    t0 = time.time(); allok = True; table = []
    print("certificate: c = 0.02, boxes of width %.2f, staircase of wedge angles %s" % (HBOX, STAIRS))
    print("box | wedge angle | direction of d (deg) | core s in [-s1, s2] | R (axis) | eta_L | left ray from | mu")
    for (A_LO, A_HI, EPS) in STAIRS:
        n = int(round((A_HI - A_LO)/HBOX))
        for k in range(n):
            a_lo = round(A_LO + k*HBOX, 6); a_hi = round(a_lo + HBOX, 6)
            info, err = box(a_lo, a_hi, EPS)
            if info is None:
                allok = False; print("[%.2f, %.2f]  %2.0f  FAIL: %s" % (a_lo, a_hi, EPS, err), flush=True); continue
            print("[%.2f, %.2f]  %2.0f  %.1f  [-%.2f, %.3f]  %.3f  %.3f  %.3f  %.2f" % (a_lo, a_hi, EPS, info['th'], info['s1'], info['s2'], info['R'], info['eta_L'], info['R_L'], info['mu']), flush=True)
            table.append(dict(a_lo=a_lo, a_hi=a_hi, **info))
    print("boxes evaluated: core %d, fixed segments %d, moving segments %d, points %d;  %.0f s" % (count['core'], count['fixed'], count['moving'], count['point'], time.time() - t0))
    if allok:
        print("CERTIFIED: on C_a, Im D >= 0.02 min(dist^2, dist) and Re D <= 0, for all a in [0.05, 0.30] with the wedge angles of the staircase")
        json.dump(dict(c=0.02, boxes=table), open('contours2.json', 'w'), indent=0); print("the table of the contours is written to contours2.json")
    else:
        print("NOT CERTIFIED")
if __name__ == "__main__":
    main()
