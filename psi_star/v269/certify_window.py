"""Certificate for docs/addendum-v269.md (Lemma P364): contours of the growing integral for WINDOWS of angles, 0.05 <= a <= 0.30.
Claude Fable 5.2, 22 Dec 2026.  Ball arithmetic (python-flint / Arb); the method and the shape of psi_star/v268/certify_contour2.py.

For a window [e1, e2] of angles (degrees) and a in [0.05, 0.30] the script certifies on a contour C_a
        Im(e^{-i e1} D) >= c * min(dist^2, dist)      and      Im(e^{-i e2} D) >= c * min(dist^2, dist),        c = 0.05,
D(w; a) = V(w; a) - V(w_0(a); a),  V(w; a) = -w^2/2 - 2 pi i (a - 1) w + Li_2(-e^w) (principal),  dist = |w - w_0(a)|.
(For e1 = 0, e2 = 90 these are the two inequalities of v267 and v268.) Since e^{-i eps} is a combination of e^{-i e1} and
e^{-i e2} with nonnegative coefficients of sum >= 1 for e1 <= eps <= e2, the height E_eps = -Im(e^{-i eps} D) is then
<= -c min(dist^2, dist) for every angle of the window.
The contour is that of v268 with the ray of zeros of the angle e2:  X = i pi + 0.04 e^{i 190 deg},  Y = i pi + 0.15 e,
e = i e^{i e2};  d = the direction from w_0(a_mid) to X if it lies well inside the sector of directions admissible for the
window, else the middle of that sector;  s2 = min(half of |X - w_0(a_mid)|, 0.3),  s1 = 0.25;  R on the real axis in the
direction -30 degrees from w_0(a_mid) - s1 d;  eta_L = eta*(a_mid) + 1.
Pieces from the left: left ray | ray of zeros from the height eta_L down to Y | Y -> X | X -> M(a) = w_0(a) + s2 d |
core w_0(a) + s d | K(a) = w_0(a) - s1 d -> R | real axis from R.
Run: python3 certify_window.py       (seconds; writes windows.json)
"""
import sys, math, cmath, time, json
from flint import arb, acb, ctx
ctx.prec = 64
WINDOWS = [(15.0, 30.0), (30.0, 60.0)]
A_LO, A_HI = 0.05, 0.30
HBOX = 0.01
C = arb(5)/100
ROT = [None, None]                               # e^{-i e1}, e^{-i e2} of the window in work
def good(g, target):                             # both inequalities of the window
    return ((ROT[0]*g).imag > target) and ((ROT[1]*g).imag > target)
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
    """Im(e^{-i e} d^2 V''(w_0(a) + sigma d)) >= 2c for e = e1, e2 and sa <= sigma <= sb."""
    stack = [(sa, sb, a_lo, a_hi)]
    while stack:
        s0, s1, a0, a1 = stack.pop()
        a = ball((a0 + a1)/2, (a1 - a0)/2); s = ball((s0 + s1)/2, (s1 - s0)/2)
        q = d*d*V2(w0(a) + s*d); count['core'] += 1
        if good(q, 2*C): continue
        if (ROT[0]*q).imag < 2*C or (ROT[1]*q).imag < 2*C: return False
        if ((s1 - s0) < 1e-4 and (a1 - a0) < 1e-5) or count['core'] > NMAX: return False
        if (s1 - s0) > 20*(a1 - a0):
            m = (s0 + s1)/2; stack += [(s0, m, a0, a1), (m, s1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(s0, s1, a0, m), (s0, s1, m, a1)]
    return True

def certify_piece(kind, A, B, sig, d, a_lo, a_hi):
    """kind 'fixed':  w = (1 - u) A + u B, A, B fixed points.
       kind 'moving': w = (1 - u)(w_0(a) + sig d) + u B, B fixed.           u in [0, 1].
       Target: the two inequalities of the window with min(dist^2, dist) at the largest dist on the box."""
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
        if good(g, target): continue
        if (ru < 1e-6 and ra < 2e-6) or count[kind] > NMAX: return False, (u0, u1, a0, a1, str(g), dh)
        eu = absup(Gu)*ru; ea = absup(Ga)*ra
        if not (eu == eu and ea == ea and eu < 1e300 and ea < 1e300): eu, ea = ru, 50*ra
        if eu >= ea:
            m = (u0 + u1)/2; stack += [(u0, m, a0, a1), (m, u1, a0, a1)]
        else:
            m = (a0 + a1)/2; stack += [(u0, u1, a0, m), (u0, u1, m, a1)]
    return True, None

def certify_point(wfix, a_lo, a_hi):
    """Im(e^{-i e} D) >= c dist for e = e1, e2 at the fixed point wfix, for a in [a_lo, a_hi]."""
    stack = [(a_lo, a_hi)]
    while stack:
        a0, a1 = stack.pop(); ac = arb((a0 + a1)/2); ra = (a1 - a0)/2; a = ball((a0 + a1)/2, ra)
        g = Vfun(wfix, ac) - Vfun(w0(ac), ac) + (-2*PIb*I1*(wfix - w0(a)))*ball(0, ra); count['point'] += 1
        if good(g, C*abs(wfix - w0(a)).upper()): continue
        if ra < 1e-6: return False
        m = (a0 + a1)/2; stack += [(a0, m), (m, a1)]
    return True

def box(a_lo, a_hi, e1, eps, mode):               # eps = e2, the angle of the ray; mode 'aim' or 'mid'
    am = (a_lo + a_hi)/2; a = ball(am, (a_hi - a_lo)/2)
    Wm = (-1 + cmath.sqrt(1 + 4*cmath.exp(-2j*math.pi*am)))/2
    if Wm.imag < 0: Wm = -1 - Wm
    w0m = cmath.log(Wm)
    ef = 1j*cmath.exp(1j*math.radians(eps)); E = I1*acb(0, PIb*arb(eps)/180).exp()
    Xf = 1j*math.pi + 0.04*cmath.exp(1j*math.radians(190)); X = cplx(Xf)       # fixed points are the floats themselves
    Y = I1*PIb + arb(0.15)*E
    ROT[0] = acb(0, -PIb*arb(e1)/180).exp(); ROT[1] = acb(0, -PIb*arb(eps)/180).exp()
    ph = math.degrees(cmath.phase(-(1 + 2*Wm)/(1 + Wm)))
    slo = ((eps - ph)/2) % 180; shi = slo + (180 + e1 - eps)/2            # the sector of admissible directions (mod 180)
    df = (Xf - w0m)/abs(Xf - w0m); tha = math.degrees(cmath.phase(df)) % 180
    if tha < slo: tha += 180
    if mode == 'mid' or not (slo + 5 < tha < shi - 5):
        if mode == 'aim': return None, "the direction to X is not inside the sector"
        df = cmath.exp(1j*math.radians((slo + shi)/2))
        if df.imag < 0: df = -df
    d = cplx(df)
    s2 = round(min(0.5*abs(Xf - w0m), 0.3), 6); s1 = 0.25
    Kf = w0m - s1*df; Rf = round(Kf.real + Kf.imag/math.tan(math.radians(30)), 6); R = acb(Rf, 0)
    eta_L = round(2*math.pi*(1 - am) + 1.0, 6); etaL = arb(eta_L)
    uL = (etaL - PIb)/E.imag; U = I1*PIb + uL*E
    w = w0(a)
    # geometry
    lam = lambda z: (z - I1*PIb)/(E/I1)
    geo = [w.imag > 0, w.imag < PIb - arb(8)/100,                    # the saddle in the strip, away from its edge
           (w + arb(s2)*d).imag < PIb, X.imag < PIb, X.real < 0, Y.real < 0, lam(X).real < 0,      # below the cut / left of it; X outside the wedge
           (w - arb(s1)*d).imag > 0, (w - arb(s1)*d).imag < PIb, arb(Rf) > -arb(4)/10,
           arb(eta_L) < 3*PIb - arb(1)/10, uL > arb(0.15), arb(Rf) > 0, 2*PIb*(1 - a)*ROT[1].real > C]
    R_L = up(U.real) + 1e-9
    mu = lo(etaL - 2*PIb*(1 - arb(a_lo)) - arb(math.exp(R_L)*1.000001).asin())
    geo += [R_L <= -0.5, mu*lo(ROT[1].real) >= 0.05]
    if not all(bool(x) for x in geo): return None, "geometry: %s" % ([bool(x) for x in geo],)
    # the core: by the sign of d^2 V'' as far as it goes, the rest of it as part of the neighbouring segments
    if not certify_core(d, -s1, s2, a_lo, a_hi): return None, "core fails"
    for name, kind, A, B, sig in (('ray', 'fixed', U, Y, None), ('Y->X', 'fixed', Y, X, None), ('X<-M', 'moving', None, X, arb(s2)), ('K->R', 'moving', None, R, -arb(s1))):
        okk, info = certify_piece(kind, A, B, sig, d, a_lo, a_hi)
        if not okk: return None, "%s fails at %s" % (name, info)
    if not certify_point(R, a_lo, a_hi): return None, "axis start fails"
    if not certify_point(acb(arb(R_L), etaL), a_lo, a_hi): return None, "left start fails"
    return dict(e1=e1, eps=eps, mode=mode, th=math.degrees(cmath.phase(df)), s1=s1, s2=s2, X=[Xf.real, Xf.imag], R=Rf, eta_L=eta_L, R_L=R_L, mu=mu), None

def main():
    t0 = time.time(); allok = True; table = []
    print("certificate: c = 0.05, a in [%.2f, %.2f] in boxes of width %.2f, windows of angles %s" % (A_LO, A_HI, HBOX, WINDOWS))
    print("window | box | direction of d (deg), how chosen | core s in [-s1, s2] | R (axis) | eta_L | left ray from | mu")
    for (E1, E2) in WINDOWS:
        n = int(round((A_HI - A_LO)/HBOX))
        for k in range(n):
            a_lo = round(A_LO + k*HBOX, 6); a_hi = round(a_lo + HBOX, 6)
            for mode in ('aim', 'mid'):
                info, err = box(a_lo, a_hi, E1, E2, mode)
                if info is not None: break
            if info is None:
                allok = False; print("[%2.0f, %2.0f]  [%.2f, %.2f]  FAIL: %s" % (E1, E2, a_lo, a_hi, err), flush=True); continue
            if k % 5 == 0 or k == n - 1:
                print("[%2.0f, %2.0f]  [%.2f, %.2f]  %.1f %s  [-%.2f, %.3f]  %.3f  %.3f  %.3f  %.2f" % (E1, E2, a_lo, a_hi, info['th'], info['mode'], info['s1'], info['s2'], info['R'], info['eta_L'], info['R_L'], info['mu']), flush=True)
            table.append(dict(a_lo=a_lo, a_hi=a_hi, **info))
    print("boxes evaluated: core %d, fixed segments %d, moving segments %d, points %d;  %.0f s" % (count['core'], count['fixed'], count['moving'], count['point'], time.time() - t0))
    if allok:
        print("CERTIFIED: for both windows and all a in [%.2f, %.2f]: Im(e^{-i e} D) >= 0.05 min(dist^2, dist) on C_a for e = e1 and e = e2" % (A_LO, A_HI))
        json.dump(dict(c=0.05, windows=WINDOWS, boxes=table), open('windows.json', 'w'), indent=0); print("the table of the contours is written to windows.json")
    else:
        print("NOT CERTIFIED")
if __name__ == "__main__":
    main()
