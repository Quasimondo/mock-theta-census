# 27: an interval (ball) arithmetic certifier for the contour lemmas P362-P365 (v267-v270), written for this round
# (the certificate scripts of v267-v270 were read for the regions and quantities, not run or copied).
# D(w) = V(w) - V(w0), V(w) = -w^2/2 - 2 pi i (a-1) w + Li2(-e^w), w0 = Log W0, W0^2 + W0 = e^{-2 pi i a}, Im W0 > 0
# (for a in [0.95, 1] the analytic branch (-1 + (1 + 4 e^{-2 pi i a})^{1/2})/2, which is the principal root there).
# A condition (eps, c) means Im(e^{-i eps} D) >= c min(d^2, d), d = |w - w0|; Re D <= 0 is (90, 0).
# Methods: (1) the core w0 + s d, |s| small: g(s) = int_0^s (s - t) d^2 V''(w0 + t d) dt with nonnegative weights, so
#   Im(e^{-i eps} d^2 V'') >= 2c on the swept set gives Im(e^{-i eps} g) >= c s^2; enclosed on boxes of (t, a).
#   (2) pieces w(u, a): mean value enclosure on boxes B of (u, a): D in D(u_c, a_c) + D_u(B)[-r_u, r_u] + D_a(B)[-r_a, r_a],
#   D_u = V'(w) dw/du, D_a = V'(w) dw/da - 2 pi i (w - w0(a)) (since dV(w0(a); a)/da = -2 pi i w0); target at the largest d.
#   (3) points of the infinite rays: the same in a alone; the rates along the rays are checked separately.
# Boxes are bisected (in the piece parameter or in a) until they pass, down to a minimum width; a box that cannot pass
# is reported as a failure with its location.
import math
from flint import arb, acb, ctx
ctx.prec = 80
PI = arb.pi()
I = acb(0, 1)

def ball(lo, hi):
    lo, hi = arb(lo), arb(hi)
    return arb((lo + hi) / 2, float(((hi - lo) / 2).upper()) * (1 + 1e-12) + 1e-30)

def W0(a, analytic=False):
    """root of W^2 + W = e^{-2 pi i a} with Im W > 0; the square root is taken with its cut away from the values on the box
    (principal root if Re(1 + 4 e^{-2 pi i a}) > 0 at the middle, else i sqrt(-(...)), whose cut is the positive axis)"""
    z1 = (-2 * PI * I * a).exp()
    u = 1 + 4 * z1
    am = arb(float(a.mid())); um = 1 + 4 * (-2 * PI * I * am).exp()
    if analytic or float(um.real) > 0: s = u.sqrt(); sm = um.sqrt()
    else: s = I * (-u).sqrt(); sm = I * (-um).sqrt()
    if analytic: return (-1 + s) / 2
    if float(((-1 + sm) / 2).imag) > 0: return (-1 + s) / 2
    return (-1 - s) / 2

def saddle(a, analytic=False):
    W = W0(a, analytic)
    w0 = W.log()
    w0p = -2 * PI * I * (1 + W) / (1 + 2 * W)
    return W, w0, w0p

def Vp(w, a): return -w - 2 * PI * I * (a - 1) - (1 + w.exp()).log()
def Vpp(w):
    e = w.exp(); return -(1 + 2 * e) / (1 + e)
def V(w, a): return -w * w / 2 - 2 * PI * I * (a - 1) * w + (-(w.exp())).polylog(2)

def rot(eps_deg):
    t = arb(eps_deg) * PI / 180
    return acb(t.cos(), -t.sin())          # e^{-i eps}

class Stats:
    def __init__(self, abort=False): self.n = 0; self.fail = []; self.minratio = None; self.where = None; self.abort = abort
    def note(self, ratio, where):
        if ratio is not None and (self.minratio is None or ratio < self.minratio): self.minratio, self.where = ratio, where

def check_val(Dbox, dmax, conds, st, where):
    """all conditions on an enclosure; returns True if they hold; records the smallest guaranteed ratio for conditions with c > 0"""
    m = min(dmax * dmax, dmax)
    for (eps, c) in conds:
        val = (rot(eps) * Dbox).imag
        if c > 0:
            if not (val.lower() >= c * m): return False
        else:
            if not (val.lower() >= 0): return False
    for (eps, c) in conds:
        if c > 0:
            st.note(float(((rot(eps) * Dbox).imag.lower()) / m), where)
    return True

def certify_core(d, s_lo, s_hi, a_lo, a_hi, conds, st, analytic=False, depth=0, maxdepth=14):
    """Im(e^{-i eps} d^2 V''(w0(a) + s d)) >= 2c on [s_lo, s_hi] x [a_lo, a_hi] (for c = 0: >= 0)"""
    if st.abort and st.fail: return False
    sb = ball(s_lo, s_hi); ab = ball(a_lo, a_hi)
    _, w0, _ = saddle(ab, analytic)
    v = d * d * Vpp(w0 + sb * d)
    ok = True
    for (eps, c) in conds:
        val = (rot(eps) * v).imag
        if not (val.lower() >= 2 * c if c > 0 else val.lower() >= 0): ok = False; break
    if ok:
        st.n += 1
        for (eps, c) in conds:
            if c > 0: st.note(float((rot(eps) * v).imag.lower()) / 2, ("core", s_lo, s_hi, a_lo, a_hi))
        return True
    if depth >= maxdepth:
        st.fail.append(("core", s_lo, s_hi, a_lo, a_hi)); return False
    if (s_hi - s_lo) > 4 * (a_hi - a_lo):
        m = (s_lo + s_hi) / 2
        return certify_core(d, s_lo, m, a_lo, a_hi, conds, st, analytic, depth + 1, maxdepth) & certify_core(d, m, s_hi, a_lo, a_hi, conds, st, analytic, depth + 1, maxdepth)
    m = (a_lo + a_hi) / 2
    return certify_core(d, s_lo, s_hi, a_lo, m, conds, st, analytic, depth + 1, maxdepth) & certify_core(d, s_lo, s_hi, m, a_hi, conds, st, analytic, depth + 1, maxdepth)

def certify_piece(wfun, dwdu, dwda, u_lo, u_hi, a_lo, a_hi, conds, st, skip=None, analytic=False, depth=0, maxdepth=22, name="piece"):
    """wfun(u, a, w0) -> w; dwdu(u, a, w0, w0p), dwda(u, a, w0, w0p); skip(u_lo, u_hi, a_lo, a_hi) -> True if the box is
    not on the contour for any a of it"""
    if st.abort and st.fail: return False
    if skip is not None and skip(u_lo, u_hi, a_lo, a_hi): return True
    ub = ball(u_lo, u_hi); ab = ball(a_lo, a_hi)
    uc = arb((u_lo + u_hi) / 2); ac = arb((a_lo + a_hi) / 2)
    _, w0c, _ = saddle(ac, analytic)
    wc = wfun(uc, ac, w0c)
    Dc = V(wc, ac) - V(w0c, ac)
    _, w0b, w0pb = saddle(ab, analytic)
    wb = wfun(ub, ab, w0b)
    vp = Vp(wb, ab)
    Du = vp * dwdu(ub, ab, w0b, w0pb)
    Da = vp * dwda(ub, ab, w0b, w0pb) - 2 * PI * I * (wb - w0b)
    ru = arb(0, (u_hi - u_lo) / 2 * (1 + 1e-12)); ra = arb(0, (a_hi - a_lo) / 2 * (1 + 1e-12))
    Db = Dc + Du * ru + Da * ra
    dmax = float(abs(wb - w0b).upper())
    if Db.is_finite() and check_val(Db, dmax, conds, st, (name, u_lo, u_hi, a_lo, a_hi)):
        st.n += 1; return True
    if depth >= maxdepth:
        st.fail.append((name, u_lo, u_hi, a_lo, a_hi)); return False
    # split the parameter whose contribution is larger
    cu = float(abs(Du).upper()) * (u_hi - u_lo); ca = float(abs(Da).upper()) * (a_hi - a_lo) if a_hi > a_lo else 0
    if cu >= ca or not math.isfinite(cu):
        m = (u_lo + u_hi) / 2
        return certify_piece(wfun, dwdu, dwda, u_lo, m, a_lo, a_hi, conds, st, skip, analytic, depth + 1, maxdepth, name) & \
               certify_piece(wfun, dwdu, dwda, m, u_hi, a_lo, a_hi, conds, st, skip, analytic, depth + 1, maxdepth, name)
    m = (a_lo + a_hi) / 2
    return certify_piece(wfun, dwdu, dwda, u_lo, u_hi, a_lo, m, conds, st, skip, analytic, depth + 1, maxdepth, name) & \
           certify_piece(wfun, dwdu, dwda, u_lo, u_hi, m, a_hi, conds, st, skip, analytic, depth + 1, maxdepth, name)

def certify_point(P, a_lo, a_hi, conds, st, analytic=False, depth=0, name="point"):
    """a fixed point P (acb, or a function of the a-ball giving a ball) for all a in [a_lo, a_hi], target c |P - w0|"""
    if st.abort and st.fail: return False
    ab = ball(a_lo, a_hi); ac = arb((a_lo + a_hi) / 2)
    Pc = P(ac) if callable(P) else P
    Pb = P(ab) if callable(P) else P
    _, w0c, _ = saddle(ac, analytic); _, w0b, w0pb = saddle(ab, analytic)
    Dc = V(Pc, ac) - V(w0c, ac)
    if callable(P):
        # P(a) moving: dD/da = V'(P) P'(a) - 2 pi i (P - w0); P'(a) enclosed by a difference quotient bound is not rigorous,
        # so moving points are certified as pieces instead (not used)
        raise NotImplementedError
    Da = -2 * PI * I * (Pb - w0b)
    Db = Dc + Da * arb(0, (a_hi - a_lo) / 2 * (1 + 1e-12))
    dmax = float(abs(Pb - w0b).upper())
    # target c d (not c min(d^2, d)): the ray argument needs c |w - w0| at the first point
    ok = True
    for (eps, c) in conds:
        val = (rot(eps) * Db).imag
        if not (val.lower() >= (c * dmax if c > 0 else 0)): ok = False
    if ok:
        st.n += 1
        for (eps, c) in conds:
            if c > 0: st.note(float((rot(eps) * Db).imag.lower()) / min(dmax * dmax, dmax), (name, a_lo, a_hi))
        return True
    if depth >= 12: st.fail.append((name, a_lo, a_hi)); return False
    m = (a_lo + a_hi) / 2
    return certify_point(P, a_lo, m, conds, st, analytic, depth + 1, name) & certify_point(P, m, a_hi, conds, st, analytic, depth + 1, name)
