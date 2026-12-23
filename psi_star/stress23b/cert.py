"""Round 23b: an own interval certificate for the contours of v267-v270 (python-flint arb/acb).

Notation of v267: V(w) = -w^2/2 - 2 pi i (a-1) w + Li2(-e^w) (principal), W0 the root of W^2 + W = 1/z with
Im W0 > 0 (at a = 1 the continuation 1/phi), w0 = Log W0, D(w) = V(w) - V(w0).

A condition is a list of pairs (rho, c): Im(rho D) >= c m on the contour, m = min(d^2, d), d = |w - w0|.
  v267, v268, v270: (1, c) and (-i, 0)   [Im D >= c m, Re D <= 0]
  v269 (b):          (e^{-i eps'}, c), (e^{-i eps''}, c)

Methods (all rigorous, by Arb balls):
  * core  w0(a) + s d, |s| small:  D = s^2 int_0^1 (1-tau) d^2 V''(w0 + tau s d) dtau, the weights are >= 0 with total 1/2,
          so Im(rho D) >= (s^2/2) min Im(rho d^2 V'') over the segment [w0, w]; boxes in (sigma, a) cover the segment.
  * a 2-parameter piece w(p, a): mean value form  D(p, a) in D(pc, ac) + G_p [-r_p, r_p] + G_a [-r_a, r_a],
          G_p = V'(w) dw/dp,  G_a = V'(w) dw/da - 2 pi i (w - w0(a))   (because d/da V(w0(a); a) = -2 pi i w0),
          enclosed on the box; complex values are fine because the enclosures are rectangles (convex).
          Target: c min(dmax^2, dmax), dmax the upper bound of d on the box (or c dmax for the first point of a ray).
  * the infinite rays: a point certificate at the first point and a rate argument (see ray_* below).
  * branch cuts: log(1 + e^w) and Li2(-e^w) jump on {Re w >= 0, Im w = pi (2k+1)}. Arb does NOT flag a ball that
    straddles the cut: it returns a valid hull of both sides (see selftest), which would make the mean value form
    meaningless. So every w-box is tested against the cut set explicitly (cut_hit) and fails if it meets it.
"""
from flint import arb, acb, ctx
import math

ctx.prec = 64
PI = arb.pi()
I = acb(0, 1)
LOGPHI = (1 + arb(5).sqrt()) / 2
LOGPHI = LOGPHI.log()


def iv(lo, hi):
    return arb(lo).union(arb(hi))


def cut_hit(w):
    """True if the ball w may meet {Re w >= 0, Im w = (2k+1) pi}"""
    re, im = w.real, w.imag
    if re.upper() < 0:
        return False
    lo = float(im.lower()) / math.pi; hi = float(im.upper()) / math.pi
    # odd integers in [lo, hi] (with a little slack for rounding)
    k = math.floor((lo - 1e-9 + 1) / 2)
    while 2 * k + 1 <= hi + 1e-9:
        if 2 * k + 1 >= lo - 1e-9:
            return True
        k += 1
    return False


def _W0_naive(A, analytic, sign=None, br=None):
    z = (2 * PI * I * A).exp()
    rad = 1 + 4 / z
    if analytic:
        if not rad.real > 0:
            raise ValueError("radicand not in the right half plane")
        return (-1 + rad.sqrt()) / 2, 1, 0
    off_cut = lambda u: bool(u.real > 0) or bool(u.imag > 0) or bool(u.imag < 0)   # ball misses (-inf, 0]
    if br is None:
        br = 0 if off_cut(rad) else (1 if off_cut(-rad) else None)
        if br is None:
            raise ValueError("radicand meets both cuts; shrink the box")
    s = rad.sqrt() if br == 0 else I * (-rad).sqrt()
    if sign is None:
        sign = 1 if float(((-1 + s) / 2).imag.mid()) > 0 else -1
    return (-1 + sign * s) / 2, sign, br


def W0(A, analytic=False):
    """W0 on a ball of a. The square root is taken with a branch that is analytic on the ball:
    the principal sqrt if the radicand 1 + 4/z misses (-inf, 0] on the ball, else i sqrt(-(1+4/z));
    the sign of the root is fixed at the midpoint (the two roots never meet: 1 + 4/z != 0), so the same algebraic
    branch is enclosed on the whole ball. The naive enclosure is intersected with the centred form
    W0(a_c) + W0'(ball) [-r, r], W0' = -2 pi i (W0^2 + W0)/(2 W0 + 1). Required: Im W0 > 0 on the ball
    (analytic=True: the branch (-1 + sqrt)/2 with the principal root, Re(1 + 4/z) > 0, for a up to 1)."""
    Wn, sign, br = _W0_naive(A, analytic)
    ac = arb(A.mid())
    Wc, _, _ = _W0_naive(ac, analytic, sign, br)
    Wp = -2 * PI * I * (Wn * Wn + Wn) / (2 * Wn + 1)
    Wr = Wc + Wp * arb(0, float(A.rad()) * 1.0000001)
    re = Wn.real.intersection(Wr.real); im = Wn.imag.intersection(Wr.imag)
    W = acb(re, im)
    if analytic or W.imag > 0:
        return W
    raise ValueError("no root with Im W > 0 certified on the box")


class Saddle:
    def __init__(self, A, analytic=False):
        self.A = A
        self.W = W0(A, analytic)
        self.w = self.W.log()
        self.dw = -2 * PI * I * (self.W + 1) / (2 * self.W + 1)   # w0'(a)


def V(w, a):
    return -w * w / 2 - 2 * PI * I * (a - 1) * w + (-w.exp()).polylog(2)


def V1(w, a):
    return -w - 2 * PI * I * (a - 1) - (1 + w.exp()).log()


def V2(w):
    e = w.exp()
    return -(1 + 2 * e) / (1 + e)


def dist_up(w, w0):
    d = w - w0
    return float((d.real * d.real + d.imag * d.imag).sqrt().upper())


class Stats:
    def __init__(self):
        self.boxes = 0; self.fail = []; self.worst = None; self.cut_tested = 0

    def margin(self, ratio, where):
        if self.worst is None or ratio < self.worst[0]:
            self.worst = (ratio, where)


def check_conds(enc, conds, target_m, st, where, center_val=None, center_m=None):
    """enc: acb enclosure of D on the box; target_m: upper bound of m on the box"""
    ok = True
    for rho, c in conds:
        q = (rho * enc).imag
        if not (q >= c * target_m) if c > 0 else not (q >= 0):
            ok = False
    if ok and center_val is not None and center_m is not None and center_m > 0:
        # observed margin at the box centre: Im D / m (first condition)
        rho, c = conds[0]
        st.margin(float((rho * center_val).imag.mid()) / center_m, where)
    return ok


def certify_core(sad_of, A, d, s_lo, s_hi, conds, st, depth=0, maxdepth=40):
    """Im(rho d^2 V'') >= 2c on w0(A) + [s_lo, s_hi] d, cut-free"""
    st.boxes += 1
    sad = sad_of(A)
    S = iv(s_lo, s_hi)
    w = sad.w + S * d
    good = not cut_hit(w)
    if good:
        h = d * d * V2(w)
        for rho, c in conds:
            q = (rho * h).imag
            if not (q >= 2 * c) if c > 0 else not (q >= 0):
                good = False
    if good:
        return True
    if depth >= maxdepth:
        st.fail.append(("core", float(A.lower()), float(A.upper()), s_lo, s_hi))
        return False
    # split the longer side (in a scaled units)
    if (s_hi - s_lo) >= 4 * float(A.rad()) * 2:
        m = (s_lo + s_hi) / 2
        return certify_core(sad_of, A, d, s_lo, m, conds, st, depth + 1) and certify_core(sad_of, A, d, m, s_hi, conds, st, depth + 1)
    al, ah = float(A.lower()), float(A.upper()); am = (al + ah) / 2
    return certify_core(sad_of, iv(al, am), d, s_lo, s_hi, conds, st, depth + 1) and certify_core(sad_of, iv(am, ah), d, s_lo, s_hi, conds, st, depth + 1)


def certify_2d(piece, p_lo, p_hi, a_lo, a_hi, conds, st, sad_of, lin=False, depth=0, maxdepth=30, name=""):
    """piece(P, A, sad) -> (w ball, dw/dp ball, dw/da ball); P, A are arb balls (points allowed)"""
    st.boxes += 1
    P = iv(p_lo, p_hi); A = iv(a_lo, a_hi)
    sad = sad_of(A)
    w, dwp, dwa = piece(P, A, sad)
    if cut_hit(w):
        good = False
        st.cut_tested += 1
    else:
        Gp = V1(w, A) * dwp
        Ga = V1(w, A) * dwa - 2 * PI * I * (w - sad.w)
        pc = arb((p_lo + p_hi) / 2); ac = arb((a_lo + a_hi) / 2)
        sadc = sad_of(ac)
        wc, _, _ = piece(pc, ac, sadc)
        Dc = V(wc, ac) - V(sadc.w, ac)
        rp = arb(0, (p_hi - p_lo) / 2); ra = arb(0, (a_hi - a_lo) / 2)
        enc = Dc + Gp * rp + Ga * ra
        dmax = dist_up(w, sad.w)
        tm = dmax if lin else min(dmax * dmax, dmax)
        dc = float(abs(complex(float((wc - sadc.w).real.mid()), float((wc - sadc.w).imag.mid()))))
        cm = dc if lin else min(dc * dc, dc)
        good = check_conds(enc, conds, tm, st, (name, (p_lo + p_hi) / 2, (a_lo + a_hi) / 2), Dc, cm)
        if not good:
            contrib_p = float(abs(Gp).upper()) * (p_hi - p_lo)
            contrib_a = float(abs(Ga).upper()) * (a_hi - a_lo)
    if good:
        return True
    if depth >= maxdepth:
        st.fail.append((name, p_lo, p_hi, a_lo, a_hi))
        return False
    try:
        split_p = (contrib_p >= contrib_a) or (p_hi - p_lo) > 0.05 or (a_hi - a_lo) < 1e-5
    except NameError:
        split_p = (p_hi - p_lo) > 0
    if p_hi == p_lo:
        split_p = False
    if a_hi == a_lo:
        split_p = True
    if split_p:
        m = (p_lo + p_hi) / 2
        return (certify_2d(piece, p_lo, m, a_lo, a_hi, conds, st, sad_of, lin, depth + 1, maxdepth, name) and
                certify_2d(piece, m, p_hi, a_lo, a_hi, conds, st, sad_of, lin, depth + 1, maxdepth, name))
    m = (a_lo + a_hi) / 2
    return (certify_2d(piece, p_lo, p_hi, a_lo, m, conds, st, sad_of, lin, depth + 1, maxdepth, name) and
            certify_2d(piece, p_lo, p_hi, m, a_hi, conds, st, sad_of, lin, depth + 1, maxdepth, name))


def selftest():
    out = []
    w = acb(arb(1, 0.05), arb(math.pi, 0.1))
    val = (1 + w.exp()).log()
    out.append("cut self-test: w = 1 + i(pi +- 0.1): cut_hit = %s; Arb log(1+e^w) = %s (a finite hull of both sides, not flagged)" % (cut_hit(w), val))
    w2 = acb(arb(-0.2, 0.1), arb(math.pi, 0.1))
    out.append("               w = -0.2 + i(pi +- 0.1) (left of the branch point): cut_hit = %s" % cut_hit(w2))
    w3 = acb(arb(2, 0.1), arb(3 * math.pi, 0.05))
    out.append("               w = 2 + 3 pi i: cut_hit = %s" % cut_hit(w3))
    # W0 and V'(w0) = 0
    for a in (0.05, 0.3, 0.5, 0.7, 0.99):
        s = Saddle(arb(a))
        out.append("a = %.2f: W0 = %s, |V'(w0)| < %.1e" % (a, s.W.mid(), float(abs(V1(s.w, arb(a))).upper())))
    return out
