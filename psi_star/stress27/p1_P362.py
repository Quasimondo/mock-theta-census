# 27, Priority 1: Lemma P362 (v267), Lemma P364 (c) (v269) and Lemma P365 (v270), certified with cert27.
# The contour of v267 §1 for each box of contours.json / high.json / z1.json (only th, eta_L and, for P365, h are taken from
# the tables; all ranges, corners and points are computed here):
#   left ray r + i eta_L | (case B) the ray of zeros i pi + u e, e = i e^{i 60deg}, from height eta_L down to the line |
#   the line w0 + s d (d = e^{i th}) | the real axis from the point where the line arrives  (P362, P364 (c))
#   left ray | the line from height eta_L down to height -h | the ray r - i h  (P365, with the analytic branch of W0)
# Certified: (i) Im D >= 0.05 min(d^2, d), Re D <= 0 on the whole contour (core by d^2 V'', the rest of the line and the ray
# of zeros by mean value boxes, the infinite rays by their first point plus the rate); (ii), (iii) the geometric facts.
import sys, json, math, time
from flint import arb, acb
from cert27 import *

C = 0.05            # the constant of the lemmas; the rays' rate conditions keep 0.05
CONDS = [(0, C), (90, 0)]

def outer(f, a_lo, a_hi, n=1):
    """enclosure of f(a) over [a_lo, a_hi] (f evaluated on the a-ball)"""
    return f(ball(a_lo, a_hi))

def run_box(bx, mode, st, geo):
    a_lo, a_hi = bx["a_lo"], bx["a_hi"]
    analytic = (mode == "P365")
    th = arb(bx["th"]) * PI / 180; d = acb(th.cos(), th.sin())
    etaL = arb(bx["eta_L"]); e = I * acb((PI / 3).cos(), (PI / 3).sin())
    imd = d.imag
    def w0f(a): return saddle(a, analytic)[1]
    # line parameter ranges as functions of an a-ball
    s_bot = lambda ab: -(w0f(ab).imag) / imd if mode != "P365" else (-arb(bx["h"]) - w0f(ab).imag) / imd
    def s_top_A(ab): return (etaL - w0f(ab).imag) / imd
    def s_top_B(ab):
        # w0 + s d = i pi + u e: [Re d, -Re e; Im d, -Im e] (s, u) = (Re(i pi - w0), Im(i pi - w0))
        w0 = w0f(ab); rhs = I * PI - w0
        A11, A12, A21, A22 = d.real, -e.real, d.imag, -e.imag
        det = A11 * A22 - A12 * A21
        s = (rhs.real * A22 - A12 * rhs.imag) / det; u = (A11 * rhs.imag - A21 * rhs.real) / det
        return s, u
    case = bx.get("case", "A")
    if mode == "P365": case = "A"
    if case == "A": s_top = s_top_A
    else: s_top = lambda ab: s_top_B(ab)[0]
    full = ball(a_lo, a_hi)
    S_top_hi = float(s_top(full).upper()); S_bot_lo = float(s_bot(full).lower())
    s_core = 0.45 if mode == "P362" else (0.09 if mode == "P364c" else 1.0)
    s_core = min(s_core, 0.9 * float(s_top(full).lower()), 0.9 * float((-s_bot(full)).lower()))
    # (iii)
    need = {"P362": 0.45, "P364c": 0.09, "P365": 2.2}[mode]
    geo.setdefault("iii", []).append(min(float(s_top(full).lower()), float((-s_bot(full)).lower())) >= need)
    # core
    CONDS = [(0, CC[0]), (90, 0)]
    certify_core(d, -s_core, s_core, a_lo, a_hi, CONDS, st, analytic)
    # the rest of the line, skipping boxes beyond the ranges for every a of the sub-box
    wline = lambda u, a, w0: w0 + u * d
    dwdu = lambda u, a, w0, w0p: d
    dwda = lambda u, a, w0, w0p: w0p
    skip_up = lambda u0, u1, a0, a1: u0 > float(s_top(ball(a0, a1)).upper())
    skip_dn = lambda u0, u1, a0, a1: u1 < float(s_bot(ball(a0, a1)).lower())
    certify_piece(wline, dwdu, dwda, s_core, S_top_hi, a_lo, a_hi, CONDS, st, skip_up, analytic, name="line up")
    certify_piece(wline, dwdu, dwda, S_bot_lo, -s_core, a_lo, a_hi, CONDS, st, skip_dn, analytic, name="line down")
    # the ray of zeros (case B)
    if case == "B":
        u_top = (etaL - PI) / e.imag
        u_int_lo = float(s_top_B(full)[1].lower())
        wray = lambda u, a, w0: I * PI + u * e
        certify_piece(wray, lambda u, a, w0, w0p: e, lambda u, a, w0, w0p: acb(0), u_int_lo, float(u_top.upper()), a_lo, a_hi, CONDS, st,
                      lambda u0, u1, a0, a1: u1 < float(s_top_B(ball(a0, a1))[1].lower()), analytic, name="ray of zeros")
        geo.setdefault("B: line meets the ray at 0 < u < u_top", []).append(bool(s_top_B(full)[1].lower() > 0 and s_top_B(full)[1].upper() < u_top.lower()))
        corner_re = lambda ab: (I * PI + u_top * e).real
    else:
        corner_re = lambda ab: (w0f(ab) + s_top_A(ab) * d).real
    # left ray: first point R_L + i eta_L with R_L >= every corner of the box; R_L <= -0.5 and the rate mu >= C
    RL = float(corner_re(full).upper()) if case == "A" else float((I * PI + ((etaL - PI) / e.imag) * e).real.upper())
    etastar_max = 2 * PI * (1 - arb(a_lo))
    mu = etaL - etastar_max - arb(math.exp(RL)).asin()
    geo.setdefault("left ray: R_L <= -0.5 and mu >= 0.05", []).append(bool(RL <= -0.5 and mu.lower() >= C))
    certify_point(acb(RL, etaL), a_lo, a_hi, CONDS, st, analytic, name="left ray point")
    if mode != "P365":
        # real axis: first point R = lower bound of the arrival point; needs R >= log(1/phi) + and eta* >= C
        R = float((w0f(full) + s_bot(full) * d).real.lower())
        geo.setdefault("real axis: R > log(1/phi) = -0.4812 and eta* >= 0.05", []).append(bool(R > -0.4812 and (2 * PI * (1 - arb(a_hi))).lower() >= C))
        certify_point(acb(R, 0), a_lo, a_hi, CONDS, st, analytic, name="real axis point")
    else:
        h = arb(bx["h"])
        R = float((w0f(full) + s_bot(full) * d).real.lower())
        geo.setdefault("ray r - i h: 0 <= R and h >= 0.05", []).append(bool(R >= 0 and h.lower() >= C))
        certify_point(acb(R, -h), a_lo, a_hi, CONDS, st, analytic, name="ray r - ih point")
    # (ii) geometry
    w0b = w0f(full)
    if mode != "P365":
        geo.setdefault("pi - Im w0 > 1/2", []).append(bool((PI - w0b.imag).lower() > 0.5))
        geo.setdefault("eta_L < 3 pi - 0.1", []).append(bool(etaL.upper() < 3 * float(PI.mid()) - 0.1))
        # the line at height pi has Re < 0 (if it reaches it)
        sp = (PI - w0b.imag) / imd
        if float(s_top(full).upper()) > float(sp.lower()):
            geo.setdefault("line at height pi: Re < 0", []).append(bool((w0b + sp * d).real.upper() < 0))
        lam = lambda w: (rot(60) * (w - I * PI)).real
        if case == "A" and etaL.upper() > float(PI.mid()):
            geo.setdefault("A, eta_L > pi: lambda(corner) < 0", []).append(bool(lam(w0b + s_top_A(full) * d).upper() < 0))
    else:
        geo.setdefault("eta_L < pi - 1.8", []).append(bool(etaL.upper() < float(PI.mid()) - 1.8))

NSUB = 16
CC = [C]
ABORT = [False]

def run(mode, path):
    """each box of the table is cut into NSUB sub-boxes of a (with the box's th, eta_L), because the ball for w0(a) over a
    whole box of width 0.01 is too wide for the geometry and the points (wrapping)"""
    t0 = time.time()
    data = json.load(open(path))
    st = Stats(abort=ABORT[0]); geo = {}
    for bx in data["boxes"]:
        for i in range(NSUB):
            sb = dict(bx); w = (bx["a_hi"] - bx["a_lo"]) / NSUB
            sb["a_lo"] = bx["a_lo"] + i * w; sb["a_hi"] = bx["a_lo"] + (i + 1) * w
            run_box(sb, mode, st, geo)
    print("%s (%s): %d boxes of a (each in %d sub-boxes); %d certified boxes in all; failures: %d %s" % (mode, path, len(data["boxes"]), NSUB, st.n, len(st.fail), st.fail[:3]))
    print("   smallest guaranteed Im D/min(d^2, d) (core: Im(d^2 V'')/2) = %.4f at %s" % (st.minratio, st.where))
    for k, v in geo.items(): print("   %-60s %s (%d boxes)" % (k, all(v), len(v)))
    print("   [%.0f s]" % (time.time() - t0), flush=True)
    return st

def sweep(mode, path):
    """the largest constant c (in steps of 0.01) for which the whole certificate passes: a certified lower bound for the
    smallest value of Im D/min(d^2, d) on the contours (the margin)"""
    import io, contextlib
    lo, hi = 0.05, 1.0
    for _ in range(7):
        mid = round((lo + hi) / 2, 3); CC[0] = mid; ABORT[0] = True
        with contextlib.redirect_stdout(io.StringIO()): st = run(mode, path)
        if st.fail: hi = mid; where = st.fail[0]
        else: lo = mid
    CC[0] = C; ABORT[0] = False
    print("%s: certified with c = %.3f, refused with c = %.3f (first failing box %s)" % (mode, lo, hi, (where,) if hi < 1 else "-"), flush=True)

if __name__ == "__main__":
    which = sys.argv[1:] or ["P362", "P364c", "P365", "sweep"]
    if "sweep" in which:
        sweep("P362", "../v267/contours.json"); sweep("P364c", "../v269/high.json"); sweep("P365", "../v270/z1.json")
        which = [w for w in which if w != "sweep"]
    if "P362" in which: run("P362", "../v267/contours.json")
    if "P364c" in which: run("P364c", "../v269/high.json")
    if "P365" in which: run("P365", "../v270/z1.json")
