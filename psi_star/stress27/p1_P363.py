# 27, Priority 1: Lemma P363 (v268) and Lemma P364 (b) (v269), certified with cert27.
# Contour of v268 §1 (for P364 (b) with e = i e^{i eps''}), built here from the rule of the text; from the tables only the
# step angle eps (contours2.json) and the windows (windows.json) are taken:
#   X = i pi + 0.04 e^{190deg i}, Y = i pi + 0.15 e, d = direction from w0(middle of the box) to X, s2 = half that distance
#   (for P364 (b) also the version of windows.json with s2 capped at 0.3), s1 = 0.25, R = the point of the real axis seen
#   from w0 - s1 d (middle) in the direction -30 deg, eta_L = eta*(middle) + 1, U = the point of the ray at height eta_L.
#   left ray (r <= Re U) | U -> Y | Y -> X | X -> M(a) = w0 + s2 d | core | K(a) = w0 - s1 d -> R | real axis from R.
# Conditions: P363: Im D >= 0.02 min(d^2, d), Re D <= 0. P364 (b): Im(e^{-i eps'} D), Im(e^{-i eps''} D) >= 0.05 min(d^2, d).
import sys, json, math, time
from flint import arb, acb
from cert27 import *

def build(bx, eps_m, s2_rule=True):
    a_lo, a_hi = bx["a_lo"], bx["a_hi"]; am = arb((a_lo + a_hi) / 2)
    th = arb(eps_m) * PI / 180; e = I * acb(th.cos(), th.sin())
    t190 = arb(190) * PI / 180
    X = I * PI + arb("0.04") * acb(t190.cos(), t190.sin()); Y = I * PI + arb("0.15") * e
    w0m = saddle(am)[1]
    dv = X - w0m; d = dv / abs(dv)
    s2 = abs(dv) / 2 if s2_rule else arb(bx["s2"]); s1 = arb("0.25")
    Km = w0m - s1 * d
    R = Km.real + arb(3).sqrt() * Km.imag
    etaL = 2 * PI * (1 - am) + 1
    U = I * PI + ((etaL - PI) / e.imag) * e
    return dict(e=e, X=X, Y=Y, d=d, s1=s1, s2=s2, R=acb(R), etaL=etaL, U=U, th_deg=float((d.arg() * 180 / PI).mid()))

def run_box(bx, G, conds, st, geo, eps_m, rates):
    """certification on the a-range of bx with the contour G (built from the whole table box)"""
    a_lo, a_hi = bx["a_lo"], bx["a_hi"]
    d, X, Y, U, R, s1, s2 = G["d"], G["X"], G["Y"], G["U"], G["R"], G["s1"], G["s2"]
    certify_core(d, -float(s1.mid()), float(s2.upper()), a_lo, a_hi, conds, st)
    fixed = lambda A, B: (lambda u, a, w0: A + u * (B - A), lambda u, a, w0, w0p: B - A, lambda u, a, w0, w0p: acb(0))
    for (A, B, nm) in ((U, Y, "U->Y"), (Y, X, "Y->X")):
        f, du, da = fixed(A, B)
        certify_piece(f, du, da, 0.0, 1.0, a_lo, a_hi, conds, st, name=nm)
    # moving ends: M(a) -> X and K(a) -> R
    for (sig, B, nm) in ((s2, X, "M->X"), (-s1, R, "K->R")):
        f = lambda u, a, w0, sig=sig, B=B: (w0 + sig * d) + u * (B - (w0 + sig * d))
        du = lambda u, a, w0, w0p, sig=sig, B=B: B - (w0 + sig * d)
        da = lambda u, a, w0, w0p: (1 - u) * w0p
        certify_piece(f, du, da, 0.0, 1.0, a_lo, a_hi, conds, st, name=nm)
    certify_point(U, a_lo, a_hi, conds, st, name="left ray point U")
    certify_point(R, a_lo, a_hi, conds, st, name="real axis point R")
    # rates on the rays
    full = ball(a_lo, a_hi)
    eta_min = 2 * PI * (1 - arb(a_hi)); eta_max = 2 * PI * (1 - arb(a_lo))
    mu = G["etaL"] - eta_max - arb(math.exp(float(U.real.upper()))).asin()
    geo.setdefault("rays: rates %s" % (rates,), []).append(bool(rates_ok(rates, eta_min, mu)))
    geo.setdefault("Re U <= -0.5, R > log(1/phi)", []).append(bool(U.real.upper() <= -0.5 and R.real.lower() > -0.4812))
    # geometry (ii)
    w0b, = (saddle(full)[1],)
    lam = lambda w: (rot(eps_m) * (w - I * PI)).real
    Mb = w0b + s2 * d; Kb = w0b - s1 * d
    geo.setdefault("Im w < pi at M(a), X, K(a)", []).append(bool(Mb.imag.upper() < float(PI.mid()) and X.imag.upper() < float(PI.mid()) and Kb.imag.upper() < float(PI.mid())))
    geo.setdefault("Re X < 0, Re Y < 0, lambda(X) < 0", []).append(bool(X.real.upper() < 0 and Y.real.upper() < 0 and lam(X).upper() < 0))
    geo.setdefault("Im K(a) > 0", []).append(bool(Kb.imag.lower() > 0))
    geo.setdefault("eta_L < 3 pi - 0.1, pi - Im w0 > 0.08", []).append(bool(G["etaL"].upper() < 3 * float(PI.mid()) - 0.1 and (PI - w0b.imag).lower() > 0.08))
    geo.setdefault("w0 inside the core: s2 > 0, s1 > 0", []).append(bool(s2.lower() > 0))
    return G

def rates_ok(rates, eta_min, mu):
    kind, c, e2 = rates
    if kind == "P363": return eta_min.lower() >= c and mu.lower() >= c
    co = (arb(e2) * PI / 180).cos()
    return (co * eta_min).lower() >= c and (co * mu).lower() >= c

NSUB = 8

ABORT = [False]

def run(name, boxes, conds_of, eps_of, rates_of, s2_rule=True):
    t0 = time.time(); st = Stats(abort=ABORT[0]); geo = {}; ths = []
    for bx in boxes:
        G = build(bx, eps_of(bx), s2_rule); ths.append(abs(G["th_deg"] - bx["th"]))
        for i in range(NSUB):
            sb = dict(bx); w = (bx["a_hi"] - bx["a_lo"]) / NSUB
            sb["a_lo"] = bx["a_lo"] + i * w; sb["a_hi"] = bx["a_lo"] + (i + 1) * w
            # the contour is that of the whole box (d, s2, R, eta_L from its middle)
            run_box(sb, G, conds_of(bx), st, geo, eps_of(bx), rates_of(bx))
    print("%s: %d boxes of a (each in %d sub-boxes); %d certified boxes; failures %d %s" % (name, len(boxes), NSUB, st.n, len(st.fail), st.fail[:2]))
    print("   directions d against the table: max |th - th_table| = %.2e deg" % max(ths))
    print("   smallest guaranteed ratio on passing boxes = %s at %s" % (st.minratio, st.where))
    for k, v in geo.items(): print("   %-55s %s (%d)" % (k, all(v), len(v)))
    print("   [%.0f s]" % (time.time() - t0), flush=True)
    return st

def sweep(name, boxes, conds_c, eps_of, s2_rule=True):
    """largest constant c (bisection, 7 steps) with which the pieces, the core and the points pass (rays' rates unchanged)"""
    import io, contextlib
    lo, hi = conds_c[1], 1.0; where = None
    for _ in range(7):
        mid = round((lo + hi) / 2, 3); ABORT[0] = True
        with contextlib.redirect_stdout(io.StringIO()):
            st = run(name, boxes, lambda bx: conds_c[0](bx, mid), eps_of, lambda bx: ("P363", 0.0, 0), s2_rule)
        if st.fail: hi = mid; where = st.fail[0]
        else: lo = mid
    ABORT[0] = False
    print("%s: certified with c = %.3f, refused with c = %.3f (first failing box %s)" % (name, lo, hi, where), flush=True)

if __name__ == "__main__":
    which = sys.argv[1:] or ["P363", "P364b", "sweep"]
    if "sweep" in which:
        c2 = json.load(open("../v268/contours2.json")); w = json.load(open("../v269/windows.json"))
        sweep("P363 margin", c2["boxes"], (lambda bx, c: [(0, c), (90, 0)], 0.02), lambda bx: bx["eps"])
        for e2 in (30.0, 60.0):
            bs = [b for b in w["boxes"] if b["eps"] == e2]
            sweep("P364 (b) margin, window [%g, %g]" % (bs[0]["e1"], e2), bs, (lambda bx, c: [(bx["e1"], c), (bx["eps"], c)], 0.05), lambda bx: bx["eps"])
    c2 = json.load(open("../v268/contours2.json"))
    if "P363" in which:
        run("P363", c2["boxes"], lambda bx: [(0, 0.02), (90, 0)], lambda bx: bx["eps"], lambda bx: ("P363", 0.02, 0))
    w = json.load(open("../v269/windows.json"))
    if "P364b" in which:
        for rule in (True, False):
            run("P364 (b), s2 = %s" % ("half the distance (the rule of v268)" if rule else "windows.json (capped at 0.3)"), w["boxes"],
                lambda bx: [(bx["e1"], 0.05), (bx["eps"], 0.05)], lambda bx: bx["eps"], lambda bx: ("window", 0.05, bx["eps"]), rule)
