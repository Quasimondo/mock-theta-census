"""Round 23b, Priority 1: own certificates for the contours of the v267 shape
(v267 Lemma P362 on [0.30, 0.95]; v269 Lemma P364 (c) on [0.95, 0.99]; v270 Lemma P365 on [0.95, 1]).

From the json files of the addenda only the contour data that the text fixes are read: for each box of a the
direction theta, the height eta_L, the case (A/B) and, for v270, h. Everything else (ranges of s and u, the
corners, the rates, the geometry) is computed here with Arb.

Contour (v267 §1): left ray r + i eta_L | [case B: the ray of zeros i pi + u e, e = e^{i 150 deg}, from the height
eta_L down to the line] | the line w0 + s d, d = e^{i theta} | the real axis (v267, v269c) or, for v270, the line
continued down to the height -h and the ray r - i h.
"""
import sys, json, time
import numpy as np
from flint import arb, acb, ctx
from cert import *

T0 = time.time()


def pr(s):
    print(s, flush=True)


def geometry(A, sad, d, sth, etaL, case, E, mode, h):
    s_of_height = lambda Hgt: (Hgt - sad.w.imag) / sth
    s_bot = s_of_height(-h if mode == "z1" else arb(0))
    if case == "A":
        s_top = s_of_height(etaL)
    else:
        det = d.real * (-E.imag) - (-E.real) * d.imag
        rhs_r = -sad.w.real; rhs_i = PI - sad.w.imag
        s_top = (rhs_r * (-E.imag) - (-E.real) * rhs_i) / det
        u_meet = (d.real * rhs_i - d.imag * rhs_r) / det
        u_top = (etaL - PI) / E.imag
    geo = []
    geo.append(("eta_L < 3 pi - 0.1" if mode != "z1" else "eta_L < pi - 1.8", bool(etaL < 3 * PI - 0.1) if mode != "z1" else bool(etaL < PI - 1.8)))
    geo.append(("pi - Im w0 > 1/2", bool(PI - sad.w.imag > 0.5)))
    smin = 0.45 if mode == "v267" else (0.09 if mode == "high" else 2.2)
    geo.append(("|s| >= %.2f below" % smin, bool(s_bot < -smin)))
    geo.append(("|s| >= %.2f above" % smin, bool(s_top > smin)))
    if case == "B":
        geo.append(("u_meet > 0", bool(u_meet > 0)))
        geo.append(("u_meet < u_top", bool(u_meet < u_top)))
    top_im = sad.w.imag + s_top * sth
    if top_im.upper() > PI.lower():
        Ppi = sad.w + s_of_height(PI) * d
        geo.append(("Re w < 0 where the line crosses Im w = pi", bool(Ppi.real < 0)))
        if case == "A":
            cor = sad.w + s_top * d
            lam = (acb(arb(0.5), -arb(3).sqrt() / 2) * (cor - acb(0, PI))).real
            geo.append(("lambda(corner) <= 0", bool(lam < 0)))
    return geo


def run(boxes, c, mode, prec=64, s_core=0.3):
    ctx.prec = prec
    conds = [(acb(1), c), (acb(0, -1), 0)]
    E = acb(arb(-3).sqrt() / 2 * 0 + arb(-0.5) * (arb(3).sqrt()), arb(0.5))  # e^{i 150 deg} = -sqrt3/2 + i/2
    E = acb(-arb(3).sqrt() / 2, arb(1) / 2)
    tot = Stats(); allok = True; geo_bad = []
    analytic = (mode == "z1")
    sad_of = lambda A: Saddle(A, analytic=analytic)
    for bx in boxes:
        al, ah = bx["a_lo"], bx["a_hi"]
        th = arb(bx["th"]) * PI / 180
        d = acb(th.cos(), th.sin()); sth = th.sin(); cth = th.cos()
        etaL = arb(bx["eta_L"]); case = bx.get("case", "A")
        h = arb(bx.get("h", 0))
        st = Stats()
        A = iv(al, ah)
        sad = sad_of(A)

        def s_of_height(Hgt, sd):
            return (Hgt - sd.w.imag) / sth

        # ---- ranges (over the whole box)
        bottom = -h if mode == "z1" else arb(0)
        s_bot = s_of_height(bottom, sad)
        if case == "A":
            s_top = s_of_height(etaL, sad)
        else:
            # w0 + s d = i pi + u e  ->  s d - u e = i pi - w0
            det = d.real * (-E.imag) - (-E.real) * d.imag
            rhs_r = -sad.w.real; rhs_i = PI - sad.w.imag
            s_top = (rhs_r * (-E.imag) - (-E.real) * rhs_i) / det
            u_meet = (d.real * rhs_i - d.imag * rhs_r) / det
            u_top = (etaL - PI) / E.imag
        # ---- geometry, on 8 sub-boxes of a (the enclosures over a whole box are too wide at [0.45, 0.46])
        geo = {}
        for k in range(8):
            Ak = iv(al + k * (ah - al) / 8, al + (k + 1) * (ah - al) / 8)
            for nm, okg in geometry(Ak, sad_of(Ak), d, sth, etaL, case, E, mode, h):
                geo[nm] = geo.get(nm, True) and okg
        geo = list(geo.items())
        for nm, okg in geo:
            if not okg:
                geo_bad.append((al, ah, nm))
        # ---- core
        ok = True
        ok &= certify_core(sad_of, A, d, -s_core, s_core, conds, st)
        # ---- the line outside the core
        line = lambda P, Aa, sd: (sd.w + P * d, d, sd.dw)
        ok &= certify_2d(line, float(s_bot.lower()), -s_core, al, ah, conds, st, sad_of, name="line-")
        ok &= certify_2d(line, s_core, float(s_top.upper()), al, ah, conds, st, sad_of, name="line+")
        # ---- case B: the ray of zeros
        if case == "B":
            ray = lambda P, Aa, sd: (acb(0, PI) + P * E, E, acb(0))
            ok &= certify_2d(ray, float(u_meet.lower()), float(u_top.upper()), al, ah, conds, st, sad_of, name="ray0")
        # ---- the left ray: first point and rate
        if case == "A":
            def corner(P, Aa, sd):
                st_ = s_of_height(etaL, sd)
                return (sd.w + st_ * d, acb(0), sd.dw - (sd.dw.imag / sth) * d)
            ok &= certify_2d(corner, 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="corner")
            r0 = (sad.w + s_top * d).real
        else:
            U = acb(0, PI) + u_top * E
            pt = lambda P, Aa, sd: (U, acb(0), acb(0))
            ok &= certify_2d(pt, 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="U")
            r0 = U.real
        etas = 2 * PI * (1 - A)
        mu = etaL - etas - r0.exp().asin() if r0.upper() < 0 else arb(-1)
        lr_ok = bool(r0 < -LOGPHI) and bool(mu >= c)
        if not lr_ok:
            geo_bad.append((al, ah, "left ray rate: r0 = %s, mu = %s" % (r0, mu)))
        # ---- the right-hand ray
        if mode == "z1":
            def rpt(P, Aa, sd):
                sb = s_of_height(-h, sd)
                return (sd.w + sb * d, acb(0), sd.dw - (sd.dw.imag / sth) * d)
            ok &= certify_2d(rpt, 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="Rpt")
            r1 = (sad.w + s_bot * d).real
            rr_ok = bool(r1 >= 0) and bool(h >= c) and bool(h <= PI / 2)
            if not rr_ok:
                geo_bad.append((al, ah, "right ray: r1 = %s" % r1))
        else:
            def rpt(P, Aa, sd):
                sb = s_of_height(arb(0), sd)
                ww = sd.w + sb * d
                return (acb(ww.real), acb(0), acb((sd.dw - (sd.dw.imag / sth) * d).real))
            ok &= certify_2d(rpt, 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="Rpt")
            r1 = (sad.w + s_bot * d).real
            rr_ok = bool(r1 > -LOGPHI) and bool(etas >= c)
            if not rr_ok:
                geo_bad.append((al, ah, "real axis: r1 = %s, eta* = %s" % (r1, etas)))
        allok &= ok
        tot.boxes += st.boxes; tot.fail += st.fail
        if st.worst is not None:
            tot.margin(st.worst[0], (al, ah) + st.worst[1])
        pr("  [%.4f, %.4f] case %s: %s, %d boxes; s in [%.3f, %.3f]; r0 = %.3f, mu = %.3f; r1 = %.3f; worst centre Im D/m = %.3f (%s)%s" % (
            al, ah, case, "CERTIFIED" if ok else "FAILED", st.boxes, float(s_bot.mid()), float(s_top.mid()),
            float(r0.mid()), float(mu.mid()), float(r1.mid()), st.worst[0] if st.worst else float('nan'),
            st.worst[1][0] if st.worst else "", "" if not st.fail else " fails: %s" % st.fail[:2]))
    # cover of the a-range
    bs = sorted((b["a_lo"], b["a_hi"]) for b in boxes)
    gaps = [(bs[i][1], bs[i + 1][0]) for i in range(len(bs) - 1) if bs[i][1] != bs[i + 1][0]]
    pr("  cover: [%g, %g], %d boxes, gaps/overlaps: %s" % (bs[0][0], bs[-1][1], len(bs), gaps if gaps else "none"))
    pr("  geometry failures: %s" % (geo_bad if geo_bad else "none"))
    pr("  total: %s, %d boxes, worst centre margin Im D/m = %.4f at %s   [%.0f s]" % (
        "CERTIFIED" if (allok and not geo_bad and not gaps) else "NOT CERTIFIED", tot.boxes, tot.worst[0], tot.worst[1], time.time() - T0))
    return allok and not geo_bad and not gaps


def sample(boxes, mode, per_box=5, step=0.004):
    """floating-point sampling of min Im D/m and max Re D/m along the contours (point evaluations with Arb)"""
    ctx.prec = 53
    E = complex(-3 ** 0.5 / 2, 0.5)
    worst = (9, None); worstre = (-9, None)
    analytic = (mode == "z1")
    for bx in boxes:
        th = bx["th"] * 3.141592653589793 / 180
        d = complex(np.cos(th), np.sin(th)); etaL = bx["eta_L"]; case = bx.get("case", "A"); h = bx.get("h", 0.0)
        for k in range(per_box + 1):
            a = bx["a_lo"] + k * (bx["a_hi"] - bx["a_lo"]) / per_box
            sd = Saddle(arb(a), analytic=analytic)
            w0 = complex(float(sd.w.real.mid()), float(sd.w.imag.mid()))
            V0 = V(sd.w, arb(a))
            sb = ((-h if mode == "z1" else 0.0) - w0.imag) / np.sin(th)
            pts = []
            if case == "A":
                st = (etaL - w0.imag) / np.sin(th)
                corner = w0 + st * d
            else:
                M = np.array([[d.real, -E.real], [d.imag, -E.imag]]); rhs = np.array([-w0.real, np.pi - w0.imag])
                st, um = np.linalg.solve(M, rhs)
                ut = (etaL - np.pi) / E.imag
                pts += [1j * np.pi + u * E for u in np.arange(um, ut, step)]
                corner = 1j * np.pi + ut * E
            pts += [w0 + s * d for s in np.arange(sb, st, step) if abs(s) > 1e-3]
            pts += [corner + r for r in -np.arange(0, 30, 0.05)]
            start = w0 + sb * d
            pts += [start + r for r in np.arange(0, 30, 0.05)]
            for w in pts:
                D = V(acb(w.real, w.imag), arb(a)) - V0
                dd = abs(w - w0); m = min(dd * dd, dd)
                r1 = float(D.imag.mid()) / m; r2 = float(D.real.mid()) / m
                if r1 < worst[0]:
                    worst = (r1, (a, w))
                if r2 > worstre[0]:
                    worstre = (r2, (a, w))
    return worst, worstre


if __name__ == "__main__":
    which = sys.argv[1]; prec = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    cover = float(sys.argv[3]) if len(sys.argv) > 3 else None
    if len(sys.argv) > 4 and sys.argv[4] == "sample":
        import numpy as np
        base = "/home/claude/mock-theta-census/psi_star/"
        fn = dict(v267="v267/contours.json", high="v269/high.json", z1="v270/z1.json")[which]
        J = json.load(open(base + fn))
        wv, wr = sample(J["boxes"], which)
        pr("-- %s: sampled along the contours (5 values of a per box, step 0.004 on the line/ray, 0.05 on the infinite rays to 30): "
           "min Im D/m = %.4f at a = %.4f, w = %s; max Re D/m = %.4f at a = %.4f   [%.0f s]" % (
               which, wv[0], wv[1][0], wv[1][1], wr[0], wr[1][0], time.time() - T0))
        sys.exit()
    base = "/home/claude/mock-theta-census/psi_star/"
    if which == "self":
        for l in selftest():
            pr("  " + l)
    elif which == "v267":
        J = json.load(open(base + "v267/contours.json"))
        pr("-- v267 Lemma P362: own certificate, prec %d, c = %s --" % (prec, cover or J["c"]))
        run(J["boxes"], cover or J["c"], "v267", prec)
    elif which == "high":
        J = json.load(open(base + "v269/high.json"))
        pr("-- v269 Lemma P364 (c): own certificate, prec %d --" % prec)
        run(J["boxes"], J["c"], "high", prec)
    elif which == "z1":
        J = json.load(open(base + "v270/z1.json"))
        pr("-- v270 Lemma P365: own certificate, prec %d --" % prec)
        run(J["boxes"], J["c"], "z1", prec)
