"""Round 23b, Priority 1: own certificates for the seven-piece contours of v268 (Lemma P363, c = 0.02) and of the
windows of v269 (Lemma P364 (b), c = 0.05, windows [15, 30] and [30, 60] deg).

Read from the json files of the addenda: per box a_lo, a_hi, the step angle eps (eps'' for a window, and e1 = eps'),
theta, s2, R, eta_L (the numbers the text fixes). X, Y, e, U, s1 = 0.25 are recomputed from the definitions of v268 §1,
and theta, s2, R are compared with their definitions at the middle of the box.

Contour (v268 §1): left ray r + i eta_L (r <= Re U) | U -> Y on the ray of zeros | Y -> X | X -> M(a) = w0 + s2 d |
core w0 + s d, -s1 <= s <= s2 | K(a) = w0 - s1 d -> R | real axis from R.
"""
import sys, json, time, math
import numpy as np
from flint import arb, acb, ctx
from cert import *

T0 = time.time()


def pr(s):
    print(s, flush=True)


def seg(Af, Bf):
    """segment piece between two endpoint functions f(A, sad) -> (value, d/da)"""
    def piece(P, A, sad):
        a0, a1 = Af(A, sad); b0, b1 = Bf(A, sad)
        w = (1 - P) * a0 + P * b0
        return w, b0 - a0, (1 - P) * a1 + P * b1
    return piece


def fixed(z):
    return lambda A, sad: (z, acb(0))


def moving(sig, d):
    return lambda A, sad: (sad.w + sig * d, sad.dw)


def run(boxes, conds, c, label, check_defs=True, prec=64, s2_def=False):
    ctx.prec = prec
    sad_of = lambda A: Saddle(A)
    tot = Stats(); allok = True; bad = []
    for bx in boxes:
        al, ah = bx["a_lo"], bx["a_hi"]
        epsm = arb(bx["eps"]) * PI / 180
        e = I * acb(epsm.cos(), epsm.sin())
        Xp = acb(0, PI) + arb(0.04) * acb((arb(190) * PI / 180).cos(), (arb(190) * PI / 180).sin())
        Yp = acb(0, PI) + arb(0.15) * e
        th = arb(bx["th"]) * PI / 180; d = acb(th.cos(), th.sin())
        s1 = arb(0.25); s2 = arb(bx["s2"]); Rr = arb(bx["R"]); etaL = arb(bx["eta_L"])
        if s2_def:   # s2 as v268 §1 defines it: half the distance from w0 (middle of the box) to X (rounded down to 6 digits)
            sm_ = Saddle(arb((al + ah) / 2))
            s2 = arb(math.floor(float(abs(Xp - sm_.w).mid()) / 2 * 1e6) / 1e6)
        uU = (etaL - PI) / e.imag
        U = acb(0, PI) + uU * e
        A = iv(al, ah)
        st = Stats()
        # definitions at the middle of the box
        if check_defs:
            sm = Saddle(arb((al + ah) / 2))
            v = Xp - sm.w
            thd = math.degrees(math.atan2(float(v.imag.mid()), float(v.real.mid())))
            s2d = float(abs(v).mid()) / 2
            K = sm.w - s1 * d
            Rd = float((K.real + 2 * K.imag * (arb(3).sqrt() / 2)).mid())
            etad = float((2 * PI * (1 - arb((al + ah) / 2)) + 1).mid())
            dev = (abs(thd - bx["th"]), abs(s2d - bx["s2"]), abs(Rd - bx["R"]), abs(etad - bx["eta_L"]))
            if max(dev) > 1e-5:
                bad.append((al, ah, "definitions differ from the json: %s" % (dev,)))
        ok = True
        ok &= certify_core(sad_of, A, d, -0.25, float(s2.upper()), conds, st)
        pieces = [("U-Y", seg(fixed(U), fixed(Yp))), ("Y-X", seg(fixed(Yp), fixed(Xp))),
                  ("X-M", seg(fixed(Xp), moving(s2, d))), ("K-R", seg(moving(-s1, d), fixed(acb(Rr))))]
        for nm, pc in pieces:
            ok &= certify_2d(pc, 0.0, 1.0, al, ah, conds, st, sad_of, name=nm, maxdepth=34)
        ok &= certify_2d(lambda P, Aa, sd: (U, acb(0), acb(0)), 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="U")
        ok &= certify_2d(lambda P, Aa, sd: (acb(Rr), acb(0), acb(0)), 0.0, 0.0, al, ah, conds, st, sad_of, lin=True, name="R")
        # rays
        etas = 2 * PI * (1 - A)
        r0 = U.real
        mu = etaL - etas - r0.exp().asin()
        rays_ok = bool(r0 < -LOGPHI) and bool(Rr > -LOGPHI)
        for rho, cc in conds:
            # the left ray: Im(rho V') <= -k with k = cos(eps) mu for rho = e^{-i eps}, and 0 for rho = -i
            if bool((rho - acb(0, -1)).imag == 0) and bool((rho - acb(0, -1)).real == 0):
                continue
            ce = rho.real   # cos(eps) for rho = e^{-i eps} (rho = 1: 1)
            rays_ok &= bool(ce * mu >= cc) and bool(ce * etas >= cc)
        if not rays_ok:
            bad.append((al, ah, "rays: r0 = %s, mu = %s, eta* = %s" % (r0, mu, etas)))
        # geometry on 8 sub-boxes
        lam = lambda w: (acb(epsm.cos(), -epsm.sin()) * (w - acb(0, PI))).real
        g = dict()
        for k in range(8):
            Ak = iv(al + k * (ah - al) / 8, al + (k + 1) * (ah - al) / 8); sk = Saddle(Ak)
            M = sk.w + s2 * d; K = sk.w - s1 * d
            for nm, val in (("eta_L < 3 pi - 0.1", etaL < 3 * PI - 0.1), ("Im M < pi", M.imag < PI), ("Im X < pi", Xp.imag < PI),
                            ("Im K < pi", K.imag < PI), ("Im K > 0", K.imag > 0), ("Re X < 0", Xp.real < 0), ("Re Y < 0", Yp.real < 0),
                            ("lambda(X) < 0", lam(Xp) < 0), ("|lambda(Y)| ~ 0", abs(lam(Yp)) < 1e-15), ("|lambda(U)| ~ 0", abs(lam(U)) < 1e-15),
                            ("pi - Im w0 > 0.08", PI - sk.w.imag > 0.08), ("Im M > 0", M.imag > 0)):
                g[nm] = g.get(nm, True) and bool(val)
        for nm, v in g.items():
            if not v:
                bad.append((al, ah, nm))
        allok &= ok
        tot.boxes += st.boxes; tot.fail += st.fail
        if st.worst is not None:
            tot.margin(st.worst[0], (al, ah) + st.worst[1])
        pr("  [%.2f, %.2f] eps = %s: %s, %d boxes; r0 = %.3f, mu = %.3f, R = %.3f; worst centre ratio %.3f (%s)%s" % (
            al, ah, bx["eps"] if "e1" not in bx else "[%g, %g]" % (bx["e1"], bx["eps"]), "CERTIFIED" if ok else "FAILED", st.boxes,
            float(r0.mid()), float(mu.mid()), float(Rr.mid()), st.worst[0] if st.worst else float('nan'), st.worst[1][0] if st.worst else "",
            "" if not st.fail else " fails: %s" % st.fail[:2]))
    bs = sorted((b["a_lo"], b["a_hi"]) for b in boxes)
    gaps = [(bs[i][1], bs[i + 1][0]) for i in range(len(bs) - 1) if bs[i][1] != bs[i + 1][0]]
    pr("  cover: [%g, %g], %d boxes, gaps/overlaps: %s" % (bs[0][0], bs[-1][1], len(bs), gaps if gaps else "none"))
    pr("  other failures: %s" % (bad if bad else "none"))
    pr("  total %s: %s, %d boxes, worst centre ratio %.4f at %s   [%.0f s]" % (
        label, "CERTIFIED" if (allok and not bad and not gaps) else "NOT CERTIFIED", tot.boxes, tot.worst[0], tot.worst[1], time.time() - T0))


def sample(boxes, conds_f, per_box=5, step=0.002, s2_def=False):
    """floating-point sampling: min over the contour of min_j Im(rho_j D)/m (conditions with c > 0) and max Re D/m"""
    ctx.prec = 53
    worst = (9, None); worstre = (-9, None)
    for bx in boxes:
        epsm = math.radians(bx["eps"]); e = 1j * complex(math.cos(epsm), math.sin(epsm))
        X = 1j * math.pi + 0.04 * complex(math.cos(math.radians(190)), math.sin(math.radians(190)))
        Y = 1j * math.pi + 0.15 * e
        th = math.radians(bx["th"]); d = complex(math.cos(th), math.sin(th))
        s2 = bx["s2"]; R = bx["R"]; etaL = bx["eta_L"]
        U = 1j * math.pi + (etaL - math.pi) / e.imag * e
        if s2_def:
            sm = Saddle(arb((bx["a_lo"] + bx["a_hi"]) / 2)); wm = complex(float(sm.w.real.mid()), float(sm.w.imag.mid()))
            s2 = math.floor(abs(X - wm) / 2 * 1e6) / 1e6
        for k in range(per_box + 1):
            a = bx["a_lo"] + k * (bx["a_hi"] - bx["a_lo"]) / per_box
            sd = Saddle(arb(a)); w0 = complex(float(sd.w.real.mid()), float(sd.w.imag.mid())); V0 = V(sd.w, arb(a))
            M = w0 + s2 * d; K = w0 - 0.25 * d
            pts = []
            for A_, B_ in ((U, Y), (Y, X), (X, M), (K, R)):
                L = abs(B_ - A_); n = max(2, int(L / step))
                pts += [A_ + (B_ - A_) * j / n for j in range(n + 1)]
            pts += [w0 + s * d for s in np.arange(-0.25, s2, step) if abs(s) > 1e-3]
            pts += [U - r for r in np.arange(0, 30, 0.05)] + [R + r for r in np.arange(0, 30, 0.05)]
            for w in pts:
                D = V(acb(w.real, w.imag), arb(a)) - V0
                Dc = complex(float(D.real.mid()), float(D.imag.mid()))
                dd = abs(w - w0); m = min(dd * dd, dd)
                r1 = min((rho * Dc).imag / m for rho in conds_f)
                if r1 < worst[0]:
                    worst = (r1, (a, w))
                if Dc.real / m > worstre[0]:
                    worstre = (Dc.real / m, (a, w))
    return worst, worstre


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[2] == "sample":
        base = "/home/claude/mock-theta-census/psi_star/"
        if sys.argv[1] == "v268":
            J = json.load(open(base + "v268/contours2.json"))
            wv, wr = sample(J["boxes"], [1])
            pr("-- v268 sampled (6 values of a per box, step 0.002): min Im D/m = %.4f at a = %.4f, w = %s; max Re D/m = %.4f   [%.0f s]" % (wv[0], wv[1][0], wv[1][1], wr[0], time.time() - T0))
        else:
            J = json.load(open(base + "v269/windows.json"))
            for win in ([15.0, 30.0], [30.0, 60.0]):
                bxs = [b for b in J["boxes"] if b["e1"] == win[0] and b["eps"] == win[1]]
                rhos = [complex(math.cos(math.radians(e_)), -math.sin(math.radians(e_))) for e_ in win]
                wv, _ = sample(bxs, rhos)
                pr("-- v269b window %s sampled: min over both angles of Im(e^{-i eps} D)/m = %.4f at a = %.4f, w = %s   [%.0f s]" % (win, wv[0], wv[1][0], wv[1][1], time.time() - T0))
        sys.exit()
    which = sys.argv[1]; prec = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    cc = float(sys.argv[3]) if len(sys.argv) > 3 else None
    base = "/home/claude/mock-theta-census/psi_star/"
    if which == "v268":
        J = json.load(open(base + "v268/contours2.json"))
        c = cc or J["c"]
        pr("-- v268 Lemma P363: own certificate, c = %s, prec %d --" % (c, prec))
        stair = {0.05: 15, 0.10: 20, 0.15: 30, 0.20: 40, 0.25: 50}
        for b in J["boxes"]:
            step = max(k for k in stair if k <= b["a_lo"] + 1e-12)
            if stair[step] != b["eps"]:
                pr("  staircase mismatch at %s: json %s, text %s" % (b["a_lo"], b["eps"], stair[step]))
        run(J["boxes"], [(acb(1), c), (acb(0, -1), 0)], c, "v268", prec=prec)
    elif which == "v269b":
        J = json.load(open(base + "v269/windows.json"))
        c = cc or J["c"]
        for win in ([15.0, 30.0], [30.0, 60.0]):
            bxs = [b for b in J["boxes"] if b["e1"] == win[0] and b["eps"] == win[1]]
            pr("-- v269 Lemma P364 (b), window %s: own certificate, c = %s, prec %d --" % (win, c, prec))
            conds = []
            for epsd in win:
                ee = arb(epsd) * PI / 180
                conds.append((acb(ee.cos(), -ee.sin()), c))
            run(bxs, conds, c, "v269b %s" % win, prec=prec)
            pr("   the same with s2 as defined in v268 §1 (half the distance to X), which the text of v269 refers to:")
            run(bxs, conds, c, "v269b %s, s2 by definition" % win, prec=prec, check_defs=False, s2_def=True)
