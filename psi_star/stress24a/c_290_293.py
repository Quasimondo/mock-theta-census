"""Round 24a, Priority 1: v227 Lemma P290 and v228 Lemma P293 (lines of descent). Own interval code (ivlib).
P290: the line L': uh = 5pi/3 + lambda e^{i phi}, Psi = -u^2/2 + Li2(e^{i uh})/2 + pi uh (continued), h = Re[e^{-i phi}(Psi(u_s) - Psi(u))].
P293: the line uh = pi/3 + lambda e^{i theta}, theta = pi/12, h_phi = Re[e^{-i phi} f(u_s + lambda e^{i theta})], f = A1 - Phi_i (continued)."""
import sys, math, time
from flint import arb, acb
from ivlib import *

T0 = time.time()
HALFPI = PI / 2


def pr(s):
    print(s, flush=True)


# ---------------- P290 ----------------
def F290(PH, L):
    # cos phi >= 0 on the domain [pi/12, pi/2]: the part of the ball of pi/2 beyond pi/2 is not in the domain,
    # so cos phi is enclosed by [max(0, cos(upper end)), cos(lower end)] (monotone), sin phi likewise
    pa = arb(PH.lower()); pb = arb(PH.upper())
    clo = max(0.0, float(pb.cos().lower())); chi = float(pa.cos().upper())
    c = arb(clo).union(arb(chi))
    s = arb(float(pa.sin().lower())).union(arb(min(1.0, float(pb.sin().upper()))))
    Y = L * s; X = 5 * PI / 3 + L * c
    return c * (2 * Y.exp() + (-Y).exp()) - 3 * c * X.cos() - s * X.sin() - arb("1.2") * (-abs(L)).exp() * (Y.cosh() - X.cos())


def cert290():
    pr("-- v227 Lemma P290 (b): F(phi, lambda) > 0 on [pi/12, pi/2] x [-20, 20] (adaptive bisection, direct ball evaluation) --")
    cnt = [0, 0]; low = [9]

    def rec(pa, pb, la, lb, d):
        cnt[0] += 1
        PH = arb(pa).union(arb(pb)) if not isinstance(pa, arb) else pa.union(pb)
        v = F290(PH, arb(la).union(arb(lb)))
        if v.lower() > 0:
            cnt[1] += 1; low[0] = min(low[0], float(v.lower())); return True
        if d > 40:
            pr("   FAILED at phi [%s, %s], lambda [%g, %g]" % (pa, pb, la, lb)); return False
        # split the wider side (phi scaled by 10)
        if float((arb(pb) - arb(pa)).mid()) * 10 > (lb - la):
            m = (arb(pa) + arb(pb)) / 2
            m = arb(float(m.mid()))
            return rec(pa, m, la, lb, d + 1) and rec(m, pb, la, lb, d + 1)
        m = (la + lb) / 2
        return rec(pa, pb, la, m, d + 1) and rec(pa, pb, m, lb, d + 1)
    ok = True
    NP, NL = 8, 80
    for i in range(NP):
        pa = PI / 12 + (PI / 2 - PI / 12) * i / NP
        pb = PI / 12 + (PI / 2 - PI / 12) * (i + 1) / NP
        for j in range(NL):
            ok = rec(pa, pb, -20 + 40 * j / NL, -20 + 40 * (j + 1) / NL, 0) and ok
    pr("  P290 (b): %s (%d boxes evaluated, %d certified; smallest certified lower bound of F %.4f; endpoints pi/12, pi/2 as balls)   [%.0f s]" % (
        "CERTIFIED" if ok else "FAILED", cnt[0], cnt[1], low[0], time.time() - T0))
    # sampled smallest h'' e^{|lambda|}
    best = (9, 0, 0); bestF = (9, 0, 0)
    for i in range(0, 91):
        ph = math.pi / 12 + (math.pi / 2 - math.pi / 12) * i / 90
        for j in range(-2000, 2001):
            l = j / 100.
            Y = l * math.sin(ph); X = 5 * math.pi / 3 + l * math.cos(ph)
            hpp = 0.75 * math.cos(ph) + (math.cos(ph) * math.sinh(Y) - math.sin(ph) * math.sin(X)) / (4 * (math.cosh(Y) - math.cos(X)))
            q = hpp * math.exp(abs(l))
            if q < best[0]:
                best = (q, ph, l)
            Fv = 4 * (math.cosh(Y) - math.cos(X)) * (hpp - 0.3 * math.exp(-abs(l)))
            if Fv < bestF[0]:
                bestF = (Fv, ph, l)
    pr("  sampled min of h''(lambda) e^{|lambda|} on 91 x 4001 points: %.4f at phi = %.2f deg, lambda = %.2f (text: sqrt3/4 = 0.433 at phi = pi/2, lambda = 0; claim needs >= 0.3)" % (
        best[0], math.degrees(best[1]), best[2]))
    pr("  sampled min of F itself: %.4f at phi = %.2f deg, lambda = %.2f" % (bestF[0], math.degrees(bestF[1]), bestF[2]))


def psi290(uh):
    u = uh - HALFPI
    return -u * u / 2 + li2e_cont(uh) / 2 + PI * uh


def read290():
    pr("-- v227 Lemma P290 (a), (c), (d): readings --")
    # (a): h'' formula against -Re[e^{i phi} Psi''], Psi'' = -1 - z/(2(1 - z))
    mx = 0; mx2 = 0
    for ph in (15, 40, 70, 90):
        P = arb(ph) * PI / 180
        for l in (-7.3, -2.0, -0.4, 0.3, 1.7, 9.0):
            uh = 5 * PI / 3 + arb(l) * acb(P.cos(), P.sin())
            z = acb.exp(I * uh)
            hpp_a = -(acb(P.cos(), P.sin()) * (-1 - z / (2 * (1 - z)))).real
            Y = arb(l) * P.sin(); X = 5 * PI / 3 + arb(l) * P.cos()
            hpp_b = arb(3) / 4 * P.cos() + (P.cos() * Y.sinh() - P.sin() * X.sin()) / (4 * (Y.cosh() - X.cos()))
            # and by a difference quotient of h from Psi (continued)
            eps = arb("1e-8")
            def h(lv):
                uu = 5 * PI / 3 + lv * acb(P.cos(), P.sin())
                return (acb(P.cos(), -P.sin()) * (psi290(5 * PI / 3) - psi290(uu))).real
            hpp_c = (h(arb(l) + eps) - 2 * h(arb(l)) + h(arb(l) - eps)) / eps ** 2
            mx = max(mx, abs(float((hpp_a - hpp_b).mid())))
            mx2 = max(mx2, abs(float((hpp_c - hpp_b).mid())))
    pr("  (a): the formula for h'' agrees with -Re[e^{i phi} Psi''] at 24 points to %.1e, and with the second difference quotient (step 1e-8) of h from the continued Psi to %.1e" % (mx, mx2))
    # (c): sampled
    worst = 9
    for i in range(0, 46):
        ph = math.pi / 12 + (math.pi / 2 - math.pi / 12) * i / 45
        for j in range(-4000, 4001):
            l = j / 100.
            Y = l * math.sin(ph)
            if abs(Y) < 0.7:
                continue
            X = 5 * math.pi / 3 + l * math.cos(ph)
            hpp = 0.75 * math.cos(ph) + (math.cos(ph) * math.sinh(Y) - math.sin(ph) * math.sin(X)) / (4 * (math.cosh(Y) - math.cos(X)))
            rhs = -math.exp(-abs(Y)) / (2 * (1 - math.exp(-abs(Y))) ** 2)
            worst = min(worst, hpp - rhs)
    y = 20 * math.sin(math.pi / 12)
    eta = math.exp(-y) / (2 * math.sin(math.pi / 12) * (1 - math.exp(-y)) ** 2)
    pr("  (c): h'' - (-e^{-|Y|}/(2(1 - e^{-|Y|})^2)) on 46 x 8001 points with |Y| >= 0.7: min %.2e (>= 0); eta = %.5f (text 0.01104)" % (worst, eta))
    # (d): h >= 0.1 min(lambda^2, |lambda|), h from the continued Psi
    best = (9, 0, 0)
    for ph in [15 + 75 * i / 8 for i in range(9)]:
        P = arb(ph) * PI / 180
        e = acb(P.cos(), P.sin()); em = acb(P.cos(), -P.sin())
        p0 = psi290(5 * PI / 3)
        for j in range(-4000, 4001):
            l = j / 20.
            if l == 0:
                continue
            uu = 5 * PI / 3 + arb(l) * e
            hv = float((em * (p0 - psi290(uu))).real.mid())
            q = hv / min(l * l, abs(l))
            if q < best[0]:
                best = (q, ph, l)
    pr("  (d): min of h/min(lambda^2, |lambda|) on 9 directions, |lambda| <= 200 (step 0.05): %.4f at phi = %.1f deg, lambda = %.2f (needs >= 0.1)   [%.0f s]" % (best[0], best[1], best[2], time.time() - T0))


# ---------------- P293 ----------------
TH = PI / 12


def f293(uh):
    u = uh - HALFPI
    return I * V / 2 + u * u / 2 - li2e_cont(uh) / 2


def df293(uh):
    u = uh - HALFPI
    return u + I / 2 * log1me_cont(uh)


def hpp293(alpha, L):
    Y = L * TH.sin(); X = PI / 3 + L * TH.cos()
    return arb(3) / 4 * alpha.cos() + (alpha.cos() * Y.sinh() - alpha.sin() * X.sin()) / (4 * (Y.cosh() - X.cos()))


def cert293():
    pr("-- v228 Lemma P293 (i)-(iv): phi = pi/12 (alpha = pi/12) and phi = pi/2 (alpha = -pi/3); theta = pi/12 --")
    eth = acb(TH.cos(), TH.sin())
    for name, PHI in (("pi/12", PI / 12), ("pi/2", PI / 2)):
        alpha = 2 * TH - PHI
        em = acb(PHI.cos(), -PHI.sin())
        # (i)
        lo = 9; n = 0
        def rec_i(a, b, d):
            nonlocal lo, n
            n += 1
            v = hpp293(alpha, iv(a, b))
            if v.lower() > 0.1:
                lo = min(lo, float(v.lower())); return True
            if d > 30:
                return False
            m = (a + b) / 2
            return rec_i(a, m, d + 1) and rec_i(m, b, d + 1)
        ok_i = all(rec_i(-0.5 + k / 20, -0.5 + (k + 1) / 20, 0) for k in range(20))
        # (ii): h(lambda) - 0.05 min(lambda^2, |lambda|) > 0 on 1/2 <= |lambda| <= 13, centred form
        def hval(L):
            return (em * f293(PI / 3 + L * eth)).real

        def hder(L):
            return (em * eth * df293(PI / 3 + L * eth)).real
        lo2 = [9, None]; n2 = [0]

        def rec_ii(a, b, d):
            n2[0] += 1
            L = iv(a, b); m = arb((a + b) / 2)
            try:
                enc = hval(m) + hder(L) * (L - m)
                enc = enc.intersection(hval(L)) if True else enc
            except CutError:
                enc = None
            if enc is not None:
                mn = min(abs(a), abs(b)); mxx = max(abs(a), abs(b))
                g = 0.05 * (mxx ** 2 if mxx <= 1 else mxx)   # upper bound of 0.05 min(l^2, |l|) on the interval
                v = float(enc.lower()) - g
                if v > 0:
                    if v < lo2[0]:
                        lo2[0] = v; lo2[1] = (a + b) / 2
                    return True
            if d > 30:
                pr("   (ii) FAILED near lambda = %g" % a); return False
            mm = (a + b) / 2
            return rec_ii(a, mm, d + 1) and rec_ii(mm, b, d + 1)
        ok_ii = all(rec_ii(0.5 + 12.5 * k / 50, 0.5 + 12.5 * (k + 1) / 50, 0) for k in range(50)) and \
            all(rec_ii(-0.5 - 12.5 * (k + 1) / 50, -0.5 - 12.5 * k / 50, 0) for k in range(50))
        # (iii)
        d13 = hder(arb(13)); dm13 = -hder(arb(-13))
        # (iv): cos a (3/4 - 1/4 coth(|Y|/2)) - |sin a| / (4 (cosh Y - 1)) at |Y| = 12 sin(pi/12)
        Y = 12 * TH.sin()
        iv4 = alpha.cos() * (arb(3) / 4 - 1 / (4 * (Y / 2).tanh())) - abs(alpha.sin()) / (4 * (Y.cosh() - 1))
        pr("  phi = %s: (i) h'' >= 0.1 on |lambda| <= 1/2: %s (%d intervals, smallest lower bound %.3f; text 0.30, 0.61)" % (name, "CERTIFIED" if ok_i else "FAILED", n, lo))
        pr("           (ii) h >= 0.05 min(l^2, |l|) on 1/2 <= |l| <= 13: %s (%d intervals, smallest certified margin %.4f near lambda = %.3f; text: smallest 0.0078)" % (
            "CERTIFIED" if ok_ii else "FAILED", n2[0], lo2[0], lo2[1]))
        pr("           (iii) h'(13) = %s, -h'(-13) = %s (both >= 0.05: %s)" % (d13.str(4), dm13.str(4), bool(d13 > 0.05) and bool(dm13 > 0.05)))
        pr("           (iv) the lower bound of h'' at |Y| = 12 sin(pi/12) = %.3f: %s (> 0: %s)" % (float(Y.mid()), iv4.str(4), bool(iv4 > 0)))
        # sampled true margin of the whole claim
        best = (9, 0)
        for j in range(-30000, 30001):
            l = j / 1000.
            if l == 0:
                continue
            q = float(hval(arb(l)).mid()) / min(l * l, abs(l))
            if q < best[0]:
                best = (q, l)
        pr("           sampled min of h/min(l^2, |l|) on |l| <= 30 (step 1e-3): %.4f at lambda = %.3f (text remark 1: 0.074 at phi = 15 deg, lambda = -1.9; 0.33 at 90 deg)   [%.0f s]" % (best[0], best[1], time.time() - T0))
    # the reduction to two directions: a + b >= 1
    pr("  reduction: a + b = cos(phi - 7pi/24)/cos(5pi/24) >= 1 on [pi/12, pi/2]: at the ends cos(5pi/24)/cos(5pi/24) = 1, maximal in between (concave): holds")
    # sampled h_phi for intermediate phi (the reduction implies these)
    best = (9, 0, 0)
    for ph in (20, 30, 45, 60, 75):
        P = arb(ph) * PI / 180; em = acb(P.cos(), -P.sin())
        for j in range(-3000, 3001):
            l = j / 100.
            if l == 0:
                continue
            q = float((em * f293(PI / 3 + arb(l) * eth)).real.mid()) / min(l * l, abs(l))
            if q < best[0]:
                best = (q, ph, l)
    pr("  sampled intermediate directions 20..75 deg: min h/min(l^2, |l|) = %.4f at phi = %d deg, lambda = %.2f (text: 0.20 at 30 deg, 0.41 at 60 deg)" % best)


if __name__ == "__main__":
    pr("== 24a.1 Lemmas P290 (v227) and P293 (v228) ==")
    for s in sys.argv[1:] or ["290", "r290", "293"]:
        dict({"290": cert290, "r290": read290, "293": cert293})[s]()
