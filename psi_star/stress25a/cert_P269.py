# 25a, Priority 1: the certificate of Lemma P269 of v218, (a)-(e), with my own subdivision.
# Own code. f(u) = A1 - Phi_i(u) = iV/2 + u^2/2 - Li2(e^{i uh})/2, uh = u + pi/2.
# Enclosures: python-flint acb evaluated on whole boxes (no Lipschitz constants needed),
# adaptive bisection. Li2 is principal; on G_i and on the ray, arg e^{i uh} = Re uh lies in
# [0.15, 2.2] or Im uh > 0 (asserted on every box), so no box meets the cut [1, inf) of Li2.
# True extremal values are located separately by sampling + refinement in mpmath.
import math, time
import mpmath as mp
from flint import arb, acb, ctx
ctx.prec = 64
PI = arb.pi()
V = arb("1.0149416064096536250212025542745")  # Cl2(pi/3), checked against mpmath below
HALFPI = PI / 2
mp.mp.dps = 30
assert abs(mp.clsin(2, mp.pi / 3) - mp.mpf("1.0149416064096536250212025542745")) < 1e-30

def box(x0, x1, y0, y1):
    return acb(arb((x0 + x1) / 2, (x1 - x0) / 2), arb((y0 + y1) / 2, (y1 - y0) / 2))

def f(u):
    uh = u + HALFPI
    lo = float(uh.real.lower()); hi = float(uh.real.upper())
    # no box meets the cut [1, inf) of Li2: either |w| < 1 (Im uh > 0) or arg w = Re uh in (0.1, 2.3)
    assert float(uh.imag.lower()) > 0 or (0.1 < lo and hi < 2.3), (lo, hi)
    w = (acb(0, 1) * uh).exp()
    return acb(0, V / 2) + u * u / 2 - w.polylog(2) / 2

def fm(u):  # mpmath, for the true extrema
    uh = u + mp.pi / 2
    return 1j * mp.clsin(2, mp.pi / 3) / 2 + u * u / 2 - mp.polylog(2, mp.exp(1j * uh)) / 2

def absl(F):
    return float(F.abs_lower())

# ---------------- (a) boundary of G_i ----------------
XL, XR, YB, YT = -1.42, 0.55, -1.1, 1.0
def seg_cert(P0, P1, thr, depth=0):
    """certify |f| >= thr on the segment P0-P1 (complex floats); return list of (P0, P1, F) pieces"""
    x0, x1 = sorted([P0.real, P1.real]); y0, y1 = sorted([P0.imag, P1.imag])
    F = f(box(x0, x1, y0, y1))
    if absl(F) >= thr and float(F.rad()) < 0.5 * float(abs(F.mid())):
        return [(P0, P1, F)]
    if depth > 40: raise RuntimeError("segment not certified")
    M = (P0 + P1) / 2
    return seg_cert(P0, M, thr, depth + 1) + seg_cert(M, P1, thr, depth + 1)

def part_a():
    corners = [complex(XL, YB), complex(XR, YB), complex(XR, YT), complex(XL, YT), complex(XL, YB)]
    pieces = []
    for k in range(4):
        n = 200
        for j in range(n):
            A = corners[k] + (corners[k + 1] - corners[k]) * j / n
            B = corners[k] + (corners[k + 1] - corners[k]) * (j + 1) / n
            pieces += seg_cert(A, B, 0.3855)
    # winding: each piece's enclosure F avoids 0 and has angular half-width < pi/2 + the
    # continuous arg on the piece stays in the sector of F, so the increment is the principal
    # difference of the endpoint values
    tot = 0.0
    for (A, B, F) in pieces:
        fa, fb = complex(fm(mp.mpc(A))), complex(fm(mp.mpc(B)))
        d = math.atan2((fb / fa).imag, (fb / fa).real)
        tot += d
    # true minimum of |f| on the boundary
    best = (9, None)
    for k in range(4):
        for j in range(4001):
            P = corners[k] + (corners[k + 1] - corners[k]) * j / 4000
            v = abs(fm(mp.mpc(P)))
            if v < best[0]: best = (float(v), P)
    print("(a) |f| >= 0.3855 on the boundary of G_i: CERTIFIED with %d boxes; winding number %.6f (text: 2)" % (len(pieces), tot / (2 * math.pi)))
    print("    true min |f| on the boundary = %.5f at u = %s (text: computed 0.3866, certified 0.3860)" % (best[0], best[1]))

# ---------------- (b) the points ----------------
P_TEXT = (mp.mpf("0.369790446711"), mp.mpf("0.304340200999"))
def part_b():
    xb = acb(-HALFPI + arb("0.19"))
    Fb = f(xb)
    p = acb(arb("0.369790446711"), arb("0.304340200999"))
    Fp = f(p)
    r = abs(Fp); a = Fp.arg()
    ph = p + HALFPI
    print("(b) |f(x_b)| = %s <= 0.3752: %s" % (abs(Fb).str(8), bool(abs(Fb).upper() <= arb("0.3752"))))
    print("    f(p): rho* - 0.375 = %s, theta* - pi/3 = %s (text: both < 1e-9)" % ((r - arb("0.375")).str(5), (a - PI / 3).str(5)))
    print("    p in G_i: %s; Re p^ = %s > pi/3 = %s; arg p^ = %s deg (text 8.91)" % (XL < 0.3698 < XR and YB < 0.3043 < YT, ph.real.str(8), (PI / 3).str(8), (ph.arg() * 180 / PI).str(6)))
    return Fb, Fp

# ---------------- (c) the ray ----------------
def part_c(Fp):
    p = complex(0.369790446711, 0.304340200999); e = complex(math.cos(math.pi / 6), math.sin(math.pi / 6))
    rot55 = (acb(0, -1) * (arb(55) * PI / 180)).exp()
    rot68 = (acb(0, -1) * (arb(68) * PI / 180)).exp()
    def ok(r0, r1):
        P0, P1 = p + r0 * e, p + r1 * e
        F = f(box(min(P0.real, P1.real), max(P0.real, P1.real), min(P0.imag, P1.imag), max(P0.imag, P1.imag)))
        # the box contains the segment
        return absl(F) >= 0.37 and float((rot55 * F).imag.lower()) > 0 and float((rot68 * F).imag.upper()) < 0 and float(F.real.lower()) > 0
    stack = [(14 * k / 700, 14 * (k + 1) / 700) for k in range(700)]; n = 0
    while stack:
        a, b = stack.pop()
        if ok(a, b): n += 1
        elif b - a < 1e-9: raise RuntimeError("ray not certified at r = %g" % a)
        else: stack += [(a, (a + b) / 2), ((a + b) / 2, b)]
    mn, amin, amax = 9, 99, -99
    for k in range(14001):
        r = k * 1e-3
        F = complex(fm(mp.mpc(p + r * e)))
        mn = min(mn, abs(F)); ang = math.degrees(math.atan2(F.imag, F.real)); amin = min(amin, ang); amax = max(amax, ang)
    print("(c) on the ray, 0 <= r <= 14: |f| >= 0.37 and 55 <= arg f <= 68 deg: CERTIFIED with %d boxes" % n)
    print("    true values: min |f| = %.4f, %.2f <= arg f <= %.2f deg (text: certified 0.3738, 59.72..66.52; check of v218: 0.3744, 59.91..66.45)" % (mn, amin, amax))
    # r >= 14: the bound of the text and the actual delta
    pa = abs(p); Vf = float(mp.clsin(2, mp.pi / 3))
    bound = 2 * pa / 14 + (pa**2 + Vf + 0.01) / 14**2
    mx = 0
    for r in [14 * 1.01**k for k in range(400)]:
        u = mp.mpc(p + r * e)
        d = abs(fm(u) / ((r * r / 2) * mp.exp(1j * mp.pi / 3)) - 1)
        mx = max(mx, float(d))
    uh = complex(p + 14 * e) + math.pi / 2
    print("    r >= 14: text bound 2|p|/r + (|p|^2 + V + 0.01)/r^2 at r = 14 is %.5f <= 0.075; actual max |delta| for r >= 14 is %.5f; 1.1 e^{-Im uh} at r = 14: %.1e <= 0.01" % (bound, mx, 1.1 * math.exp(-uh.imag)))
    # |Li2(w)| <= 1.1 |w| for r >= 14, where Im uh >= Im uh(14) (Li2(x)/x increases in x on (0,1))
    w = math.exp(-uh.imag)
    print("    |Li2(w)|/|w| at r = 14 (|w| = %.1e): %.5f (<= 1.1)" % (w, float(mp.polylog(2, w) / w)))

# ---------------- gamma, phi ----------------
def gamma_up(s):  # s an arb interval; upper bound of gamma
    m = (1 + s * s).sqrt()
    g1 = V * s / (2 * m) - V * m / 16
    return max(0.0, float(g1.upper())) + 0.02

def gamma_f(s):
    m = math.sqrt(1 + s * s)
    return max(0.0, float(V.mid()) * s / (2 * m) - float(V.mid()) * m / 16) + 0.02

TH_LO = float((PI / 3).lower()) - 2e-9

# ---------------- (d) the statement K ----------------
TAN20 = math.tan(math.radians(20))
def in_Z_possible(x0, x1, y0, y1):
    # Z: Im uh >= tan 20 Re uh, Im uh = Im u, Re uh = Re u + pi/2; the box meets Z iff at (x0, y1)
    return y1 >= TAN20 * (x0 + math.pi / 2)

def excl(F, s0, s1):
    s = arb((s0 + s1) / 2, (s1 - s0) / 2)
    ph = s.atan()
    g = gamma_up(s)
    A = (acb(0, -1) * ph).exp() * F
    if float(A.real.lower()) - g > 0: return True
    if float(F.real.upper()) < 0: return True
    mlo = min(float(ph.lower()), TH_LO)
    B = (acb(0, -mlo)).exp() * F
    if float(B.imag.upper()) < 0: return True
    return False

def part_d():
    t0 = time.time()
    nbox = 0; nleaf = 0
    stack = []
    N = 40
    for i in range(N):
        for j in range(N):
            x0 = XL + (XR - XL) * i / N; x1 = XL + (XR - XL) * (i + 1) / N
            y0 = YB + (YT - YB) * j / N; y1 = YB + (YT - YB) * (j + 1) / N
            if in_Z_possible(x0, x1, y0, y1):
                stack.append((x0, x1, y0, y1, [(0.4, 8.0)]))
    while stack:
        x0, x1, y0, y1, sig = stack.pop()
        if not in_Z_possible(x0, x1, y0, y1): continue
        F = f(box(x0, x1, y0, y1))   # the whole box, also where it leaves Z (conservative)
        nbox += 1
        rest = []
        for (s0, s1) in sig:
            st = [(s0, s1)]
            while st:
                a, b = st.pop()
                if excl(F, a, b): nleaf += 1; continue
                if b - a > 0.02: st += [(a, (a + b) / 2), ((a + b) / 2, b)]
                else: rest.append((a, b))
        if rest:
            if x1 - x0 < 1e-6: raise RuntimeError("K not certified near u = %g + %gi, sigma %s" % (x0, y0, rest[:3]))
            xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
            for bx in [(x0, xm, y0, ym), (xm, x1, y0, ym), (x0, xm, ym, y1), (xm, x1, ym, y1)]:
                stack.append(bx + (rest,))
    # the true smallest D on a grid (D as defined in the proof of (d))
    def D(Xi, s):
        ph = math.atan(s); g = gamma_f(s)
        a = (Xi * complex(math.cos(ph), -math.sin(ph))).real - g
        m = min(ph, math.pi / 3)
        r, ang = abs(Xi), math.atan2(Xi.imag, Xi.real)
        if m <= ang <= math.pi / 2: d = 0.0
        else:
            # distance to the sector m <= arg <= 90 deg
            def dray(th):
                e = complex(math.cos(th), math.sin(th)); pr = (Xi * e.conjugate()).real
                return abs(Xi) if pr <= 0 else abs(Xi - pr * e)
            d = min(dray(m), dray(math.pi / 2))
        return max(a, d)
    best = (9, None)
    sigs = [0.4 + k * 0.02 for k in range(381)]
    for i in range(0, 198):
        x = XL + (XR - XL) * i / 197
        ylo = TAN20 * (x + math.pi / 2)
        for j in range(0, 61):
            y = ylo + (YT - ylo) * (j / 60) ** 2
            if y > YT: continue
            Xi = complex(fm(mp.mpc(x, y)))
            for s in sigs:
                v = D(Xi, s)
                if v < best[0]: best = (v, (x, y, s))
    print("(d) (K) for u in Z, 0.4 <= sigma <= 8: CERTIFIED with %d u-boxes, %d (box, sigma) leaves [%.0f s]" % (nbox, nleaf, time.time() - t0))
    print("    smallest D on a grid (198 x 61 points of Z, denser at its lower edge, 381 sigma) = %.4f at u = %.3f + %.3fi, sigma = %.2f (text: 0.0502; check of v218: 0.0522)" % (best[0], best[1][0], best[1][1], best[1][2]))

# ---------------- (e) the five inequalities ----------------
def part_e(Fb, Fp):
    rho = abs(Fp); th = Fp.arg()
    def lhs(k, s, x=None):
        ph = s.atan()
        if k == 1: return ((acb(0, -1) * ph).exp() * Fb).real
        if k == 2: return rho * (th - ph).cos()
        if k == 3:
            return None  # handled in part_e (minimum of two cosines)
        if k == 4: return PI**2 / 3 * ph.cos()
        if k == 5:
            Fx = f(acb(x - HALFPI))
            return ((acb(0, -1) * ph).exp() * Fx).real + PI * x * ph.cos()
    need = {1: 0.016, 2: 0.04, 3: 0.03, 4: 0.38, 5: 0.18}
    text = {1: 0.0171, 2: 0.0418, 3: 0.0336, 4: 0.3881, 5: 0.1988}
    for k in range(1, 6):
        stack = [(0.4 + 7.6 * j / 200, 0.4 + 7.6 * (j + 1) / 200) for j in range(200)]
        if k == 5:
            stack = [(a, b, 0.19 + (math.pi / 3 - 0.19) * i / 20, 0.19 + (math.pi / 3 - 0.19) * (i + 1) / 20) for (a, b) in stack for i in range(20)]
        n = 0
        while stack:
            it = stack.pop()
            a, b = it[0], it[1]
            s = arb((a + b) / 2, (b - a) / 2)
            g = gamma_up(s)
            if k == 3:
                ph = s.atan()
                v = min(float((arb(0.37) * (arb(55) * PI / 180 - ph).cos()).lower()), float((arb(0.37) * (arb(68) * PI / 180 - ph).cos()).lower()))
            elif k == 5:
                x = arb((it[2] + it[3]) / 2, (it[3] - it[2]) / 2)
                v = float(lhs(5, s, x).lower())
            else:
                v = float(lhs(k, s).lower())
            if v - g >= need[k]: n += 1; continue
            if b - a < 1e-7: raise RuntimeError("(e%d) not certified at sigma %g" % (k, a))
            m = (a + b) / 2
            if k == 5:
                xm = (it[2] + it[3]) / 2
                stack += [(a, m, it[2], xm), (m, b, it[2], xm), (a, m, xm, it[3]), (m, b, xm, it[3])]
            else:
                stack += [(a, m), (m, b)]
        # true minimum
        best = (9, None)
        Fbc, rh, tc = complex(Fb.mid()), float(rho.mid()), float(th.mid())
        for j in range(7601):
            s = 0.4 + j * 1e-3; ph = math.atan(s); g = gamma_f(s)
            if k == 1: vals = [(Fbc * complex(math.cos(ph), -math.sin(ph))).real]
            elif k == 2: vals = [rh * math.cos(tc - ph)]
            elif k == 3: vals = [0.37 * min(math.cos(math.radians(55) - ph), math.cos(math.radians(68) - ph))]
            elif k == 4: vals = [math.pi**2 / 3 * math.cos(ph)]
            else:
                if j % 10: continue
                vals = []
                for i in range(101):
                    xh = 0.19 + (math.pi / 3 - 0.19) * i / 100
                    Fx = complex(fm(mp.mpf(xh) - mp.pi / 2))
                    vals.append((Fx * complex(math.cos(ph), -math.sin(ph))).real + math.pi * xh * math.cos(ph))
            v = min(vals) - g
            if v < best[0]: best = (v, s)
        print("(e%d) >= gamma + %g: CERTIFIED (%d cells); true min of lhs - gamma = %.4f at sigma = %.3f (text %.4f)" % (k, need[k], n, best[0], best[1], text[k]))
    gm = max((gamma_f(0.4 + j * 1e-4), 0.4 + j * 1e-4) for j in range(76001))
    print("    max gamma = %.4f at sigma = %.3f (text: gamma <= 0.334; check of v218: 0.3330 at 1.834)" % gm)

if __name__ == "__main__":
    t0 = time.time()
    part_a()
    Fb, Fp = part_b()
    part_c(Fp)
    part_e(Fb, Fp)
    part_d()
    print("[%.0f s]" % (time.time() - t0))
