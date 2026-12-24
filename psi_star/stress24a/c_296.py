"""Round 24a, Priority 1: v229 Lemma P296. psi0 = arctan(5/2), gamma0 = 0.39, v0 = gamma0 e^{i psi0}.
Own code: Newton + interval Newton for P+-, the rays Gamma+ = P+ + r e^{i psi0}, Gamma- = P- - r e^{i psi0},
g(r) = Re[e^{-i phi}(f(u) - v0)] at phi = psi0 and pi/2 with f continued (ivlib li2e_cont), and a traced reading of (a)."""
import math, cmath, time
from flint import arb, acb, ctx
import ivlib
from ivlib import *

T0 = time.time()
HALFPI = PI / 2


def pr(s):
    print(s, flush=True)


def f(u):
    return I * V / 2 + u * u / 2 - li2e_cont(u + HALFPI) / 2


def df(u):
    return u + I / 2 * log1me_cont(u + HALFPI)


PSI0 = arb(5) / 2
PSI0 = PSI0.atan()
EP = acb(PSI0.cos(), PSI0.sin())
G0 = arb("0.39")
V0 = G0 * EP


def newton_points():
    out = []
    old = ctx.prec
    ctx.prec = 220
    psi0 = (arb(5) / 2).atan(); ep = acb(psi0.cos(), psi0.sin()); v0 = arb("0.39") * ep
    pi = arb.pi(); halfpi = pi / 2; Vv = acb.polylog(acb.exp(acb(0, 1) * pi / 3), 2).imag
    def ff(u):
        uh = u + halfpi
        return acb(0, 1) * Vv / 2 + u * u / 2 - acb.polylog(acb.exp(acb(0, 1) * uh), 2) / 2
    def dff(u):
        uh = u + halfpi
        return u + acb(0, 1) / 2 * acb.log(1 - acb.exp(acb(0, 1) * uh))
    for guess in (complex(1.929986432176, 0.374690687491), complex(0.151106926803, -0.168042783355)):
        m = acb(guess.real, guess.imag) - halfpi
        for _ in range(12):
            m = m - (ff(m) - v0) / dff(m)
        m = acb(m.real.mid(), m.imag.mid())
        rad = arb("1e-40")
        B = acb(arb(m.real, rad), arb(m.imag, rad))
        N = m - (ff(m) - v0) / dff(B)
        inside = bool(B.real.contains(N.real)) and bool(B.imag.contains(N.imag))
        out.append((m, inside, N))
    ctx.prec = old
    return out


def block_b():
    pr("-- v229 Lemma P296 (b): P+- by Newton and the interval Newton operator (radius 1e-40, 220 bits) --")
    pts = newton_points()
    res = []
    for name, (m, inside, N) in zip(("P+", "P-"), pts):
        mh = m + arb.pi() / 2
        d1 = abs(float((acb(mh.real.mid(), mh.imag.mid()) * acb(PSI0.cos(), -PSI0.sin())).imag.mid()))
        d2 = abs(float(((acb(mh.real.mid(), mh.imag.mid()) - 2 * PI) * acb(PSI0.cos(), -PSI0.sin())).imag.mid()))
        inG = (-1.54 <= float(m.real.mid()) <= 0.75) and (-1.2 <= float(m.imag.mid()) <= 1.2)
        pr("  %s: uh = %.12f %+.12fi; N(B) in B: %s; in G'': %s; distance from e^{i psi0}R %.4f, from 2pi + e^{i psi0}R %.4f" % (
            name, float(mh.real.mid()), float(mh.imag.mid()), inside, inG, d1, d2))
        res.append(acb(m.real.mid(), m.imag.mid()))
    pr("  text: P^+ = 1.929986432176 + 0.374690687491i, P^- = 0.151106926803 - 0.168042783355i; distances 1.6528, 0.2027, > 4")
    return res


def block_c(Pp, Pm):
    pr("-- v229 Lemma P296 (c): g(r) = Re[e^{-i phi}(f(u) - v0)] >= 0.01 r on the two rays, phi = psi0 and pi/2 --")
    for rname, P, sgn in (("Gamma+", Pp, 1), ("Gamma-", Pm, -1)):
        dirn = sgn * EP
        for pname, PHI in (("psi0", PSI0), ("pi/2", PI / 2)):
            em = acb(PHI.cos(), -PHI.sin())

            def g(R):
                return (em * (f(P + R * dirn) - V0)).real

            def dg(R):
                return (em * df(P + R * dirn) * dirn).real
            # (i) g' >= 0.05 on [0, 0.15]
            lo1 = [9]; n = [0]

            def rec1(a, b, d):
                n[0] += 1
                v = dg(iv(a, b))
                if v.lower() > 0.05:
                    lo1[0] = min(lo1[0], float(v.lower())); return True
                if d > 30: return False
                m = (a + b) / 2
                return rec1(a, m, d + 1) and rec1(m, b, d + 1)
            ok1 = all(rec1(0.15 * k / 10, 0.15 * (k + 1) / 10, 0) for k in range(10))
            # (ii) g(r) > 0.01 r on [0.15, 6], centred form
            lo2 = [9, 0]

            def rec2(a, b, d):
                n[0] += 1
                R = iv(a, b); m = arb((a + b) / 2)
                enc = (g(m) + dg(R) * (R - m)).intersection(g(R))
                v = float((enc - arb("0.01") * arb(b)).lower())
                if v > 0:
                    if v < lo2[0]: lo2[0] = v; lo2[1] = (a + b) / 2
                    return True
                if d > 30:
                    pr("   (ii) FAILED near r = %g" % a); return False
                mm = (a + b) / 2
                return rec2(a, mm, d + 1) and rec2(mm, b, d + 1)
            ok2 = all(rec2(0.15 + 5.85 * k / 40, 0.15 + 5.85 * (k + 1) / 40, 0) for k in range(40))
            d6 = dg(arb(6))
            # sampled
            mg = (9, 0); mdg = (9, 0)
            for k in range(1, 6001):
                r = k / 1000.
                gv = float(g(arb(r)).mid()) / r
                if gv < mg[0]: mg = (gv, r)
                dv = float(dg(arb(r)).mid())
                if dv < mdg[0]: mdg = (dv, r)
            pr("  %s, phi = %s: (i) g' > 0.05 on [0, 0.15]: %s (low %.3f); (ii) g > 0.01 r on [0.15, 6]: %s (margin %.4f near r = %.2f); (iii) g'(6) = %s; %d intervals" % (
                rname, pname, "CERT" if ok1 else "FAIL", lo1[0], "CERT" if ok2 else "FAIL", lo2[0], lo2[1], d6.str(4), n[0]))
            pr("      sampled (r step 1e-3, r <= 6): min g/r = %.4f at r = %.3f; min g' = %.4f at r = %.3f" % (mg[0], mg[1], mdg[0], mdg[1]))
    # (iv)
    a_lo = 2 * PSI0 - PI / 2
    pr("  (iv): alpha = 2 psi0 - phi in [%.1f, %.1f] deg (text [46.4, 68.2]); cos psi0 (3/4 - 1/4 coth 2) - 1/(4(cosh 4 - 1)) = %s (text 0.173)" % (
        float((a_lo * 180 / PI).mid()), float((PSI0 * 180 / PI).mid()),
        (PSI0.cos() * (arb(3) / 4 - 1 / (4 * arb(2).tanh())) - 1 / (4 * (arb(4).cosh() - 1))).str(4)))
    for rname, P, sgn in (("Gamma+", Pp, 1), ("Gamma-", Pm, -1)):
        uh6 = P + HALFPI + 6 * sgn * EP
        pr("      %s: |Im uh| at r = 6: %.3f (text >= 5.74)" % (rname, abs(float(uh6.imag.mid()))))
    pr("  (iv) uses cos(alpha) >= cos(psi0) = 0.371 (alpha <= psi0 = 68.2 deg) and |sin alpha| <= 1; |Im uh| >= 4 is what it needs, so 5.739 against the stated 5.74 is a rounding slip without effect")


def block_a():
    pr("-- v229 Lemma P296 (a): the lifts u+-([0, v0]), traced (reading; the proof rests on (K) and (f) of Lemma P285) --")
    x0 = -math.pi / 6
    v0 = 0.39 * cmath.exp(1j * math.atan(2.5))
    def fn(u):
        return complex(f(acb(u.real, u.imag)).mid()) if False else fnum_c(u)
    out = []
    for sgn in (1, -1):
        sp = (math.sqrt(3) / 2) ** 0.5 * cmath.exp(1j * math.pi / 12)
        mind = 9; minIm = 9; maxIm = -9; mind2 = 9
        u = None
        for k in range(1, 2001):
            t = k / 2000.
            s = sgn * cmath.sqrt(2 * t * v0)
            if u is None:
                u = x0 + s / sp
            for _ in range(30):
                fu, du = fd_c(u)
                u = u - (fu - s * s / 2) / du
            uh = u + math.pi / 2
            ell = abs((uh * cmath.exp(-1j * math.atan(2.5))).imag)
            ell2 = abs(((uh - 2 * math.pi) * cmath.exp(-1j * math.atan(2.5))).imag)
            mind = min(mind, ell); mind2 = min(mind2, ell2)
            minIm = min(minIm, u.imag); maxIm = max(maxIm, u.imag)
        out.append(u)
        pr("  u%s: 2000 points; min distance from e^{i psi0}R %.4f (>= 0.004), from 2pi + e^{i psi0}R %.3f (>= 0.17); Im u in [%.4f, %.4f]; end point uh = %.6f %+.6fi" % (
            "+" if sgn > 0 else "-", mind, mind2, minIm, maxIm, (u + math.pi / 2).real, (u + math.pi / 2).imag))
    return out


import mpmath
Vf = float(V.mid())


def fd_c(u):
    uh = u + math.pi / 2
    z = cmath.exp(1j * uh)
    if uh.imag < 0 and (uh.real <= 0 or uh.real >= 2 * math.pi):
        raise ValueError("off the strip")
    L2 = complex(mpmath.polylog(2, z))
    fu = 1j * Vf / 2 + u * u / 2 - L2 / 2
    du = u + 0.5j * cmath.log(1 - z)
    return fu, du


def fnum_c(u):
    return fd_c(u)[0]


if __name__ == "__main__":
    pr("== 24a.1 Lemma P296 (v229) ==")
    Pp, Pm = block_b()
    block_a()
    block_c(Pp, Pm)
    pr("  [%.0f s]" % (time.time() - T0))
