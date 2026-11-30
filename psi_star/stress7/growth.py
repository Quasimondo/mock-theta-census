"""Priority 1, growth and thresholds (v67 Lemma P27, Theorem 54, remark; v68 Theorem 55 (c), Corollaries I, J;
v69 Lemma P30, Theorem 58 (a)). Precision is raised with 1/eps (the functions are evaluated at R itself, never
through the transformed side)."""
import sys
import time
from core7 import *

KAP = {"W": 5 * PI ** 2 / 12, "m": PI ** 2 / 2, "om": 25 * PI ** 2 / 12, "phi": PI ** 2 / 30}


def dps_for(eps, base=25, rate=3.0):
    return base + int(rate / eps / 2.3)


def fvals(R):
    """W, m(-R) (as (-R;R^2) m(-R) for the bound of P27 and plain for Cor. I), omega(-R), phi0(R), phi1(R)/R"""
    m = frakm(-R)
    p0, p1 = phi01(R)
    return {"W": Wfun(R), "m": m, "om": omega3(-R), "phi0": p0, "phi1/r": p1 / R}


def bounds(rho):
    eps = -mp.log(rho)
    return {"W": mp.exp(2 / eps) + mp.mpf(5) / 4 / (1 - rho) ** 2 * mp.exp((1 + PI ** 2 / 12) / eps),
            "m": mp.mpf(5) / 4 / (1 - rho) ** 2 * mp.exp((mp.mpf(1) / 2 + PI ** 2 / 12) / eps),
            "om": mp.exp(2 / eps) / (1 - rho),
            "phi0": (1 + mp.sqrt(PI / eps)) * mp.exp(mp.log(2) ** 2 / (4 * eps)),
            "phi1/r": (1 + mp.sqrt(PI / eps)) * mp.exp(mp.log(2) ** 2 / (4 * eps))}


def part_a():
    print("(a) radial growth: eps*log|f| on R = e^{-eps} e^{i theta}; and |W|/(|rho+|/4) on the positive radius (v67 remark)")
    thetas = [("0 (R->+1)", 0), ("pi (R->-1)", PI), ("pi/2", PI / 2), ("pi/3", PI / 3), ("2pi/3", 2 * PI / 3), ("pi/4", PI / 4),
              ("3pi/4", 3 * PI / 4), ("4pi/5", 4 * PI / 5)]
    for eps in [mp.mpf(0.2), mp.mpf(0.1), mp.mpf(0.05), mp.mpf(0.025), mp.mpf(0.0125)]:
        mp.mp.dps = dps_for(eps)
        t0 = time.time()
        line = []
        for name, th in thetas:
            R = mp.exp(-eps + I * th)
            v = fvals(R)
            line.append("%s: W %s m %s om %s phi0 %s" % (name, *(mp.nstr(eps * mp.log(abs(v[k])), 4) for k in ("W", "m", "om", "phi0"))))
            if th == 0:
                u = I * eps / PI
                ratio = abs(v["W"]) / (abs(rhoplus(u)) / 4)
        print("   eps = %-7s |W|/(|rho+|/4) at R = e^{-eps}: %s   (pi^2/6 = %s)  [%.0f s, dps %d]" %
              (mp.nstr(eps, 3), mp.nstr(ratio, 12), mp.nstr(PI ** 2 / 6, 5), time.time() - t0, mp.mp.dps))
        for l in line:
            print("      " + l)
        sys.stdout.flush()


def part_b():
    print("\n(b) the bounds of Lemma P27 (W), Corollary I (m(-R)), Corollary J (omega(-R)), Theorem 58 (a) (phi0, phi1/r) on full")
    print("    circles |R| = rho, 120 angles: max |f|/bound and the angle of the maximum (degrees)")
    for rho in [mp.mpf(0.8), mp.mpf(0.9), mp.mpf(0.95), mp.mpf(0.97), mp.mpf(0.98)]:
        eps = -mp.log(rho)
        mp.mp.dps = dps_for(eps)
        t0 = time.time()
        bd = bounds(rho)
        best = {k: (mp.mpf(0), 0) for k in bd}
        rates = {k: mp.mpf(-100) for k in bd}
        for j in range(120):
            th = 2 * PI * j / 120
            R = rho * mp.exp(I * th)
            v = fvals(R)
            for k in bd:
                r = abs(v[k]) / bd[k]
                if r > best[k][0]:
                    best[k] = (r, j * 3)
                rates[k] = max(rates[k], eps * mp.log(abs(v[k])))
        print("   rho = %-5s eps = %-7s %s  [%.0f s]" % (mp.nstr(rho, 3), mp.nstr(eps, 4),
              "  ".join("%s %s at %d deg (max eps log|f| %s)" % (k, mp.nstr(best[k][0], 3), best[k][1], mp.nstr(rates[k], 4)) for k in bd),
              time.time() - t0))
        sys.stdout.flush()


def part_c():
    mp.mp.dps = 30
    print("\n(c) at the cusp 1, u = 1 - 1/w (left sides computed at u itself):")
    print("    Lemma P28: |s^h(R)| / (1/2 e^{-pi/6} |w|^{1/2} e^{5 pi Y/12}) >= 1 (claimed for Im w >= 1, all Re w);")
    print("    Theorem 55 (c): |y_{lam,sig}| / (2 8^{-delta} 2^{-12 lam} |w|^{1/2} e^{pi e Y}) -> 1; Z vs -2^{-12} e^{-2 pi i w}")
    for w in [1j, 0.5 + 1j, -0.5 + 1j, 3 + 1j, -7 + 1j, 0.2 + 1.5j, 2j, 0.3 + 4j, 6j]:
        w = mp.mpc(w)
        u = 1 - 1 / w
        Y = mp.im(w)
        p28 = abs(sh(u)) / (mp.exp(-PI / 6) / 2 * mp.sqrt(abs(w)) * mp.exp(5 * PI * Y / 12))
        cs = []
        for lam, sg in ((-mp.mpf(1) / 6, -1), (-mp.mpf(1) / 8, -1), (mp.mpf(2) / 3, -1), (mp.mpf(3) / 10, 1), (-mp.mpf(2) / 5, 1)):
            d = 0 if sg == 1 else 1
            e = d - mp.mpf(1) / 4 + 2 * lam
            pred = 2 * mp.power(8, -d) * mp.power(2, -12 * lam) * mp.sqrt(abs(w)) * mp.exp(PI * e * Y)
            cs.append(mp.nstr(abs(ylam(u, lam, sg)) / pred, 6))
        zc = Zf(u) / (-mp.power(2, -12) * mp.exp(-2 * PI * I * w))
        print("   w = %-10s P28 ratio %-9s (>= 1?)  55(c) ratios %s  Z ratio %s" % (mp.nstr(w, 3), mp.nstr(p28, 5), ", ".join(cs), mp.nstr(zc, 6)))
        sys.stdout.flush()


def part_d():
    print("\n(d) the thresholds: |Z^d s^h| on the radius to R = -1 (w = iY, Y = pi/eps) against the prediction")
    print("    2^{-12d} |w|^{1/2} e^{pi(5/12 + 2d) Y} (Lemma P28 and Z), and off the radius (w = 0.5 + iY, w = 3 + iY)")
    for eps in [mp.mpf(0.4), mp.mpf(0.2), mp.mpf(0.1), mp.mpf(0.05)]:
        mp.mp.dps = 30
        Y = PI / eps
        out = []
        for x in (0, mp.mpf(0.5), 3):
            w = x + I * Y
            u = 1 - 1 / w
            s, Z = sh(u), Zf(u)
            for d in (0, 1, 3):
                pred = mp.power(2, -12 * d) * mp.sqrt(abs(w)) * mp.exp(PI * (mp.mpf(5) / 12 + 2 * d) * Y)
                out.append("x=%s d=%d %s" % (mp.nstr(x, 2), d, mp.nstr(abs(Z ** d * s) / pred, 6)))
        print("   eps = %-5s (Y = %-6s): %s" % (mp.nstr(eps, 3), mp.nstr(Y, 4), "  ".join(out)))
        sys.stdout.flush()


def part_e():
    print("\n(e) W, m(-R), omega(-R), phi0 on the radius to R = -1, further in: y log|f| with R = -e^{-pi y} (v67: 0.143 at y = 0.025)")
    for y in [mp.mpf(0.05), mp.mpf(0.025), mp.mpf(0.0125), mp.mpf(0.00625), mp.mpf(0.003125)]:
        eps = PI * y
        mp.mp.dps = dps_for(eps, rate=1.0)
        t0 = time.time()
        R = -mp.exp(-eps)
        v = fvals(R)
        p0, p1 = v["phi0"], v["phi1/r"]
        print("   y = %-9s W %-10s m %-10s om %-10s phi0 %-10s phi1/r %-10s |W| = %s  [%.0f s, dps %d]" %
              (mp.nstr(y, 4), *(mp.nstr(y * mp.log(abs(v[k])), 5) for k in ("W", "m", "om", "phi0", "phi1/r")),
               mp.nstr(abs(v["W"]), 5), time.time() - t0, mp.mp.dps))
        sys.stdout.flush()


def part_f():
    mp.mp.dps = 30
    print("\n(f) Lemma P30 (v69) at u = 1 - 1/w: u-generator and ut against kappa^ U (-18 q^{11/60}, -6 q^{-1/60}), (-24 q^{11/60}, ~0)")
    S = Smat5()
    Um = -mp.diag([mp.exp(22 * PI * I / 60), mp.exp(-2 * PI * I / 60)]) * S
    for w in [1j, 0.4 + 1j, 2j, 0.3 + 3j, -0.5 + 5j]:
        w = mp.mpc(w)
        u = 1 - 1 / w
        kh = mp.exp(-3 * PI * I / 8) * mp.sqrt(-I * w) * mp.sqrt(2)
        qa = lambda a: mp.exp(2 * PI * I * w * a)
        v0, v1, ug, ut = gens(u)
        pu = kh * Um * mp.matrix([-18 * qa(mp.mpf(11) / 60), -6 * qa(-mp.mpf(1) / 60)])
        pt = kh * Um * mp.matrix([-24 * qa(mp.mpf(11) / 60), 0])
        cu = Um.T.conjugate() * ug / kh
        ct = Um.T.conjugate() * ut / kh
        print("   w = %-10s u coords / q-power: %s, %s   ut: %s, %s/q^{59/60}" %
              (mp.nstr(w, 3), mp.nstr(cu[0] / qa(mp.mpf(11) / 60), 6), mp.nstr(cu[1] / qa(-mp.mpf(1) / 60), 6),
               mp.nstr(ct[0] / qa(mp.mpf(11) / 60), 6), mp.nstr(ct[1] / qa(mp.mpf(59) / 60), 6)))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e, "f": part_f}[sys.argv[1]]()
