"""Priority 2 (v71, v70): the rates and constants of Theorem 62, Theorem 61 at large |Re w|, and a numerical search for
the solution space of the homogeneous law (H_F) of v70 (Theorems 59, 60). Own code: W, m, omega, phi from round 7
(stress7/core7.py), the left sides always evaluated at R itself."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress7"))
from core7 import *      # noqa: F401,F403,E402

PHI = (mp.sqrt(5) - 1) / 2       # the phi of v71, v74 (not the golden ratio itself)


def dps_for(eps, rate):
    return 25 + int(rate / eps / 2.3)


def part_a():
    print("(a) W(-e^{-eps}) e^{-pi^2/(20 eps)}/C, C = sqrt2 phi/5^{1/4} = 0.5845, phi = (sqrt5 - 1)/2 (v71, v74): ratio, and Richardson")
    print("    extrapolation of log(ratio)/eps to eps = 0 (v74: b1 = 3/5 - 17 sqrt5/40 = -0.350329)")
    C = mp.sqrt(2) * PHI / mp.power(5, mp.mpf(1) / 4)
    eps_list = [mp.mpf(0.4) / 2 ** k for k in range(8)]
    vals = []
    for eps in eps_list:
        mp.mp.dps = dps_for(eps, 0.6)
        t0 = time.time()
        R = -mp.exp(-eps)
        Wv = Wfun(R)
        ratio = Wv * mp.exp(-PI ** 2 / (20 * eps)) / C
        vals.append(mp.log(mp.re(ratio)) / eps)
        print("   eps = %-12s ratio %-22s Im/Re %-9s log(ratio)/eps %s  [%.0f s, dps %d]" % (mp.nstr(eps, 6), mp.nstr(mp.re(ratio), 16),
              mp.nstr(mp.im(ratio) / mp.re(ratio), 2), mp.nstr(vals[-1], 12), time.time() - t0, mp.mp.dps))
        sys.stdout.flush()
    mp.mp.dps = 30
    b1 = mp.mpf(3) / 5 - 17 * mp.sqrt(5) / 40
    # log(ratio)/eps = b1 + c2 eps + c3 eps^2 + ... (log(1 + b1 e + b2 e^2) / e = b1 + (b2 - b1^2/2) e + ...): Richardson in h = 2
    T = [list(vals)]
    for k in range(1, 5):
        prev = T[-1]
        T.append([(2 ** k * prev[i + 1] - prev[i]) / (2 ** k - 1) for i in range(len(prev) - 1)])
    for k, row in enumerate(T):
        print("   Richardson order %d: %s" % (k, ", ".join(mp.nstr(v, 10) for v in row[-3:])))
    print("   b1 (v74) = %s; last Richardson value - b1 = %s" % (mp.nstr(b1, 10), mp.nstr(T[-1][-1] - b1, 3)))
    c2 = (T[1][-1] - T[2][-1])
    # second term: (log(ratio)/eps - b1)/eps -> c2 = b2 - b1^2/2
    second = [(v - b1) / e for v, e in zip(vals, eps_list)]
    S = [list(second)]
    for k in range(1, 4):
        prev = S[-1]
        S.append([(2 ** k * prev[i + 1] - prev[i]) / (2 ** k - 1) for i in range(len(prev) - 1)])
    print("   (log(ratio)/eps - b1)/eps -> b2 - b1^2/2: raw %s; Richardson %s" % (", ".join(mp.nstr(v, 8) for v in second[-3:]),
          ", ".join(mp.nstr(row[-1], 10) for row in S)))


def part_b():
    print("\n(b) W at R = +1: delta = |W(e^{-eps})/(rho+/4) - 1| against e^{-1.1/eps} (v71 Thm 62): -eps log delta")
    for eps in [mp.mpf(2), mp.mpf(1.5), mp.mpf(1), mp.mpf(0.7), mp.mpf(0.5), mp.mpf(0.35), mp.mpf(0.25), mp.mpf(0.18),
                mp.mpf(0.12), mp.mpf(0.08), mp.mpf(0.05), mp.mpf(0.03), mp.mpf(0.02)]:
        mp.mp.dps = dps_for(eps, 3)
        R = mp.exp(-eps)
        u = I * eps / PI
        d = abs(Wfun(R) / (rhoplus(u) / 4) - 1)
        print("   eps = %-6s delta = %-12s -eps log delta = %-12s -eps log(delta/sqrt(eps)) = %-12s (pi^2/6 = 1.6449)" % (mp.nstr(eps, 3), mp.nstr(d, 6), mp.nstr(-eps * mp.log(d), 8), mp.nstr(-eps * mp.log(d / mp.sqrt(eps)), 8)))
        sys.stdout.flush()


def part_c():
    print("\n(c) the other rows of Theorem 62 on the radii: m(-R) at +1 against -(1/4)(pi/eps)^{1/2} e^{-eps/8} e^{pi^2/(8 eps)};")
    print("    m(-R) at -1 in (0, 1); omega(-R) at +1 in (0, 1 + (pi/(8 eps))^{1/2}); eps log omega(-R) at -1 -> pi^2/12 = 0.822;")
    print("    eps log phi0, phi1 at +1 -> pi^2/120 = 0.0822; phi0, phi1 at -1 -> 1, -1")
    for eps in [mp.mpf(0.2), mp.mpf(0.1), mp.mpf(0.05), mp.mpf(0.025), mp.mpf(0.0125), mp.mpf(0.00625)]:
        mp.mp.dps = dps_for(eps, 1.6)
        Rp, Rm = mp.exp(-eps), -mp.exp(-eps)
        mp_ = frakm(-Rp)
        pred = -mp.sqrt(PI / eps) / 4 * mp.exp(-eps / 8) * mp.exp(PI ** 2 / (8 * eps))
        mm = frakm(-Rm)
        op, om = omega3(-Rp), omega3(-Rm)
        f0p, f1p = phi01(Rp)
        f0m, f1m = phi01(Rm)
        print("   eps = %-8s m(-R)/pred at +1: %-14s m(-R) at -1: %-12s omega(-R) at +1: %-10s (bound %s) eps log omega at -1: %-9s"
              " eps log phi0, phi1 at +1: %s, %s  phi0, phi1 at -1: %s, %s" %
              (mp.nstr(eps, 4), mp.nstr(mp.re(mp_ / pred), 12), mp.nstr(mp.re(mm), 8), mp.nstr(mp.re(op), 6),
               mp.nstr(1 + mp.sqrt(PI / (8 * eps)), 4), mp.nstr(eps * mp.log(abs(om)), 6), mp.nstr(eps * mp.log(abs(f0p)), 6),
               mp.nstr(eps * mp.log(abs(f1p)), 6), mp.nstr(mp.re(f0m), 8), mp.nstr(mp.re(f1m), 8)))
        sys.stdout.flush()


def part_d():
    print("\n(d) off the radius at R = -1: u = 1 - 1/w, w = s + iY; log|W|/Y against pi/20 = 0.1571 (the rate on the radius,")
    print("    e^{pi^2/(20 eps)} = e^{pi Y/20} there), for s = 0, 0.5, 3, 10; and phi0, phi1 at these points (Theorem 61)")
    for Y in [mp.mpf(10), mp.mpf(20), mp.mpf(40), mp.mpf(80)]:
        out = []
        for s in (0, mp.mpf(0.5), 3, 10, 30):
            w = s + I * Y
            u = 1 - 1 / w
            eps = PI * mp.im(u)
            mp.mp.dps = dps_for(eps, 0.6)
            R = mp.exp(PI * I * u)
            Wv = Wfun(R)
            f0, f1 = phi01(R)
            out.append("s=%s: %s (phi0 %s, phi1 %s)" % (mp.nstr(s, 2), mp.nstr(mp.log(abs(Wv)) / Y, 6), mp.nstr(f0, 5), mp.nstr(f1, 5)))
        print("   Y = %-4s %s" % (mp.nstr(Y, 3), "  ".join(out)))
        sys.stdout.flush()


def part_e():
    print("\n(e) Theorem 61 at large |Re w|: phi0, phi1 at r = e^{pi i (1 - 1/w)}, w = s + iY (the theorem: |Re w| <= c0 fixed)")
    for s in (10, 100):
        out = []
        for Y in (1, 5, 30, 100):
            w = mp.mpc(s, Y)
            u = 1 - 1 / w
            eps = PI * mp.im(u)
            mp.mp.dps = 25 + int(0.02 / eps)
            r = mp.exp(PI * I * u)
            f0, f1 = phi01(r)
            out.append("Y=%s: |r|=%s phi0 %s phi1 %s" % (Y, mp.nstr(abs(r), 6), mp.nstr(f0, 6), mp.nstr(f1, 6)))
        print("   s = %-5s %s" % (s, "  ".join(out)))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e}[sys.argv[1]]()
