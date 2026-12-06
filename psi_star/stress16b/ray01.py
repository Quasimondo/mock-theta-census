"""Round 16b, block 3: the 0.1 degree control ray of round 13b (Theorem 124 of v121 is stated on arg x = arctan 1/2; this
ray is outside the theorem, so the numbers are measurements, not a test).
Own code: the same double sums as my round 13b thm124.py (G(e) of v113, G'(e) of Lemma P95 (iv) of v114), evaluated in
flint at a working precision set from the largest term (first pass at 60 digits), each value at two precisions.
On the ray: t = |t| (sin eps - i cos eps), p = -e^{-t/2}; against A_e exp(-i Cl2(pi/3)/t).
"""
import sys, time
import flint
from flint import acb, arb
import mpmath as mp

T0 = time.time()


def setprec(D):
    flint.ctx.prec = int(D * 3.33) + 20


def G_sum(eps, p, D):
    tol = arb(10) ** (-D)
    tot = acb(0); big = arb(0)
    cr = acb(1); r = 0; small = 0
    pinv = 1 / p
    while True:
        y = pinv ** r
        inner = acb(0); term = acb(1); s = 0; ib = arb(0)
        ps = p
        p2 = p * p
        p2s = p2
        while True:
            inner = (inner + term).mid()
            at = abs(term)
            if at > ib:
                ib = at
            if s > 3 and at < tol * ib:
                break
            term = (term * ps * y / (1 - p2s)).mid()
            s += 1
            ps = (ps * p).mid(); p2s = (p2s * p2).mid()
        tr = (eps ** r) * cr * inner
        cb = abs(cr) * ib
        if cb > big:
            big = cb
        tot = (tot + tr).mid()
        if r > 3 and cb < tol * abs(tot):
            small += 1
            if small >= 3:
                return tot, big
        else:
            small = 0
        cr = (cr * p ** (2 * r + 2) / (1 - p ** (2 * r + 3))).mid()
        r += 1


def Gp_sum(eps, p, D):
    tol = arb(10) ** (-D)
    tot = acb(0); big = arb(0)
    ws = acb(1); s = 0; small = 0
    while True:
        term = eps * ws * p ** s / (1 + eps * p ** (s + 1))
        inner = acb(0); k = 1; ib = arb(0)
        a = p ** (s + 2); b = eps * p ** (s + 3); p2 = p * p
        while True:
            inner = (inner + term).mid()
            at = abs(term)
            if at > ib:
                ib = at
            if k > 3 and at < tol * ib:
                break
            term = (term * eps * a / (1 + b)).mid()
            k += 1
            a = (a * p2).mid(); b = (b * p2).mid()
        tot = (tot + inner).mid()
        if ib > big:
            big = ib
        if s > 3 and ib < tol * abs(tot):
            small += 1
            if small >= 3:
                return -(1 - p) * tot, big
        else:
            small = 0
        ws = (ws * p ** (s + 1) / (1 - p ** (2 * s + 2))).mid()
        s += 1


def amp(eps):
    kap = mp.sqrt(2) * mp.mpf(3) ** (-mp.mpf(1) / 4)
    w = mp.exp(-1j * mp.pi / 6) / 2
    return kap / 2 * (1 / (1 - eps * w) - 1j / (1 + eps * w))


def to_mp(a):
    return mp.mpc(mp.mpf(a.real.mid().str(60, radius=False)), mp.mpf(a.imag.mid().str(60, radius=False)))


def values(rho, ang, D):
    setprec(D)
    mp.mp.dps = D
    t = rho * (mp.sin(ang) - 1j * mp.cos(ang))
    pm = -mp.exp(-t / 2)
    p = acb(arb(mp.nstr(pm.real, D + 5)), arb(mp.nstr(pm.imag, D + 5)))
    out = {}
    for e in (1, -1):
        out[("G", e)] = G_sum(e, p, D)
        out[("Gp", e)] = Gp_sum(e, p, D)
    return out, t


def main(ang_deg, rhos):
    ang = mp.radians(mp.mpf(ang_deg))
    cl2 = mp.clsin(2, mp.pi / 3)
    print("== 16b.3 the ray arg x = %s deg: |f/(A_e exp(-i Cl2/t)) - 1|, f = G(+-1), G'(+-1) ==" % ang_deg)
    for rs in rhos:
        rho = mp.mpf(rs)
        v0, _ = values(rho, ang, 40)
        big = max(float(abs(v[1]).mid().log()) for v in v0.values()) / 2.3026
        D = int(40 + max(0, big)) + 10
        v1, t = values(rho, ang, D)
        v2, _ = values(rho, ang, D + 20)
        mp.mp.dps = D + 20
        row = []
        for key in (("G", 1), ("G", -1), ("Gp", 1), ("Gp", -1)):
            a, b = to_mp(v1[key][0]), to_mp(v2[key][0])
            e = key[1]
            main_ = amp(e) * mp.exp(-1j * cl2 / t)
            row.append("%s(%+d): err %s (two precisions agree to %s)" % (key[0], e, mp.nstr(abs(b / main_ - 1), 4),
                                                                         mp.nstr(abs(a - b) / abs(b), 2)))
        g1 = to_mp(v2[("G", 1)][0])
        print("  |t| = %s (%d/%d digits; largest term 10^%.0f): %s; |t| log|G(1)| = %s; control |G(1)/(A_+ e^{+i Cl2/t})| = %s   [%.0f s]" % (
            rs, D, D + 20, big, "; ".join(row), mp.nstr(rho * mp.log(abs(g1)), 5),
            mp.nstr(abs(g1 / (amp(1) * mp.exp(1j * cl2 / t))), 3), time.time() - T0))
        sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "check":
        main(str(mp.degrees(mp.atan(mp.mpf(1) / 2))), ["0.5", "0.2"])
    else:
        main("0.1", ["0.5", "0.3", "0.2"])
