"""Round 13b, Priority 1: Theorem 124 of v121 numerically, own code from the text of v113, v114, v121.
On the ray arg x = eps1 (default arctan 1/2): t = |t| (sin eps1 - i cos eps1), p = -e^{-t/2}.
  G(e)  = sum_{r,s>=0} e^r p^{r^2+r-rs+s(s+1)/2}/((p^3;p^2)_r (p^2;p^2)_s)          (v113, S+ = G(1), S- = -G(-1))
  G'(e) = -(1-p) sum_{s>=0,k>=1} e^k p^{s(s+1)/2+sk+k(k-1)}/((p^2;p^2)_s (-e p^{s+1};p^2)_k)   (v114 Lemma P95 (iv))
against A_e exp(-i Cl2/t), A_+- = (kappa/2) [1/(1 -+ e^{-i pi/6}/2) - i/(1 +- e^{-i pi/6}/2)], kappa = 2^{1/2} 3^{-1/4}.
Each value at two working precisions D and D + 20 (D from the size of the largest term). Controls: the other sign of the exponent;
the ray arg x = 0.1 degree (outside the theorem; a measurement)."""
import sys
import time
import mpmath as mp

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def G_sum(eps, p, tol):
    """double sum over r (outer) and s (inner); returns (value, largest |term|)"""
    tot = mp.mpc(0)
    big = mp.mpf(0)
    cr = mp.mpc(1)          # c_r = p^{r^2+r}/(p^3;p^2)_r
    r = 0
    small = 0
    while True:
        y = p ** (-r)
        inner = mp.mpc(0)
        term = mp.mpc(1)    # w_s y^s
        s = 0
        ib = mp.mpf(0)
        while True:
            inner += term
            at = abs(term)
            ib = max(ib, at)
            if s > 3 and at < tol * ib:
                break
            term = term * p ** (s + 1) * y / (1 - p ** (2 * s + 2))
            s += 1
        tr = eps ** r * cr * inner
        big = max(big, abs(cr) * ib)
        tot += tr
        if r > 3 and abs(cr) * ib < tol * abs(tot):
            small += 1
            if small >= 3:
                return tot, big
        else:
            small = 0
        cr = cr * p ** (2 * r + 2) / (1 - p ** (2 * r + 3))
        r += 1


def Gp_sum(eps, p, tol):
    tot = mp.mpc(0)
    big = mp.mpf(0)
    ws = mp.mpc(1)          # p^{s(s+1)/2}/(p^2;p^2)_s
    s = 0
    small = 0
    while True:
        term = eps * ws * p ** s / (1 + eps * p ** (s + 1))
        inner = mp.mpc(0)
        k = 1
        ib = mp.mpf(0)
        while True:
            inner += term
            at = abs(term)
            ib = max(ib, at)
            if k > 3 and at < tol * ib:
                break
            term = term * eps * p ** (s + 2 * k) / (1 + eps * p ** (s + 1 + 2 * k))
            k += 1
        tot += inner
        big = max(big, ib)
        if s > 3 and ib < tol * abs(tot):
            small += 1
            if small >= 3:
                return -(1 - p) * tot, big
        else:
            small = 0
        ws = ws * p ** (s + 1) / (1 - p ** (2 * s + 2))
        s += 1


def amp(eps):
    kap = mp.sqrt(2) * mp.mpf(3) ** (-mp.mpf(1) / 4)
    w = mp.exp(-1j * mp.pi / 6) / 2
    return kap / 2 * (1 / (1 - eps * w) - 1j / (1 + eps * w))


def values(rho, ang, D):
    mp.mp.dps = D
    t = rho * (mp.sin(ang) - 1j * mp.cos(ang))
    p = -mp.exp(-t / 2)
    tol = mp.mpf(10) ** (-D)
    out = {}
    for e in (1, -1):
        out[("G", e)] = G_sum(e, p, tol)
        out[("Gp", e)] = Gp_sum(e, p, tol)
    return out, t


def main(ang_deg=None, rhos=None):
    ang = mp.atan(mp.mpf(1) / 2) if ang_deg is None else mp.radians(mp.mpf(ang_deg))
    rhos = rhos or ["0.5", "0.3", "0.2", "0.1", "0.07", "0.05", "0.03"]
    cl2 = mp.clsin(2, mp.pi / 3)
    print("Theorem 124: |f/(A_e exp(-i Cl2/t)) - 1| on the ray arg x = %s degrees; f = G(+-1) (= S+, -S-), G'(+-1); two precisions" %
          mp.nstr(mp.degrees(ang), 6))
    print("   A_+ = %s, A_- = %s, Cl2(pi/3) = %s, Cl2 cos eps = %s" % (mp.nstr(amp(1), 8), mp.nstr(amp(-1), 8), mp.nstr(cl2, 12),
          mp.nstr(cl2 * mp.cos(ang), 8)))
    for rs in rhos:
        rho = mp.mpf(rs)
        est = int(30 + (1.62 if ang_deg is not None else 1.0) / float(rho) / 2.3) + 20
        v1, t = values(rho, ang, est)
        v2, _ = values(rho, ang, est + 20)
        mp.mp.dps = est + 20
        main_ = {e: amp(e) * mp.exp(-1j * cl2 / t) for e in (1, -1)}
        wrong = {e: amp(e) * mp.exp(1j * cl2 / t) for e in (1, -1)}
        row = []
        for key in (("G", 1), ("G", -1), ("Gp", 1), ("Gp", -1)):
            a, b = v1[key][0], v2[key][0]
            e = key[1]
            err = abs(b / main_[e] - 1)
            prec = abs(a - b) / abs(b)
            row.append("%s(%+d): %s (err/|t| %s; two precisions agree to %s; |t| log|largest term| %s)" % (key[0], e, mp.nstr(err, 4),
                       mp.nstr(err / rho, 4), mp.nstr(prec, 2), mp.nstr(rho * mp.log(v2[key][1]), 4)))
        ctl = abs(v2[("G", 1)][0] / wrong[1])
        print("   |t| = %-5s (%d/%d digits): %s; control |G(1)/(A_+ exp(+i Cl2/t))| = %s; |t| log|G(1)| = %s %s" % (rs, est, est + 20,
              "; ".join(row), mp.nstr(ctl, 3), mp.nstr(rho * mp.log(abs(v2[("G", 1)][0])), 5), el()))
        sys.stdout.flush()


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "ctl":
        main(ang_deg="0.1", rhos=["0.5", "0.3", "0.2"])
    else:
        main()
