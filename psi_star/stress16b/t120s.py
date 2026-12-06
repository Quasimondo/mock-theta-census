"""Round 16b, block 2: Theorem 120 (v110) on Gamma(1/4, 1/4) at arg x = 1 deg (and 1.7 deg, 30 deg as checks), by the
quadrature of t121s.py (ray_integral) with G = 1: the integral of F against the closed form (my round 14a core14a.Setup.closed).
Control: the closed form with the other parity of the first factor (flipY)."""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress14a"))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, e as ee
from fsol import FastF, to_acb, to_mp
from flint import acb
from t121s import gl_nodes, ray_integral

mp.mp.dps = 32
I = mpc(0, 1); PI = mp.pi
T0 = time.time()


class One:
    """G = 1 for ray_integral"""
    def Gy(self, y):
        return acb(1)


def quad_value(x, u, d1=mpf(1) / 4, d2=mpf(1) / 4):
    """the integral of F over Gamma(d1, d2) (used by p92.py)"""
    return run(x, u, d1, d2, verbose=False)


def run(x, u, d1, d2, verbose=True):
    x = mpc(x); u = mpc(u)
    S = Setup(x); b, cb = S.b, S.cb; beta = mp.arg(b)
    y0 = cb - I * (d1 * b + d2 / b)
    FF = FastF(x, u)
    cl = S.closed(u); clc = S.closed(u, flipY=True)
    val = {20: mpc(0), 30: mpc(0)}; mind = mpf(10); npts = 0
    for th, sg, P, kind in ((PI / 2 + beta, -1, abs(b), "rec"), (PI / 2 - beta, +1, 1 / abs(b), "per")):
        e = mp.exp(I * th)
        r = mpf(2)
        while abs(to_mp(FF.F(to_acb(y0 + r * e)))) > mpf(10) ** -36 * abs(cl):
            r += 1
        R = r + 3
        rows = []
        for t in range(0, 121):
            p = cb + I * (t / b) if kind == "rec" else cb + I * (t * b)
            w = (p - y0) / e
            d = abs(mp.im(w))
            if d < 1:
                mind = min(mind, d)
            if d < mpf("0.5"):
                rows.append((mp.re(w), d))
        vv, npt = ray_integral(FF, One(), x, y0, th, P, R, rows, "per")
        npts += npt
        for nn in val:
            val[nn] += sg * vv[nn]
    if not verbose:
        return val[30]
    print("x = %s (arg %s deg), u = %s, Gamma(%s, %s): integral %s; closed form %s; rel %.1e (20 vs 30 nodes %.0e; %d pieces);"
          " control (flipY) rel %.2e; min pole distance %.4f   [%.0f s]" % (
              mp.nstr(x, 4), mp.nstr(mp.degrees(mp.arg(x)), 3), mp.nstr(u, 3), mp.nstr(d1, 2), mp.nstr(d2, 2),
              mp.nstr(val[30], 12), mp.nstr(cl, 12), abs(val[30] - cl) / abs(cl), abs(val[30] - val[20]) / abs(cl), npts,
              abs(val[30] - clc) / abs(cl), mind, time.time() - T0))
    sys.stdout.flush()


if __name__ == "__main__":
    print("== 16b.2 Theorem 120 on Gamma(1/4, 1/4) at small angles ==")
    q = mpf(1) / 4
    run(0.5 * mp.exp(I * mp.radians(30)), mpc("-0.2", "0.15"), q, q)
    for deg in ("1.7", "1"):
        for absx, u in ((mpf("0.6"), mpc("0.3", "-0.1")), (mpf("1.3"), mpc("-0.15", "0.2"))):
            run(absx * mp.exp(I * mp.radians(mpf(deg))), u, q, q)
