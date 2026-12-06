"""Round 16b, block 4: the correction formula (C2) of v110 §0 item 5.
 a  Res_y G_2 at y = c_b + i((m + 1/2) b + n/b), t = m + 1, against (Q) Q^{t(t+1)/4} omega(Q^{3/4 - t/2}; Q)/(2 pi b j(-1; Q^{1/2})),
    by circles (mpmath, sol.py), m = -3..6, n = 0, 2, at three x (the two points of round 15b and arg x = 1.7 deg)
 b  C_2(u) by the series (C2) against C_2 = 2 pi i sum F(p) Res G_2 over c_b + w_2 + Lambda_+ with circle residues
    (flint, fsol.py), at the same three (x, u)
 ctrl  in (a), t = m in place of m + 1
omega(Y; q) = sum_s q^{s^2/4} Y^s/(q)_s (my round 14a omega). Fractional powers as e(x * exponent), e(-exponent/x).
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress14a"))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, omega, e as ee
from sol import Sol
from fsol import FastF, FastG, to_acb, to_mp
from flint import acb

mp.mp.dps = 30
I = mpc(0, 1); PI = mp.pi
T0 = time.time()
POINTS = [(0.6 * mp.exp(I * mp.radians(53)), mpc("0.3", "-0.1")),
          (0.5 * mp.exp(I * mp.radians(30)), mpc("-0.2", "0.15")),
          (0.6 * mp.exp(I * mp.radians(mpf("1.7"))), mpc("0.3", "-0.1"))]


def jt(t, q):
    return mp.qp(t, q) * mp.qp(q / t, q) * mp.qp(q, q)


def res_formula(x, t):
    b = mp.sqrt(x); Q = ee(x)
    return mp.qp(Q, Q) * ee(x * t * (t + 1) / 4) * omega(ee(x * (mpf(3) / 4 - mpf(t) / 2)), x) / (2 * PI * b * jt(-1, ee(x / 2)))


def C2_series(x, u):
    S = Setup(x); b = S.b
    Q = ee(x); Qt = ee(-1 / x)
    c = I * mp.qp(Q, Q) * mp.qp(ee(3 * x / 2), Q) * ee(1 / (16 * x)) * mp.exp(-PI * u / b) / (
        2 * b * jt(-1, ee(x / 2)) * mp.qp(-Qt, Qt))
    def Dpm(sg):
        s = mpc(0); p = mpc(1); n = 0
        while True:
            if n:
                p *= 1 + Qt ** n
            t = ee(-n * (n + 1) / (4 * x)) * (sg * mp.exp(-2 * PI * u / b)) ** n / p
            s += t
            if n > 5 and abs(t) < mpf(10) ** -40:
                return s
            n += 1
    D = {1: Dpm(1), -1: Dpm(-1)}
    tot = mpc(0); t = 1; pch = mpc(1); small = 0
    while True:
        if t > 1:
            pch *= 1 - ee(3 * x / 2) * Q ** (t - 2)
        term = ee(x * (mpf(t * t) / 2 + mpf(t) / 4)) * (I * mp.exp(-2 * PI * u * b)) ** t * omega(ee(x * (mpf(3) / 4 - mpf(t) / 2)), x) / pch * D[(-1) ** t]
        tot += term
        if t > 5 and abs(term) < mpf(10) ** -35 * abs(tot):
            small += 1
            if small > 3:
                break
        t += 1
    return c * tot, t


def main():
    print("== 16b.4 the correction formula (C2) of v110 ==")
    for x, u in POINTS:
        x = mpc(x)
        S = Setup(x); b, cb = S.b, S.cb
        G = Sol(x, 2, zmax=50)
        worst = mpf(0); ctrl = mpf(10)
        dmin = min(abs(I * (dm * b + dn / b)) for dm in range(-12, 13) for dn in range(-12, 13) if (dm, dn) != (0, 0))
        rho = min(mpf("0.3") * dmin, mpf("0.05"))
        for m in range(-3, 7):
            for n in (0, 2):
                p = cb + I * ((m + mpf(1) / 2) * b + n / b)
                zf = lambda y: -mp.exp(-2 * PI * b * (y - cb))
                Mn = 40
                res = sum(G(zf(p + rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / Mn))) * rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / Mn)
                          for j in range(Mn)) / Mn
                fr = res_formula(x, m + 1)
                worst = max(worst, abs(res - fr) / abs(fr))
                ctrl = min(ctrl, abs(res - res_formula(x, m)) / abs(res))
        print("x = %s (arg %s deg): (a) residues of G_2, m = -3..6, n = 0, 2: max rel %.1e (circle radius %.3g);"
              " control t = m: min rel %.2e   [%.0f s]" % (mp.nstr(x, 4), mp.nstr(mp.degrees(mp.arg(x)), 3), worst, rho, ctrl, time.time() - T0))
        sys.stdout.flush()
        # (b)
        ser, tmax = C2_series(x, u)
        FF = FastF(x, u); GG = FastG(x, 2, zmax=50)
        Ck = mpc(0); nres = 0
        for m in range(0, 80):
            for n in range(0, 80):
                p = cb + I * ((m + mpf(1) / 2) * b + n / b)
                Fp = to_mp(FF.F(to_acb(p)))
                if abs(Fp) < mpf(10) ** -36:
                    continue
                s = acb(0); Mn = 40
                for j in range(Mn):
                    ph = to_acb(rho * mp.exp(2 * PI * I * (j + mpf(1) / 2) / Mn))
                    s += GG.Gy(to_acb(p) + ph) * ph
                Ck += 2 * PI * I * Fp * to_mp(s) / Mn
                nres += 1
        print("   (b) u = %s: C_2 by (C2) %s (t to %d), by %d circle residues %s; rel %.1e   [%.0f s]" % (
            mp.nstr(u, 3), mp.nstr(ser, 12), tmax, nres, mp.nstr(Ck, 12), abs(ser - Ck) / abs(Ck), time.time() - T0))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
