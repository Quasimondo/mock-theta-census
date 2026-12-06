"""Round 16a, block 1: Theorem 90 (v89), the regularised sums at E = -1. Own code (k1.py), mpmath 30 digits.

Three bases B, four directions mu (edges first: mu close to B^Z, mu close to the point of order two -1,
|mu| large, generic). z generic (not on the lattice -B^Z or the spiral -mu^{-1} B^Z).
 a  (a) the Laurent expansion of f^E_mu = K/(-E;B)_inf in eps = 1 + E, by the trapezoid rule on |eps| = 10^-2
       (second method: K by the defining sum with every theta1 a product, (-E;B) by mp.qp, no E-derivative):
       c_{-1} = R_mu, c_0 = K1 - c1 R_mu; and L_{-1} R_mu = 0
 b  (b) L_{-1} Gt_mu = 1, L_{-1} U_mu = 1
 c  (c) Gt_mu = Gt_{1/mu}; Gt_mu - Gt_mu' = [S(mu') - S(mu)] n/J; no pole on the spiral S_mu (Gt at z0(1 + d),
       d = 1e-6, 1e-9, against U there); simple pole on the lattice (delta * Gt converges)
 d  (d) mu d_mu R_mu closed form; U_mu = Gt_mu + [lambda(-z) - lambda(-mu z) + lambda(mu) - 1/2] R_mu - mu d_mu R_mu
 ctrl  in (b), the sign of 1/2 in U flipped: L_{-1} must then fail
"""
import time
import mpmath as mp
from mpmath import mpf, mpc
from k1 import Base

mp.mp.dps = 30
T0 = time.time()
BASES = [mpc("0.3", "0.25"), mpc("0.05", "-0.02"), 0.72 * mp.exp(mpc(0, 2.4))]
ZS = [mpc("0.7", "-0.4"), mpc("-1.3", "2.1")]


def dirs(B):
    return [B * (1 + mpf("1e-3")), mpc(-1) * mp.exp(mpc(0, "1e-3")), mpc("6.5", "-4.0"), mpc("0.37", "0.81")]


def rel(a, b):
    return abs(a - b) / max(abs(b), mpf(1) * 10 ** -40)


def block_a():
    print("-- a: Laurent expansion at E = -1 (trapezoid, second method) and L_{-1} R = 0")
    worst = [mpf(0)] * 3
    for B in BASES:
        F = Base(B)
        c1 = sum(B ** k / (1 - B ** k) for k in range(1, 400))
        for mu in dirs(B):
            z = ZS[0]
            M = 24; rho = mpf("0.01")
            cm1 = c0 = mpc(0)
            for m in range(M):
                eps = rho * mp.exp(2j * mp.pi * m / M)
                E = eps - 1
                f = F.K_direct(z, mu, E) / mp.qp(-E, B)
                cm1 += f * eps / M
                c0 += f / M
            R = F.R(z, mu); K1 = F.K1(z, mu)
            e1 = rel(cm1, R); e0 = rel(c0, K1 - c1 * R)
            LR = abs(F.L(lambda w: F.R(w, mu), z)) / abs(R)
            worst = [max(worst[0], e1), max(worst[1], e0), max(worst[2], LR)]
            print("  B=%s mu=%s  c_-1 vs R %.1e  c_0 vs K1-c1R %.1e  |L R|/|R| %.1e" % (
                mp.nstr(B, 4), mp.nstr(mu, 4), e1, e0, LR))
    print("  worst: %.1e %.1e %.1e" % tuple(worst))


def block_b():
    print("-- b: L_{-1} Gt = 1, L_{-1} U = 1 (z d_z, mu d_mu by mp.diff); control: +1/2 -> -1/2 in U")
    worst = [mpf(0)] * 2; ctrl = []
    for B in BASES:
        F = Base(B)
        for mu in dirs(B):
            for z in ZS:
                g = abs(F.L(lambda w: F.Gt(w, mu), z) - 1)
                u = abs(F.L(lambda w: F.U(w, mu), z) - 1)
                Uc = lambda w: F.U(w, mu) + F.R(w, mu)
                c = abs(F.L(Uc, z) - 1)
                worst = [max(worst[0], g), max(worst[1], u)]; ctrl.append(c)
        print("  B=%s  max |L Gt - 1| %.1e  max |L U - 1| %.1e" % (mp.nstr(B, 4), worst[0], worst[1]))
    print("  worst: %.1e %.1e   control min |L U' - 1| = %.2e" % (worst[0], worst[1], min(ctrl)))


def block_c():
    print("-- c: Gt_mu = Gt_{1/mu}; differences; poles")
    w1 = w2 = mpf(0)
    for B in BASES:
        F = Base(B)
        ds = dirs(B)
        for z in ZS:
            for i, mu in enumerate(ds):
                g = F.Gt(z, mu)
                w1 = max(w1, rel(F.Gt(z, 1 / mu), g))
                mu2 = ds[(i + 1) % 4]
                d = F.Gt(z, mu) - F.Gt(z, mu2)
                w2 = max(w2, rel(d, (F.S(mu2) - F.S(mu)) * F.nflat(z) / F.J))
        print("  B=%s  max rel |Gt_mu - Gt_1/mu| %.1e   max rel difference law %.1e" % (mp.nstr(B, 4), w1, w2))
    # poles
    for B in BASES[:2]:
        F = Base(B)
        mu = dirs(B)[3]
        z0 = -B / mu          # on the spiral S_mu
        vals = []
        for d in [mpf("1e-6"), mpf("1e-9")]:
            z = z0 * (1 + d)
            vals.append((F.Gt(z, mu), F.U(z, mu) * d))
        print("  B=%s spiral z0=%s: Gt(z0(1+1e-6)) %s, Gt(z0(1+1e-9)) %s, diff %.1e; d*U: %s, %s" % (
            mp.nstr(B, 3), mp.nstr(z0, 4), mp.nstr(vals[0][0], 8), mp.nstr(vals[1][0], 8),
            abs(vals[0][0] - vals[1][0]), mp.nstr(vals[0][1], 6), mp.nstr(vals[1][1], 6)))
        zl = -B ** 2
        r = [F.Gt(zl * (1 + d), mu) * d for d in [mpf("1e-6"), mpf("1e-9")]]
        print("  B=%s lattice z=-B^2: d*Gt %s, %s (simple pole: converge, rel %.1e)" % (
            mp.nstr(B, 3), mp.nstr(r[0], 8), mp.nstr(r[1], 8), rel(r[0], r[1])))


def block_d():
    print("-- d: closed form of mu d_mu R and the relation U - Gt")
    w1 = w2 = mpf(0)
    for B in BASES:
        F = Base(B)
        for mu in dirs(B):
            for z in ZS:
                md = F.mudR(z, mu)
                cf = -mu * F.J ** 5 * F.j(-mu ** 2 * z) * F.j(-z) * F.nflat(z) / (F.j(-mu * z) ** 2 * F.j(mu) ** 2)
                w1 = max(w1, rel(md, cf))
                lhs = F.U(z, mu)
                rhs = F.Gt(z, mu) + (F.lam(-z) - F.lam(-mu * z) + F.lam(mu) - mpf(1) / 2) * F.R(z, mu) - md
                w2 = max(w2, rel(lhs, rhs))
        print("  B=%s  max rel closed form %.1e   relation %.1e" % (mp.nstr(B, 4), w1, w2))


if __name__ == "__main__":
    import sys
    blocks = dict(a=block_a, b=block_b, c=block_c, d=block_d)
    sel = sys.argv[1:] or list("abcd")
    if sel != ["a"]:
        mp.mp.dps = 22          # blocks b-d at 22 digits (mp.diff in z and mu); block a at 30
        Base.__init__.__defaults__ = (28, 50)
    print("== 16a.1 Theorem 90 (v89), blocks %s ==" % "".join(sel))
    for k in sel:
        blocks[k](); print("  [%.0f s]" % (time.time() - T0))
