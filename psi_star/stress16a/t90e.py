"""Round 16a, block 1e: Theorem 90 (b)-(d) once more with z d_z and mu d_mu from the sums (no numerical
differentiation; second method for blocks b-d of t90.py, which used mp.diff), 30 digits; and the poles in (c), where
mp.diff cannot be used (its step exceeds the distance to the pole).
 b'  L_{-1} Gt = 1, L_{-1} U = 1; control: U without the term lambda(-mu z) R (Lemma P62 says it is needed)
 c'  Gt at z0 (1 + d), z0 on the spiral S_mu, d = 1e-6, 1e-9, 1e-12: converges (no pole) while d*U converges to a
     nonzero residue; on the lattice z = -B^2: d*Gt converges (simple pole)
 d'  mu d_mu R closed form; relation U - Gt
"""
import time
import mpmath as mp
from mpmath import mpf, mpc
from k1 import Base
from t90 import BASES, ZS, dirs, rel

mp.mp.dps = 30
T0 = time.time()
wb = [mpf(0)] * 2; ctrl = []; wd = [mpf(0)] * 2
for B in BASES:
    F = Base(B)
    for mu in dirs(B):
        for z in ZS:
            wb[0] = max(wb[0], abs(F.L(lambda w: F.Gt_analytic(w, mu), z) - 1))
            wb[1] = max(wb[1], abs(F.L(lambda w: F.U_analytic(w, mu), z) - 1))
            ctrl.append(abs(F.L(lambda w: F.U_analytic(w, mu) + F.lam(-mu * w) * F.R(w, mu), z) - 1))
            R, zd, md = F.R_analytic(z, mu)
            cf = -mu * F.J ** 5 * F.j(-mu ** 2 * z) * F.j(-z) * F.nflat(z) / (F.j(-mu * z) ** 2 * F.j(mu) ** 2)
            wd[0] = max(wd[0], rel(md, cf))
            rhs = F.Gt_analytic(z, mu) + (F.lam(-z) - F.lam(-mu * z) + F.lam(mu) - mpf(1) / 2) * R - md
            wd[1] = max(wd[1], rel(F.U_analytic(z, mu), rhs))
    print("B=%s: (b') max |L Gt - 1| %.1e, |L U - 1| %.1e;  (d') closed form %.1e, relation %.1e   [%.0f s]" % (
        mp.nstr(B, 4), wb[0], wb[1], wd[0], wd[1], time.time() - T0))
print("(b') control (without lambda(-mu z) R): min |L U' - 1| = %.2e" % min(ctrl))
for B in BASES:
    F = Base(B)
    for mu in (dirs(B)[3], dirs(B)[1]):
        z0 = -B / mu
        g = [F.Gt_analytic(z0 * (1 + d), mu) for d in (mpf("1e-6"), mpf("1e-9"), mpf("1e-12"))]
        u = [F.U_analytic(z0 * (1 + d), mu) * d for d in (mpf("1e-6"), mpf("1e-9"), mpf("1e-12"))]
        zl = -B ** 2
        r = [F.Gt_analytic(zl * (1 + d), mu) * d for d in (mpf("1e-6"), mpf("1e-9"), mpf("1e-12"))]
        print("B=%s mu=%s: spiral: |Gt(1e-6) - Gt(1e-9)| %.1e, |Gt(1e-9) - Gt(1e-12)| %.1e (|Gt| %.2f);  d*U -> %s (rel step %.1e);"
              "  lattice d*Gt -> %s (rel step %.1e)" % (
                  mp.nstr(B, 3), mp.nstr(mu, 3), abs(g[0] - g[1]), abs(g[1] - g[2]), abs(g[2]), mp.nstr(u[2], 8),
                  rel(u[1], u[2]), mp.nstr(r[2], 8), rel(r[1], r[2])))
print("[%.0f s]" % (time.time() - T0))
