"""Round 16d, block 5 (Priority 3): Lemma P50 of v83 (the member y = -q, c0 = 0) at two new x below the axis:
K[n_P] = kappa n_Q with the constant in the closed form of v91 §3, kappa_0 = (P;P^2)/(2x(-Q;Q)) (which v91 shows equal to
Lemma P50's x kappa_+ (-Q;Q) J_Q^3/(Pi J_B^3)). Own code: my round 16a t93.Point (integrals on an admissible line, k1.py);
k1.py, t91.py, t93.py are copies of my round 16a files. Control: (Q;Q) in place of (-Q;Q)."""
import mpmath as mp
from mpmath import mpc
from t93 import Point, rel
from t91 import qpi
mp.mp.dps = 20
for x, a in ((mpc("0.5", "-0.45"), mpc("0.21", "-0.07")), (mpc("-1.2", "-0.35"), mpc("-0.4", "0.1"))):
    p = Point(x, mpc(0))
    S = p.setup_a(a)
    z = S['z']
    K = p.Ky(S, p.nP)
    k0 = qpi(p.P, p.P ** 2) / (2 * x * qpi(-p.Q, p.Q))
    kc = qpi(p.P, p.P ** 2) / (2 * x * qpi(p.Q, p.Q))
    print("x = %s, a = %s: K[n_P] vs kappa_0 n_Q: %.1e; control %.2e; (kappa_y of Theorem 93 at c0 = 0 vs kappa_0: %.1e)" % (
        mp.nstr(x, 3), mp.nstr(a, 3), rel(K, k0 * p.nQ(z)), rel(K, kc * p.nQ(z)), rel(p.wPP / (x * p.mEQ), k0)), flush=True)
