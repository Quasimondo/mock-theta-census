"""Round 15b, block 2: Lemma P92 (i), (ii) (v111), omega(Y; Q) = sum Q^{s^2/4} Y^s/(Q)_s (own code, round 14a core)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress14a"))
import mpmath as mp
from mpmath import mpf, mpc
from core14a import omega, e

mp.mp.dps = 40
worst1 = worst2 = mpf(0)
for x in (mpc("0.3", "0.45"), mpc("-0.21", "0.08"), mpc("0.05", "0.6")):
    Q = e(x); q4 = e(x / 4); q2 = e(x / 2)
    for Y in (mpc("0.7", "-0.3"), mpc(-2, 1), mpc(0, 5)):
        lhs = omega(Y, x); rhs = omega(Y * Q, x) + q4 * Y * omega(Y * q2, x)
        worst1 = max(worst1, abs(lhs - rhs) / max(abs(lhs), 1))
    for eps in (1, -1):
        a0 = eps * q2; a1 = eps / q2
        v = omega(a0, x) * omega(-a1, x) - omega(-a0, x) * omega(a1, x)
        worst2 = max(worst2, abs(v + 2 * eps / q4) / abs(2 / q4))
print("== 15b.2 Lemma P92 ==")
print("  (i) omega(Y) = omega(YQ) + Q^{1/4} Y omega(Y Q^{1/2}), 9 cases: max rel. residual", mp.nstr(worst1, 3))
print("  (ii) omega(a0)omega(-a1) - omega(-a0)omega(a1) = -2 eps Q^{-1/4}, 6 cases: max rel. residual", mp.nstr(worst2, 3))
print("15b.2 results:", worst1 < mpf(10) ** -30 and worst2 < mpf(10) ** -30)
