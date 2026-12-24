"""Round 24a, Priority 3: the numbers used in the readings of Lemmas P291 (v227), P294 (v228), P297 (v229)."""
import math
V = 1.0149416064096536
psi0 = math.atan(2.5); g0 = 0.39
print("== 24a.3 constants in the readings ==")
print("  P294: Re P^ <= pi/3 + (1/4) cot(pi/12) = %.4f < 2; distance of Sigma2 from the poles (Re uh >= 2pi) >= %.3f > 1" % (math.pi / 3 + 0.25 / math.tan(math.pi / 12), 2 * math.pi - 2))
print("  P297: k >= cos(pi/2 - psi0)/|tau| = %.4f/|tau| >= %.4f for |tau| <= 1/2; k - 1 >= 0.46 k needs k >= %.4f; 0.46 * %.4f = %.4f >= 0.42" % (
    math.sin(psi0), 2 * math.sin(psi0), 1 / 0.54, math.sin(psi0), 0.46 * math.sin(psi0)))
print("  P297 remark: V sin(psi0) = %.4f > gamma0 = 0.39; Theorem 239 (b): gamma0 sin(psi0) = %.5f (text 0.3621)" % (V * math.sin(psi0), g0 * math.sin(psi0)))
print("  P297 step 4: 1/(1 - gamma0/R) with R = 0.48: %.3f (text 5.4: the sum of (gamma0/R)^j is %.3f)" % (1 / (1 - g0 / 0.48), 1 / (1 - g0 / 0.48)))
print("  Theorem 239 (a): sum_j (gamma0/R)^j = %.3f; 10 gamma0^{j-1/2} factor: int_g0^inf e^{-r k} r^{j-1/2} dr <= gamma0^{j-1/2} e^{-g0 k} / (k - (j-1/2)/g0) <= 10 gamma0^{j-1/2} e^{-g0 k}/k when (j - 1/2) <= 0.9 g0 k" % (1 / (1 - g0 / 0.48)))
