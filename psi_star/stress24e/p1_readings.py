# 24e, Priority 1: small numerical checks made while reading Theorems 122, 123 (v118, v120)
# and Lemma P102 (ii) of v121, for the steps not covered by p1_audit.py.
import mpmath as mp
mp.mp.dps = 30
g = lambda r: mp.atan(mp.sqrt(3) * mp.tanh(r / 2))
# Thm 122 Step 5: g odd, increasing, concave on [0, inf)
d2 = [mp.diff(g, mp.mpf(k) / 50, 2) for k in range(1, 1001)]
print("Thm 122 Step 5: max g'' on (0, 20] =", mp.nstr(max(d2), 4), "(<= 0: concave)")
print("  Im V' = g(r) on the line Im w = 2pi/3, checked in the log of the reading run (4e-16)")
print("  0.3374 - 1/8 =", 0.3374 - 0.125, "; 0.6749 - 1/4 - 0.3375 =", round(0.6749 - 0.25 - 0.3375, 4))
print("  Gamma_v: 1 + ln(1 - e^-2) =", mp.nstr(1 + mp.log(1 - mp.exp(-2)), 6), "> 0.85; pi/3 - asin(e^-2) =", mp.nstr(mp.pi / 3 - mp.asin(mp.exp(-2)), 6), "> 0")
# Thm 123 Step 6
br = lambda s: mp.pi**2 / 4 - s**2 / 4 - mp.polylog(2, mp.exp(-s))
smax = mp.findroot(lambda s: mp.diff(br, s), 1.0)
print("Thm 123 Step 6: max of pi^2/4 - s^2/4 - Li2(e^-s) =", mp.nstr(br(smax), 10), "at e^{-s/2} =", mp.nstr(mp.exp(-smax / 2), 10), "(golden ratio - 1 =", mp.nstr((mp.sqrt(5) - 1) / 2, 10), ")")
Cl2 = mp.clsin(2, mp.pi / 3)
m = br(smax)
print("  1.81 is an upper bound:", m <= 1.81, "; margin of 1.81 tau <= H(v-) - 0.52 at tau = 1/2:", mp.nstr(Cl2 + mp.pi**2 / 24 - 0.52 - 1.81 / 2, 6),
      "(with the exact max:", mp.nstr(Cl2 + mp.pi**2 / 24 - 0.52 - m / 2, 6), ")")
print("  Lambda_R exponent: pi/2 + 1/4 - 2 pi =", mp.nstr(mp.pi / 2 + 0.25 - 2 * mp.pi, 6), "(text -4.46)")
print("  0.52 cos(arctan 1/2) =", mp.nstr(0.52 * 2 / mp.sqrt(5), 6), "(text O(e^{-0.46/|t|}))")
print("  1/(1 - e^-pi) =", mp.nstr(1 / (1 - mp.exp(-mp.pi)), 6), "<= 1.05")
# Thm 123 Step 5: the combined bound -0.04 min(l^2, l) on L''
worst = -10
for k in range(0, 4001):
    r = mp.mpf(k) / 200                       # horizontal piece, |r|
    l = 5 * mp.pi / 3 + r                     # length from v- along the axis then the line
    lhs = -2 * Cl2 - 0.3374 * min(r * r, r)
    worst = max(worst, lhs + 0.04 * min(l * l, l))
for k in range(1, 2001):
    th = 5 * mp.pi / 3 * k / 2000             # axis, theta = pi + eta in (0, 5pi/3]
    l = abs(th - mp.pi / 3)
    lhs = mp.clsin(2, th) - Cl2
    worst = max(worst, lhs + 0.04 * min(l * l, l))
print("Thm 123 Step 5: max of [H - H(v-)] + 0.04 min(l^2, l) on L'' (grid) =", mp.nstr(worst, 4), "(<= 0)")
# Lemma P102 (ii): |c| <= 0.2/|t| implies |c| <= 0.2237 cos(eps)/|t| on 0 < eps <= arctan 1/2
print("Lemma P102 (ii): 0.2 / cos(arctan 1/2) =", mp.nstr(0.2 * mp.sqrt(5) / 2, 8), "<= 0.2237:", 0.2 * mp.sqrt(5) / 2 <= 0.2237)
