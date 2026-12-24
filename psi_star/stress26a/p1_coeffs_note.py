# 26a: the exact a_j, b_j of p1_coeffs.py against the values printed by v45 (psi_star/v45/run_log.txt, data only, j <= 14),
# and the growth rates: a_{j+1}/(j a_j) -> -1/(2 pi^2/5)?  and |b_{j+1}|/(j |b_j|) -> 1/Cl_2(pi/3) (v45, v212 "true rates").
import re, ast
import mpmath as mp
from bessel26 import load_coeffs, coeff_values
mp.mp.dps = 50
C = load_coeffs()
a = coeff_values(C, 'a', 170); b = coeff_values(C, 'b', 170)
lines = open("../v45/run_log.txt").read().splitlines()
al = ast.literal_eval(re.search(r"alpha_j: (\[.*\])", "\n".join(lines)).group(1))
be = ast.literal_eval(re.search(r"beta_j: (\[.*\])", "\n".join(lines)).group(1))
ea = max(abs(float(a[j]) - float(al[j])) / abs(float(al[j])) for j in range(15))
eb = max(abs(complex(b[j]) - complex(be[j].replace(" ", ""))) / abs(complex(be[j].replace(" ", ""))) for j in range(15))
print("against v45's printed alpha_j, beta_j (6 digits), j <= 14: max relative difference %.1e, %.1e" % (ea, eb))
V = mp.clsin(2, mp.pi / 3)
for j in (20, 40, 80, 120, 160, 168):
    print("  j = %3d: a_{j+1}/(j a_j) = %+.6f (2 pi^2/5 rate: -1/3.9478 = %.6f);  b_{j+1}/(j b_j) = %s (1/V = %.6f)"
          % (j, float(a[j + 1] / (j * a[j])), -5 / (2 * float(mp.pi)**2), mp.nstr(b[j + 1] / (j * b[j]), 7), 1 / float(V)))
