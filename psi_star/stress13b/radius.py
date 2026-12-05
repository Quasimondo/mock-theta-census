"""Round 13b: Lemma P102 (iii) on the radius arg x = 90 degrees (p = -e^{-|t|/2} real): |t| log|G(+-1)| against K = pi^2/6 and
|t| log|G'(+-1)| against K' = 11 pi^2/60 (the bounds are C |t|^-1 e^{K/|t|}, C |t|^-2 e^{K'/|t|}); my sums of thm124.py, two precisions."""
import mpmath as mp
from thm124 import values, el

print("Lemma P102 (iii) on the radius: |t| log|f| (bounds: K = pi^2/6 = 1.6449 for G, K' = 11 pi^2/60 = 1.8096 for G')")
for rs in ("0.3", "0.2", "0.1", "0.07", "0.05"):
    rho = mp.mpf(rs)
    D = int(40 + 1.9 / float(rho) / 2.3)
    mp.mp.dps = D + 40
    ang = mp.pi / 2
    v1, _ = values(rho, ang, D)
    v2, _ = values(rho, ang, D + 20)
    mp.mp.dps = D + 20
    out = []
    for key in (("G", 1), ("G", -1), ("Gp", 1), ("Gp", -1)):
        a, b = v1[key][0], v2[key][0]
        out.append("%s(%+d): %s (precisions agree to %s)" % (key[0], key[1], mp.nstr(rho * mp.log(abs(b)), 5), mp.nstr(abs(a - b) / abs(b), 2)))
    print("   |t| = %-5s %s; with the polynomial factors removed: G: %s, G': %s %s" % (rs, "; ".join(out),
          mp.nstr(rho * mp.log(abs(v2[("G", 1)][0]) * rho), 5), mp.nstr(rho * mp.log(abs(v2[("Gp", -1)][0]) * rho ** 2), 5), el()))
