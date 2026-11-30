"""Priority 2, the test as the brief poses it: Borel-Pade resummation of the primary expansion at q = -1 for real w, against
O(-e^{-w}) summed directly; v48 predicts exact - resummed = (O(-p) - 1) x resummed, p = e^{-pi^2/w}.

 O(-e^{-w}) = e^{A/w} f+(w) + e^{-A/w} f-(w), A = i Cl2/2, f- = conj f+ for real w (own coefficients, own_layers.pkl, 58 terms).
 f+(w) = c_0 + int_0^inf e^{-z/w} B(z) dz, B(z) = sum_{j>=1} c_j z^{j-1}/Gamma(j), B replaced by its diagonal Pade approximant
 [M/M]; the integral along arg z = +-delta (lateral sums) and on the real axis. Two orders M for the error.
"""
import os
import pickle
from core5 import *

HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 60
import count
lays = count.load_dict(pickle.load(open(os.path.join(HERE, "own_layers.pkl"), "rb")))
c = lays[(2, 1, 1)]
A = I * mp.clsin(2, PI / 3) / 2


def pade_B(M):
    b = [c[j + 1] / mp.gamma(j + 1) for j in range(2 * M + 1)]
    P, Q = mp.pade(b, M, M)
    return lambda z: mp.polyval(P[::-1], z) / mp.polyval(Q[::-1], z), Q


def resum(w, M, delta=0):
    B, Q = pade_B(M)
    u = mp.exp(I * delta)
    f = lambda s: mp.exp(-s * u / w) * B(s * u) * u
    return c[0] + mp.quad(f, [0, 1, 4, 16, 64, mp.inf])


print("Pade poles of the Borel transform nearest to the positive real axis (M = 27): ", end="")
_, Q = pade_B(27)
roots = mp.polyroots(Q[::-1], maxsteps=200, extraprec=200)
near = sorted(roots, key=lambda z: abs(mp.arg(z)))[:4]
print(", ".join(mp.nstr(z, 6) for z in near))
print("   (expected singularities on the imaginary axis: +-i Cl2 = +-%s i, and multiples)" % mp.nstr(mp.clsin(2, PI / 3), 6))
print("\n   w      p = e^{-pi^2/w}   M=27 vs M=24 (resummation error)   lateral +-0.05 rad vs real   (exact - resummed)/(p resummed)   (exact - resummed)/resummed - (O(-p) - 1)")
for w in [mp.mpf(x) for x in ("0.3", "0.4", "0.5", "0.7", "1", "1.4", "2")]:
    fp = resum(w, 27)
    fp2 = resum(w, 24)
    fl = resum(w, 27, 0.05)
    fr = resum(w, 27, -0.05)
    prim = 2 * mp.re(mp.exp(A / w) * fp)
    prim2 = 2 * mp.re(mp.exp(A / w) * fp2)
    ex, _ = O_direct(-mp.exp(-w), 50)
    p = mp.exp(-PI ** 2 / w)
    Op = 1 - p - 2 * p ** 3 - 2 * p ** 5 + p ** 6 - 3 * p ** 7 + p ** 8 - 3 * p ** 9
    r = (ex - prim) / prim
    print("   %-5s  %-16s  %-33s  %-27s  %-33s  %s" % (mp.nstr(w, 3), mp.nstr(p, 4), mp.nstr(abs(prim - prim2) / abs(prim), 3),
                                                      mp.nstr(max(abs(fl - fp), abs(fr - fp)) / abs(fp), 3), mp.nstr(r / p, 10), mp.nstr(r - (Op - 1), 3)))

print("\nthe p^2 term at real w, against the Pade order M and the direction delta of the Laplace contour (above the Pade pole near"
      " pi^2 + i Cl2 = %s for delta > %.4f):" % (mp.nstr(PI ** 2 + I * mp.clsin(2, PI / 3), 5), float(mp.atan(mp.clsin(2, PI / 3) / PI ** 2))))
for w in [mp.mpf(x) for x in ("1.4", "2")]:
    ex, _ = O_direct(-mp.exp(-w), 50)
    p = mp.exp(-PI ** 2 / w)
    cells = []
    for M in (18, 21, 24, 27):
        for d in (0, 0.2):
            fp = resum(w, M, d)
            prim = 2 * mp.re(mp.exp(A / w) * fp)
            r = (ex - prim) / prim
            cells.append("M %d, delta %.1f: r/p = %s, (r + p)/p^2 = %s" % (M, d, mp.nstr(r / p, 6), mp.nstr((r + p) / p ** 2, 5)))
    print("   w = %s (p = %s):\n      %s" % (mp.nstr(w, 3), mp.nstr(p, 4), "\n      ".join(cells)))
