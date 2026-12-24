"""Round 24a, Priority 2: Theorem 235 (v222): where are the singularities of the Borel transform b_i?
Own beta_j (round 4b fits, parity-corrected loader of round 23c; accurate to about j = 90).
b_i(xi) = sum c_j xi^j with c_j = beta_j / Gamma(j + 1/2) (up to the constant factor (2/sqrt3)^{1/2}(2pi)^{1/2} and
the e^{tau/8} convolution, which change no radius). Ratio test, Domb-Sykes, and Pade poles of the Borel series."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
from p1 import load_beta

beta = load_beta()
mp.mp.dps = 120
J = 90
w = [beta[j] / (mp.mpc(0, 1) ** j) for j in range(J + 1)]       # real by parity
print("== 24a.2 Theorem 235: the singularities of b_i ==")
print("  w_j = beta_j / i^j: imaginary parts at most %.1e (parity)" % max(abs(mp.im(x)) for x in w))
w = [mp.re(x) for x in w]
signs = "".join("+" if x > 0 else "-" for x in w[:40])
print("  signs of w_0..w_39: %s" % signs)
c = [w[j] / mp.gamma(j + mp.mpf(1) / 2) for j in range(J + 1)]
print("  ratio |c_{j-1}/c_j| (the radius estimate) and |beta_j/beta_{j-1}|/j:")
for j in (20, 40, 60, 70, 80, 85, 90):
    print("    j = %d: |c_{j-1}/c_j| = %.5f, |beta_j/beta_{j-1}|/j = %.5f" % (j, abs(c[j - 1] / c[j]), abs(beta[j] / beta[j - 1]) / j))
# Domb-Sykes: c_j/c_{j-1} = (1/z0)(1 - (1 + g)/j + ...): fit r_j = c_j/c_{j-1} linear in 1/j over a window
for lo, hi in ((50, 70), (60, 80), (70, 90)):
    xs = [mp.mpf(1) / j for j in range(lo, hi + 1)]
    ys = [c[j] / c[j - 1] for j in range(lo, hi + 1)]
    n = len(xs); sx = sum(xs); sy = sum(ys); sxx = sum(x * x for x in xs); sxy = sum(x * y for x, y in zip(xs, ys))
    b = (n * sxy - sx * sy) / (n * sxx - sx * sx); a = (sy - b * sx) / n
    print("  Domb-Sykes on j = %d..%d: c_j/c_{j-1} = %.6f %+.4f/j: singularity at zeta = %.6f (|.| = %.6f); exponent g = %.3f" % (lo, hi, a, b, 1 / a, abs(1 / a), -b / a - 1))
print("  V = Cl2(pi/3) = %.6f; zeta = i xi, so a real singularity in zeta at -V is xi = iV (the conjugate saddle value A1 - conj(A1) = iV)" % mp.clsin(2, mp.pi / 3))
# Pade of the Borel series in zeta
for L in (25, 30, 35):
    p, q = mp.pade(c[:2 * L + 1], L, L)
    roots = mp.polyroots(q[::-1], maxsteps=400, extraprec=400)
    roots = sorted(roots, key=lambda z: abs(z))
    print("  Pade [%d/%d] of sum c_j zeta^j: the 6 poles nearest 0: %s" % (L, L, ", ".join("%.4f%+.4fi" % (mp.re(z), mp.im(z)) for z in roots[:6])))
print("  (Pade orders above 35 use c_j beyond j = 70, where the beta_j fits lose accuracy; [40/40] gave a ring of spurious poles at |zeta| ~ 0.08)")
print("  so in xi = -i zeta the nearest singularity lies at |xi| ~ V = 1.015, outside the disc 0.48 by 0.535; the radius 0.48 is a property of the rectangle, not of b_i")
# Froissart check: a spurious pole of [35/35] has a zero of the numerator next to it
p, q = mp.pade(c[:71], 35, 35)
zp = mp.polyroots(p[::-1], maxsteps=400, extraprec=400)
zq = mp.polyroots(q[::-1], maxsteps=400, extraprec=400)
for z in sorted(zq, key=abs)[:2]:
    d = min(abs(z - y) for y in zp)
    print("  [35/35] pole %.4f%+.4fi: nearest zero of the numerator at distance %.1e (a Froissart doublet if tiny)" % (mp.re(z), mp.im(z), d))
