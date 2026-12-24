"""Round 24a, Priority 2: Theorem 240 / Corollary 95 (v230): the radius 1.95 of the Borel function of the alpha_j,
and the relation of Theorem 240 (a) in the form it takes on the coefficients.
Own alpha_j (round 5, stored as sqrt(2/sqrt5) alpha_j; loader of round 23c)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "stress23c"))
import mpmath as mp
from p1 import load_alpha

a_st = load_alpha()
mp.mp.dps = 130
alpha = [x / mp.sqrt(2 / mp.sqrt(5)) for x in a_st]
J = len(alpha) - 1
print("== 24a.2 Theorem 240, Corollary 95: the alpha_j (%d values) ==" % (J + 1))
print("  alpha_0 = %s (should be 1)" % mp.nstr(alpha[0], 20))
print("  signs alpha_0..alpha_39: " + "".join("+" if x > 0 else "-" for x in alpha[:40]))
c = [alpha[j] / mp.gamma(j + mp.mpf(1) / 2) for j in range(J + 1)]
for j in (20, 40, 60, 70, 79):
    print("  j = %d: |c_{j-1}/c_j| = %.5f, |alpha_j/alpha_{j-1}|/j = %.5f, |alpha_j| 1.95^j/j! = %.2e" % (
        j, abs(c[j - 1] / c[j]), abs(alpha[j] / alpha[j - 1]) / j, abs(alpha[j]) * mp.mpf("1.95") ** j / mp.factorial(j)))
for lo, hi in ((40, 60), (50, 70), (59, 79)):
    xs = [mp.mpf(1) / j for j in range(lo, hi + 1)]
    ys = [c[j] / c[j - 1] for j in range(lo, hi + 1)]
    n = len(xs); sx = sum(xs); sy = sum(ys); sxx = sum(x * x for x in xs); sxy = sum(x * y for x, y in zip(xs, ys))
    b = (n * sxy - sx * sy) / (n * sxx - sx * sx); a = (sy - b * sx) / n
    print("  Domb-Sykes j = %d..%d: c_j/c_{j-1} = %.7f %+.4f/j: singularity at %.6f; exponent %.3f" % (lo, hi, a, b, 1 / a, -b / a - 1))
print("  2 pi^2/5 = %.6f (the text's 'true rate'); 1.95 is %.3f of it" % (2 * mp.pi ** 2 / 5, mp.mpf("1.95") / (2 * mp.pi ** 2 / 5)))
for L in (20, 30, 38):
    p, q = mp.pade(c[:2 * L + 1], L, L)
    zq = mp.polyroots(q[::-1], maxsteps=500, extraprec=500)
    zp = mp.polyroots(p[::-1], maxsteps=500, extraprec=500)
    good = [z for z in zq if min(abs(z - y) for y in zp) > mp.mpf(10) ** (-30)]
    good = sorted(good, key=abs)
    print("  Pade [%d/%d] of sum c_j sigma^j, poles without a nearby zero, nearest 4: %s" % (L, L, ", ".join("%.4f%+.4fi" % (mp.re(z), mp.im(z)) for z in good[:4])))
# Theorem 240 (a) with Lemma P298 (b): sum c_j(-1/phi) tau^j = sum alpha_j (-tau)^j, i.e. the Galois conjugate of alpha_j
# (c_j(-1/phi), alpha_j in Q(sqrt5)) is (-1)^j alpha_j: alpha_j rational for even j, a rational multiple of sqrt5 for odd j
print("  Theorem 240 (a) on coefficients: sigma(alpha_j) = (-1)^j alpha_j, i.e. alpha_j in Q for even j and in sqrt5 Q for odd j. PSLQ on [alpha_j, 1, sqrt5]:")
s5 = mp.sqrt(5)
for j in range(0, 16):
    rel = mp.pslq([alpha[j], mp.mpf(1), s5], maxcoeff=10 ** 40, maxsteps=10 ** 6)
    if rel is None:
        print("    j = %2d: no relation with coefficients <= 1e40" % j); continue
    k, a, b = rel
    print("    j = %2d: %s alpha_j = %s + %s sqrt5   -> %s" % (j, k, -a, -b, "parity OK" if ((j % 2 == 0 and b == 0) or (j % 2 == 1 and a == 0)) else "PARITY FAILS"))
print("  with the scaling 40^j j! alpha_j (the denominators above divide it), PSLQ on [40^j j! alpha_j, 1, sqrt5], coefficients <= 1e75:")
last_ok = -1
for j in range(11, 41):
    x = alpha[j] * mp.mpf(40) ** j * mp.factorial(j)
    rel = mp.pslq([x, mp.mpf(1), s5], maxcoeff=10 ** 75, maxsteps=10 ** 6)
    if rel is None:
        print("    j = %2d: no relation" % j); break
    k, a, b = rel
    if k == 0:
        print("    j = %2d: PSLQ returns a relation without alpha_j (the integer would exceed the accuracy of my alpha_j): stop" % j); break
    ok = (j % 2 == 0 and b == 0) or (j % 2 == 1 and a == 0)
    print("    j = %2d: k = %s, digits of the integer: %d -> %s" % (j, k, len(str(abs(a if a else b))), "parity OK" if ok else "PARITY FAILS"))
    if not ok:
        break
