"""Addendum v124: the points of a second audit by another model (v110, v16, v19, v15).

  python3 constants.py        (about ten seconds)

 1. Lemma P90 (ii) of v110: A_beta(t) = (1 - cos 2beta cos 2t)/(2 sin 2beta) against tan(beta)/2 and against
    min(tan beta, sin 2beta)/2 for |t| <= beta, 0 < beta < pi/2.
 2. Lemma Phi of v16: the two Fourier integrals over R + i0.
 3. Theorem 6 of v19: Im Li_2(r e^{i theta}) >= 0; a lower bound for Cl_2(pi/3) from four brackets of its series, exactly.
 4. Proposition 1 of v15: -lambda at 70 degrees and the bound for kappa.
"""
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 30
ok = True


def check(c):
    global ok
    ok = ok and bool(c)
    return "" if c else "   <-- FAILS"


A = lambda b, t: (1 - mp.cos(2*b)*mp.cos(2*t))/(2*mp.sin(2*b))
print("1. A_beta(t) at beta = t = pi/3: %s; tan(beta)/2 = %s; sin(2 beta)/2 = %s" % (mp.nstr(A(mp.pi/3, mp.pi/3), 8), mp.nstr(mp.tan(mp.pi/3)/2, 8), mp.nstr(mp.sin(2*mp.pi/3)/2, 8)))
w_old = w_new = mp.inf; w_small = mp.inf
for i in range(1, 200):
    b = mp.pi/2*i/200
    for j in range(-50, 51):
        t = b*j/50
        w_old = min(w_old, A(b, t) - mp.tan(b)/2)
        w_new = min(w_new, A(b, t) - min(mp.tan(b), mp.sin(2*b))/2)
        if b <= mp.pi/4: w_small = min(w_small, A(b, t) - mp.tan(b)/2)
print("   smallest value of A - tan(beta)/2 on the grid: %s (negative: the bound as printed fails for beta > pi/4); for beta <= pi/4 only: %s;"
      " of A - min(tan beta, sin 2 beta)/2: %s" % (mp.nstr(w_old, 4), mp.nstr(w_small, 3), mp.nstr(w_new, 3)) + check(w_old < 0 and w_small > -mp.mpf(10)**(-25) and w_new > -mp.mpf(10)**(-25)))

print("2. the Fourier integrals over the line Im sigma = 0.3 (which is R + i0 moved up, below the pole at i)")
worst1 = worst2 = worst3 = 0
for u in (mp.mpf("-2.5"), mp.mpf("0.4"), mp.mpc("1.3", "1.1"), mp.mpc("-0.7", "-2.0")):
    line = lambda f: mp.quad(lambda s: f(s + 0.3j), mp.linspace(-70, 70, 141))
    I1 = line(lambda z: mp.exp(-1j*u*z)/mp.sinh(mp.pi*z))
    I2 = line(lambda z: mp.exp(-1j*u*z)/(2*z*mp.sinh(mp.pi*z)))
    worst1 = max(worst1, abs(I1 + 1j*(1 + mp.tanh(u/2))))
    worst2 = max(worst2, abs(I2 + mp.log(1 + mp.exp(u))))
    worst3 = max(worst3, abs(I1 + 1j*mp.tanh(u/2)))
print("   int e^(-i u s)/sinh(pi s) + i (1 + tanh(u/2)): %s; int e^(-i u s)/(2 s sinh(pi s)) + log(1 + e^u): %s; the first integral against -i tanh(u/2) alone: %s"
      % (mp.nstr(worst1, 3), mp.nstr(worst2, 3), mp.nstr(worst3, 3)) + check(worst1 < 1e-18 and worst2 < 1e-18 and abs(worst3 - 1) < 1e-18))

w = min(mp.im(mp.polylog(2, r*mp.exp(1j*th))) for r in [mp.mpf(k)/20 for k in range(1, 20)] for th in [mp.pi*j/200 for j in range(201)])
print("3. smallest value of Im Li_2(r e^(i theta)), 0 < r < 1, 0 <= theta <= pi, on a grid: %s" % mp.nstr(w, 3) + check(w > -mp.mpf(10)**(-25)))
S = sum(Fraction(1, (6*k + 1)**2) + Fraction(1, (6*k + 2)**2) - Fraction(1, (6*k + 4)**2) - Fraction(1, (6*k + 5)**2) for k in range(4))
pos = all(Fraction(1, (6*k + 1)**2) + Fraction(1, (6*k + 2)**2) - Fraction(1, (6*k + 4)**2) - Fraction(1, (6*k + 5)**2) > 0 for k in range(50))
print("   four brackets of the series of Cl_2(pi/3): %s = %s; the note's fraction: %s" % (S, mp.nstr(mp.mpf(S.numerator)/S.denominator, 10), S == Fraction(414173156523019011, 353923048141062400))
      + check(S > Fraction(11702, 10000) and pos))
lo = mp.mpf("0.866")*mp.mpf("1.1702") - mp.mpf("0.8225")
print("   0.866 * 1.1702 - 0.8225 = %s; Cl_2(pi/3) - pi^2/12 = %s (the proof of v19 needs 0.19)" % (mp.nstr(lo, 7), mp.nstr(mp.clsin(2, mp.pi/3) - mp.pi**2/12, 8))
      + check(lo > mp.mpf("0.19") and mp.sqrt(3)/2 > mp.mpf("0.866") and mp.pi**2/12 < mp.mpf("0.8225")))

lam = -mp.log(1 - mp.exp(-mp.pi/2*mp.cot(mp.radians(70))))
k1 = mp.pi/2*mp.cos(mp.radians(50)) - mp.mpf("0.832")*mp.sin(mp.radians(50)); k0 = mp.pi/2*mp.cos(mp.radians(60)) - mp.log(2)*mp.sin(mp.radians(60))
print("4. -lambda at 70 degrees = %s (the proof of v15 had 0.831 as an upper bound); with 0.832: kappa >= %s; the other region: %s"
      % (mp.nstr(lam, 9), mp.nstr(k1, 6), mp.nstr(k0, 6)) + check(mp.mpf("0.831") < lam < mp.mpf("0.832") and k1 > mp.mpf("0.372") and k0 > mp.mpf("0.185")))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
