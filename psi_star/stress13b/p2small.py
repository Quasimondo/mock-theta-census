"""Round 13b, Priority 2 (the two cheap items): Lemma P90 (ii) of v110, region (b), as corrected in v124, on a grid; and Lemma Phi (i)
of v16 with the half residue: int_{R + i0} e^{-i u sigma}/sinh(pi sigma) d sigma = -i (1 + tanh(u/2)), on the line Im sigma = c > 0
(the contour passes above the pole at 0; for |Im u| < pi)."""
import mpmath as mp

mp.mp.dps = 30
print("(a) Lemma P90 (ii): A_b(t) = (1 - cos 2b cos 2t)/(2 sin 2b) against (1/2) tan b and (1/2) min(tan b, sin 2b), |t| <= b")
worst_old, worst_new, n = mp.inf, mp.inf, 0
first_fail = None
for i in range(1, 400):
    b = mp.pi / 2 * i / 400
    for j in range(0, 101):
        t = b * (2 * mp.mpf(j) / 100 - 1)
        A = (1 - mp.cos(2 * b) * mp.cos(2 * t)) / (2 * mp.sin(2 * b))
        d_old = A - mp.tan(b) / 2
        d_new = A - min(mp.tan(b), mp.sin(2 * b)) / 2
        n += 1
        if d_old < -mp.mpf(10) ** -25 and first_fail is None:
            first_fail = b
        worst_old = min(worst_old, d_old)
        worst_new = min(worst_new, d_new)
print("   %d points: min(A - tan(b)/2) = %s (first failure at b = %s deg); min(A - min(tan b, sin 2b)/2) = %s" % (n, mp.nstr(worst_old, 4),
      mp.nstr(mp.degrees(first_fail), 5), mp.nstr(worst_new, 4)))
b = mp.pi / 3
print("   at b = t = pi/3: A = %s (sqrt3/4 = %s), tan(b)/2 = %s" % (mp.nstr((1 - mp.cos(2 * b) ** 2) / (2 * mp.sin(2 * b)), 10),
      mp.nstr(mp.sqrt(3) / 4, 10), mp.nstr(mp.tan(b) / 2, 10)))
print("\n(b) Lemma Phi (i): int over Im sigma = c of e^{-i u sigma}/sinh(pi sigma), against -i(1 + tanh(u/2)) and -i tanh(u/2)")
for u in (mp.mpf("0.7"), mp.mpf("-2.3"), mp.mpc("1.1", "0.6"), mp.mpc("-0.4", "-1.2")):
    for c in (mp.mpf("0.3"), mp.mpf("0.7")):
        f = lambda x: mp.exp(-1j * u * (x + 1j * c)) / mp.sinh(mp.pi * (x + 1j * c))     # noqa: E731
        val = mp.quad(f, [-mp.inf, -5, 0, 5, mp.inf])
        r1 = -1j * (1 + mp.tanh(u / 2))
        r0 = -1j * mp.tanh(u / 2)
        print("   u = %-14s c = %s: |I - (-i(1 + tanh(u/2)))| = %s; |I - (-i tanh(u/2))| = %s" % (mp.nstr(u, 3), mp.nstr(c, 2),
              mp.nstr(abs(val - r1), 3), mp.nstr(abs(val - r0), 3)))
