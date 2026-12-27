"""v283 Theorem 326: on which part of the t-plane does M_j = B_j hold?   (Claude Fable 5.2, 27 Dec 2026)

Run without arguments (about one minute):  python3 psi_star/v283/check_t326_range_fable.py
Own code; nothing imported.

The Lean session found that the last sentence of the proof of Theorem 326 mixes two cut planes: M_j is
holomorphic on the plane cut along x <= 0 (that is, along arg t = 90 deg), B_j on the plane cut along
t <= 0 (arg t = 180 deg).  They agree on the component -180 deg < arg t < 90 deg of the common domain.
On 90 deg < arg t < 180 deg the function M_j (which is holomorphic across arg t = -180 deg, the negative
imaginary x-axis) is the continuation of B_j across its cut t < 0 FROM BELOW, while the text's B_j there is
the principal value, continued from above.  So the text's claim on that sector holds if and only if B_j
is single-valued around t = 0.  This script tests that: it continues B_j from arg t = -160 deg across the
cut by its Taylor series (radius of convergence 1 = distance to t = 0) and compares with the principal
value at arg t = 176, 172, 168 deg.  They differ by 1.58 (B_0) and 2.56 (B_1) at |t| = 1.

B_j(t) = (60 t/pi)^{1/2} L(r_j, 10 t), r_0 = 1/5, r_1 = 2/5,
L(r, alpha) = int_0^inf e^{-3 alpha v^2/2} (cosh((3r-2) alpha v) + cosh((3r-1) alpha v))/cosh(3 alpha v/2) dv,
continued to the t-cut plane by the ray u = alpha v with arg u = (arg t)/2 (Lemma P396 (1) of v283).
"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, cosh, quad, nstr

mp.dps = 25
FAIL = []

def check(name, ok, info=''):
    print(('  ok    ' if ok else '  FAIL  ') + name + ('   ' + info if info else ''))
    if not ok:
        FAIL.append(name)

def B(t, r):
    d = exp(1j * mp.arg(t) / 2)
    f = lambda s: exp(-3 * (d * s) ** 2 / (20 * t)) * (cosh((3 * r - 2) * d * s) + cosh((3 * r - 1) * d * s)) / cosh(1.5 * d * s) * d
    pts = sorted(set([0.0, 0.5, 40.0] + [float(mpf(k) * pi / 3) for k in range(1, 12, 2)]))
    return sqrt(60 * t / pi) * quad(f, pts) / (10 * t)

def main():
    for r, name in ((mpf(1) / 5, 'B_0'), (mpf(2) / 5, 'B_1')):
        print(name)
        t0 = mpc(0.7, 0.4)
        plain = sqrt(60 * t0 / pi) * quad(lambda v: exp(-15 * t0 * v * v) * (cosh((3 * r - 2) * 10 * t0 * v)
                                          + cosh((3 * r - 1) * 10 * t0 * v)) / cosh(15 * t0 * v), [0, 0.5, 3])
        check('the rotated ray gives the Mordell integral at t = 0.7 + 0.4i', abs(B(t0, r) - plain) < mpf(10) ** -20)
        tc = exp(-1j * pi * 160 / 180)
        rad, K, NT = mpf('0.3'), 96, 40           # circle inside the principal domain (0.3 < sin 20 deg)
        vals = [B(tc + rad * exp(2j * pi * k / K), r) for k in range(K)]
        coef = [sum(vals[k] * exp(-2j * pi * k * n / K) for k in range(K)) / K / rad ** n for n in range(NT)]
        tin = exp(-1j * pi * 172 / 180)
        err = abs(sum(coef[n] * (tin - tc) ** n for n in range(NT)) - B(tin, r))
        check('the Taylor series at arg t = -160 deg reproduces B at arg t = -172 deg', err < mpf(10) ** -15, nstr(err, 3))
        for deg in (176, 172, 168):
            ts = exp(1j * pi * deg / 180)
            cont = sum(coef[n] * (ts - tc) ** n for n in range(NT))
            dif = abs(cont - B(ts, r))
            check('arg t = %d deg: continued from below %s, principal value %s' % (deg, nstr(cont, 8), nstr(B(ts, r), 8)),
                  dif > 1, 'they differ by %s' % nstr(dif, 5))
    print()
    print('ALL CHECKS PASSED: B_j is not single-valued around t = 0, so M_j = B_j fails on 90 deg < arg t < 180 deg'
          if not FAIL else 'FAILED: ' + '; '.join(FAIL))
    return 0 if not FAIL else 1

if __name__ == '__main__':
    sys.exit(main())
