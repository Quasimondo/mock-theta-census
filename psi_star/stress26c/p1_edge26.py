# 26c, Priority 1: Theorem 2.5 of the paper at a = 0.002, 0.005 (X to 4000) and a = 0.95, 0.98 (X to 1600).
# Pi (1 + rho1) = -i P e^{-pi i a} I((a-1)/b) is obtained from Theorem 2.4 (proved; in Lean as N51.n51_thm14):
#   Pi (1 + rho1) = F(z; q0) - E_J - E_dec,  E_J = i P e^{-pi i a} J(a/b),  E_dec = i P e^{-pi i a} z^X I(a/b),
# with F the finite sum (mpmath, 40 + X/3 digits), J on L (delta = pi/12), I(a/b) on the horizontal line through w1 (fad26).
# Where the straight line through w0 in the direction of steepest descent works, I((a-1)/b) is also computed directly and
# Theorem 2.4 is reported as a check ("chk"; '-' where that line fails, i.e. the check is not available).
# Printed: X rho1 (complex), X rho2, |E_J| 2 sqrt2 sin(pi a), kappa, and R = (rho1 - (e^{t/6} - 1))/(W e^{-2 kappa}) with
# arg R/pi against the law R = -z^{X/2} e^{3 pi i X/5} found here (25d had -z^{X/2}, from X with X/2 = 0 mod 5 only; the
# factor e^{3 pi i X/5} was found by runs at X = 102 ... 1006, independent of a); the predicted peak |W| pi/(e Vol) at X = pi/Vol.
import sys, math, cmath, time
import mpmath as mp
from fad26 import Fad, line
from zcommon26 import shape, P_val, F_root, Pi_val

def run(a, X, direct=False):
    F = Fad(X); x = 1.0 / X; t = -2j * math.pi / X
    W, W1, w0, w1, vol = shape(a)
    J, _ = line(F, a, 0j, cmath.exp(-1j * math.pi / 12), kernel=True)
    # I(a/b): for a > 1/2 the horizontal line through w1 (Section 7); for a < 1/2 that line decays too slowly at the ends
    # (slope arg(1 + W1) ~ -a), so the line through w1 is tilted by theta = 0.1 (direction e^{-i theta}); its right half meets
    # the zeros of Phi (Im w <= -pi(1 + x)) only after r = (pi - |Im w1|)/sin(0.1) > 30, where the integrand is negligible.
    if a > 0.5: I1, _ = line(F, a, complex(w1), 1.0)
    else: I1, _ = line(F, a, complex(w1), cmath.exp(-0.1j))
    mp.mp.dps = 30
    P = P_val(X); z = mp.exp(2j * mp.pi * a); ph = mp.exp(-1j * mp.pi * a)
    EJ = 1j * P * ph * J; Ed = 1j * P * ph * z**X * I1
    Fs = F_root(a, X)
    with mp.workdps(40):
        Pi = Pi_val(a, X)
        r1 = (Fs - EJ - Ed) / Pi - 1
        kap = X * vol / (2 * mp.pi)
        r2 = abs(Ed) / (mp.sqrt(X / 2) * mp.sqrt(abs(W) / abs(1 + 2 * W)) * mp.exp(-kap)) - 1
        R = (r1 - (mp.exp(mp.mpf(1) * t / 6) - 1)) / (W * mp.exp(-2 * kap))
    chk = None
    if direct:
        try:
            Vpp = complex(-(1 + 2 * W) / (1 + W)); d = cmath.sqrt(-t / Vpp); d /= abs(d)
            I0, _ = line(F, a - 1, complex(w0), d)
            rhs = complex(1j * P * ph) * (J - I0 + complex(z)**X * I1)
            chk = abs(rhs - complex(Fs)) / abs(complex(Fs))
        except Exception:
            chk = None
    return dict(Xr1=complex(X * r1), Xr2=float(X * r2), EJn=float(abs(EJ) * 2 * math.sqrt(2) * math.sin(math.pi * a)),
                kap=float(kap), R=complex(R), chk=chk, W=complex(W), vol=float(vol))

if __name__ == "__main__":
    t0 = time.time()
    plan = [(0.002, [100, 260, 400, 520, 702, 1004, 1506, 2000, 3002, 4000]), (0.005, [50, 100, 208, 300, 502, 1004, 2002, 4000]),
            (0.95, [100, 400, 800, 1600]), (0.98, [100, 400, 800, 1600])]
    if len(sys.argv) > 1: plan = [p for p in plan if str(p[0]) in sys.argv[1].split(",")]
    for a, Xs in plan:
        W, W1, w0, w1, vol = shape(a)
        print("== a = %g: W = %s, Vol = %.7f, predicted peak of X|rho1|: |W| pi/(e Vol) = %.2f at X = pi/Vol = %.0f; 0.62/a = %.1f =="
              % (a, mp.nstr(W, 6), float(vol), float(abs(W) * mp.pi / (mp.e * vol)), float(mp.pi / vol), 0.62 / a), flush=True)
        for X in Xs:
            r = run(a, X, direct=(X <= 400))
            chk = "%.1e" % r["chk"] if r["chk"] is not None else "-"
            print("  X = %4d: chk %s | X rho1 = %+9.4f %+9.4fi, |X rho1| = %8.4f | X rho2 = %+.4f | |E_J| 2sqrt2 sin = %.4f | kappa = %7.3f | |R| = %.4f, (arg R/pi - (aX - 1 + 3X/5)) mod 2 = %+.4f [%.0f s]"
                  % (X, chk, r["Xr1"].real, r["Xr1"].imag, abs(r["Xr1"]), r["Xr2"], r["EJn"], r["kap"], abs(r["R"]),
                     ((cmath.phase(r["R"]) / math.pi - (a * X - 1 + 0.6 * X)) + 1) % 2 - 1, time.time() - t0), flush=True)
