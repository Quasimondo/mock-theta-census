# 25d, Priority 1: Theorem 2.5 of the paper at the edges a -> 0 and a -> 1, X up to 400.
# Every value is cross-checked against Theorem 2.4 (the finite sum); rows where the three terms do not
# reproduce the finite sum to 1e-8 relative are flagged.
#   Pi = (1+W) W^{1/2} (pi/(t(1+2W)))^{1/2} e^{(V_{-1}(w0) + pi^2/12)/t},  kappa = X Vol/(2 pi)
#   F = Pi (1 + rho1) + E_J + E_dec,  E_J = i P e^{-pi i a} J(a/b),  -i P e^{-pi i a} I((a-1)/b) = Pi (1 + rho1),
#   E_dec = i P e^{-pi i a} z^X I(a/b),  |E_dec| = (X/2)^{1/2} (|W|/|1+2W|)^{1/2} e^{-kappa} (1 + rho2)
import sys, math, cmath, time
import numpy as np, mpmath as mp
from zlib25 import *

def vol(a):
    W, W1, w0, w1 = shape(a)
    xi = -W
    return abs(float(mp.im(mp.polylog(2, xi))) + cmath.phase(1 - xi) * math.log(abs(xi)))

def run(a, X):
    x = 1.0 / X; t = -2j * math.pi * x
    F = Faddeev(x)
    W, W1, w0, w1 = shape(a)
    I0, _ = I_grow(a, x, F)          # the paper's contour C (Section 8.1)
    I1 = I_dec(a, x, F)              # the horizontal line through w1 (Section 7)
    J = J_line(a, x, F)              # L, delta = pi/4
    P = P_real(x); z = cmath.exp(2j * math.pi * a); ph = cmath.exp(-1j * math.pi * a)
    fs = F_root(a, X)
    rhs = 1j * P * ph * (J - I0 + z**X * I1)
    chk = abs(rhs - fs) / abs(fs)
    V = vol(a); kap = X * V / (2 * math.pi)
    Pi = (1 + W) * cmath.exp(w0 / 2) * cmath.sqrt(math.pi / (t * (1 + 2 * W))) * cmath.exp((Vk(w0, a, -1) + math.pi**2 / 12) / t)
    rho1 = (-1j * P * ph * I0) / Pi - 1
    EJ = 1j * P * ph * J
    Ed = 1j * P * ph * z**X * I1
    rho2 = abs(Ed) / (math.sqrt(X / 2) * math.sqrt(abs(W) / abs(1 + 2 * W)) * math.exp(-kap)) - 1
    return dict(chk=chk, Xr1=X * abs(rho1), Xr2=X * rho2, EJn=abs(EJ) * 2 * math.sqrt(2) * math.sin(math.pi * a), kappa=kap,
                absPi=abs(Pi), absPi_formula=math.sqrt(X / 2) * math.sqrt(abs((1 + W) / (1 + 2 * W))) * math.exp(kap), F=abs(fs))

if __name__ == "__main__":
    t0 = time.time()
    As = [0.01, 0.02, 0.05, 0.95, 0.98]
    Xs = [10, 20, 40, 80, 120, 160, 200, 300, 400]
    print("a, X: Thm 2.4 check | X|rho1| | X rho2 | |E_J| 2 sqrt2 sin(pi a) | kappa | |Pi| / formula")
    res = {}
    for a in As:
        print("== a = %g, Vol(z) = %.6f, Im w0 = %.6f (pi - Im w0 = %.4f) ==" % (a, vol(a), shape(a)[2].imag, math.pi - shape(a)[2].imag), flush=True)
        for X in Xs:
            r = run(a, X)
            res[(a, X)] = r
            flag = "" if r["chk"] < 1e-8 else "   <- not reproduced, not used"
            print("  %6d  %.1e | %8.4f | %+8.4f | %.4f | %7.3f | %.6f%s [%.0f s]" % (X, r["chk"], r["Xr1"], r["Xr2"], r["EJn"], r["kappa"], r["absPi"] / r["absPi_formula"], flag, time.time() - t0), flush=True)
    # C(a): the largest X|rho1| over the computed X, and its value at X = 400
    print("== C(a) needed over X <= 400 (max X|rho1|), the value at X = 400, and the trend between X = 300 and 400 ==")
    for a in As:
        vals = [res[(a, X)]["Xr1"] for X in Xs if res[(a, X)]["chk"] < 1e-8]
        print("  a = %g: max %.3f, at X = 400 %.3f, X = 300 %.3f, X = 200 %.3f" % (a, max(vals), res[(a, 400)]["Xr1"], res[(a, 300)]["Xr1"], res[(a, 200)]["Xr1"]))
    print("[%.0f s]" % (time.time() - t0))
