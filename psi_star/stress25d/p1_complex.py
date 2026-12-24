# 25d, Priority 1: Theorem 2.3 (ii) of the paper at complex x near the edges a -> 0, 1:
# a = 0.02, 0.05, 0.95, 0.98, arg x = pi/12, pi/6, pi/3, |x| from 0.3 down to 0.01.
# I((a-1)/b) from Theorem 2.2 (the bilinear form, exact for x in H), in mpmath; the form with H(y; q) is checked
# against the double series D(u) at one point per a. Prediction:
#   (1/(2 pi b)) (2 pi t (1+W)/(1+2W))^{1/2} e^{V_{-1}(w0)/t},  root with Re(i * root) > 0.
import math, cmath, time
import mpmath as mp
from zlib25 import shape

def Hser(y, q, eps, logq):
    """H(y; q) = sum y^m q^{m^2/4}/(q;q)_m and its even and odd parts; q^{1/4} = exp(logq/4) with logq given
    through x (2 pi i x for q, -2 pi i/x for p^2), not the principal branch"""
    He = mp.mpc(0); Ho = mp.mpc(0); poch = mp.mpc(1); m = 0
    while True:
        term = y**m * mp.exp(logq * m * m / 4) / poch
        if m % 2 == 0: He += term
        else: Ho += term
        m += 1
        poch *= (1 - q**m)
        if abs(term) < eps and m > 20: return He + Ho, He, Ho

def I_bilinear(ap, x):
    """I(a'/b) = c e^{-pi i a'^2/(2x)} [H_e(zeta;q) H(-zt p; p^2) + H_o(zeta;q) H(zt p; p^2)], zeta = e^{pi i a'}, zt = e^{pi i a'/x}"""
    q = mp.exp(2j * mp.pi * x); p = mp.exp(-1j * mp.pi / x)
    c = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * mp.exp(2j * mp.pi * x * (-mp.mpf(1) / 24)) * mp.exp(-1j * mp.pi * (mp.mpf(1) / 12) / x)
    zeta = mp.exp(1j * mp.pi * ap); zt = mp.exp(1j * mp.pi * ap / x)
    eps = mp.mpf(10)**(-mp.mp.dps + 5)
    H, He, Ho = Hser(zeta, q, eps, 2j * mp.pi * x)
    Hm, _, _ = Hser(-zt * p, p * p, eps, -2j * mp.pi / x); Hp, _, _ = Hser(zt * p, p * p, eps, -2j * mp.pi / x)
    return c * mp.exp(-1j * mp.pi * ap**2 / (2 * x)) * (He * Hm + Ho * Hp)

def D_double(u, x, K=200, N=8):
    """D(u) of Theorem 2.2 directly (check)"""
    q = mp.exp(2j * mp.pi * x); p = mp.exp(-1j * mp.pi / x); b = mp.sqrt(x)
    s = mp.mpc(0); pk = mp.mpc(1)
    for k in range(K):
        if k: pk *= (1 - q**k)
        pn = mp.mpc(1)
        for n in range(N):
            if n: pn *= (1 - p**(2 * n))
            s += (-1)**(k * n + n) * mp.exp(1j * mp.pi * u * (b * k + n / b)) * mp.exp(2j * mp.pi * x * k * k / 4) * mp.exp(-1j * mp.pi * (mp.mpf(n * n) / 2 + n) / x) / (pk * pn)
    return s

def prediction(a, x):
    W, W1, w0, w1 = shape(a)
    t = -2j * mp.pi * x; b = mp.sqrt(x)
    V = -mp.mpc(w0)**2 / 2 - 2j * mp.pi * (a - 1) * mp.mpc(w0) + mp.polylog(2, -mp.exp(mp.mpc(w0)))
    root = mp.sqrt(2 * mp.pi * t * (1 + W) / (1 + 2 * W))
    if mp.re(1j * root) < 0: root = -root
    return root * mp.exp(V / t) / (2 * mp.pi * b), t

if __name__ == "__main__":
    t0 = time.time()
    mp.mp.dps = 90
    # check of the H form against the double series
    for a in (0.02, 0.98):
        x = mp.mpf("0.2") * mp.exp(1j * mp.pi / 6); b = mp.sqrt(x); u = (a - 1) / b
        c = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * mp.exp(2j * mp.pi * x * (-mp.mpf(1) / 24)) * mp.exp(-1j * mp.pi / (12 * x))
        Dd = c * mp.exp(-1j * mp.pi * u**2 / 2) * D_double(u, x)
        print("Theorem 2.2, H form against the double series D(u), a = %g, x = 0.2 e^{i pi/6}: %s" % (a, mp.nstr(abs(I_bilinear(a - 1, x) / Dd - 1), 3)))
    print("Theorem 2.3 (ii) at complex x: (ratio - 1)/|t| with ratio = I((a-1)/b) / prediction")
    for a in (0.02, 0.05, 0.95, 0.98):
        W, W1, w0, w1 = shape(a)
        for phi_name, phi in (("pi/12", mp.pi / 12), ("pi/6", mp.pi / 6), ("pi/3", mp.pi / 3)):
            row = []
            for r in ("0.3", "0.1", "0.05", "0.03", "0.02", "0.01"):
                x = mp.mpf(r) * mp.exp(1j * phi)
                if mp.re(1 / x) < 1.5: continue     # the range of Section 5
                I = I_bilinear(a - 1, x)
                pred, t = prediction(a, x)
                row.append("%s: %s" % (r, mp.nstr((I / pred - 1) / abs(t), 4)))
            print("  a = %g, arg x = %s: %s" % (a, phi_name, "; ".join(row)), flush=True)
    print("[%.0f s]" % (time.time() - t0))
