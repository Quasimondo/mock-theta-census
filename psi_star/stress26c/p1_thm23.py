# 26c, Priority 1: Theorem 2.3 (ii) of the paper at complex x, |x| = 0.005, 0.002 (25d: down to 0.01), a = 0.02, 0.05, 0.95,
# 0.98, arg x = pi/12, pi/6, pi/3. I((a-1)/b) from the bilinear form of Theorem 2.2 (written new, mpmath):
#   I(a'/b) = c e^{-pi i a'^2/(2x)} [H_e(zeta; q) H(-zt p; p^2) + H_o(zeta; q) H(zt p; p^2)],  zeta = e^{pi i a'}, zt = e^{pi i a'/x},
#   c = e^{-pi i/4} 2^{-1/2} q^{-1/24} p^{1/12},  H(y; Q) = sum y^m Q^{m^2/4}/(Q; Q)_m, fractional powers through x.
# The form is checked against the double series D(u) of Theorem 2.2 at one point first. Printed: (ratio - 1)/|t|,
# ratio = I((a-1)/b) / prediction, prediction = (1/(2 pi b)) (2 pi t (1+W)/(1+2W))^{1/2} e^{V_{-1}(w0)/t}.
import math, time
import mpmath as mp
from zcommon26 import shape, Vk

def H_parts(y, logQ, Q, eps):
    He = Ho = mp.mpc(0); pc = mp.mpc(1); m = 0; small = 0
    while True:
        term = y**m * mp.exp(logQ * m * m / 4) / pc
        if m % 2: Ho += term
        else: He += term
        m += 1; pc *= (1 - Q**m)
        if abs(term) < eps: small += 1
        else: small = 0
        if small > 5 and m > 10: return He + Ho, He, Ho

def I_bil(ap, x):
    b = mp.sqrt(x); lq = 2j * mp.pi * x; lp = -1j * mp.pi / x
    q = mp.exp(lq); p = mp.exp(lp)
    zeta = mp.exp(1j * mp.pi * ap); zt = mp.exp(1j * mp.pi * ap / x)
    eps = mp.mpf(10)**(-mp.mp.dps + 10)
    _, He, Ho = H_parts(zeta, lq, q, eps)
    Hm, _, _ = H_parts(-zt * p, 2 * lp, p * p, eps); Hp, _, _ = H_parts(zt * p, 2 * lp, p * p, eps)
    c = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * mp.exp(-lq / 24) * mp.exp(lp / 12)
    return c * mp.exp(-1j * mp.pi * ap * ap / (2 * x)) * (He * Hm + Ho * Hp)

def D_double(u, x, K=60):
    b = mp.sqrt(x); lq = 2j * mp.pi * x; lp = -1j * mp.pi / x; q = mp.exp(lq); p = mp.exp(lp)
    s = mp.mpc(0); pk = mp.mpc(1)
    for k in range(K):
        pn = mp.mpc(1)
        for n in range(8):
            s += (-1)**(k * n + n) * mp.exp(1j * mp.pi * u * (b * k + n / b)) * mp.exp(lq * k * k / 4) * mp.exp(lp * (mp.mpf(n * n) / 2 + n)) / (pk * pn)
            pn *= (1 - p**(2 * (n + 1)))
        pk *= (1 - q**(k + 1))
    return s

if __name__ == "__main__":
    t0 = time.time()
    mp.mp.dps = 40
    x = 0.2 * mp.exp(1j * mp.pi / 6); u = 0.37 / mp.sqrt(x)
    c = mp.exp(-1j * mp.pi / 4) / mp.sqrt(2) * mp.exp(-2j * mp.pi * x / 24) * mp.exp(-1j * mp.pi / (12 * x))
    lhs = I_bil(0.37, x); rhs = c * mp.exp(-1j * mp.pi * u * u / 2) * D_double(u, x)
    print("Theorem 2.2: H form against the double series D(u) at x = 0.2 e^{i pi/6}, a = 0.37: %.1e" % float(abs(lhs / rhs - 1)))
    print("(ratio - 1)/|t| for |x| = 0.02, 0.01, 0.005, 0.002 (the first two for comparison with 25d)")
    for a in (0.02, 0.05, 0.95, 0.98):
        W, W1, w0, w1, vol = shape(a)
        for th in (mp.pi / 12, mp.pi / 6, mp.pi / 3):
            row = []
            for r in (0.02, 0.01, 0.005, 0.002):
                x = r * mp.exp(1j * th)
                # the q-series reach about e^{pi^2/(6 Re t)}: working digits from that
                mp.mp.dps = int(math.pi**2 / (6 * 2 * math.pi * float(mp.im(x))) / math.log(10)) + 40
                x = r * mp.exp(1j * th); t = -2j * mp.pi * x; b = mp.sqrt(x)
                I0 = I_bil(a - 1, x)
                s = mp.sqrt(2 * mp.pi * t * (1 + W) / (1 + 2 * W))
                if mp.re(1j * s) < 0: s = -s
                pred = s * mp.exp(Vk(w0, a, -1) / t) / (2 * mp.pi * b)
                row.append("%s" % mp.nstr((I0 / pred - 1) / abs(t), 4))
            print("  a = %.2f, arg x = %s: %s [%.0f s]" % (a, mp.nstr(th / mp.pi, 3) + " pi", " | ".join(row), time.time() - t0), flush=True)
