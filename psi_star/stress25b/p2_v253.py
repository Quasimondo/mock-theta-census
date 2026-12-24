# 25b, Priority 2: v253 Theorem 281 and Corollary 114 beyond the text (m <= 12 there): every m <= 20,
# every primitive m-th root q0, two random points x1 (fixed seed), every choice of x2 on the curve and of gamma.
#   T_m(x1, x2) = sum_{r<m} q0^r (x1;q0)_r (q0 x2;q0)_r,  s(a; z) = sum_{l<m} (a;q0)_l z^l,
#   Theorem 281: T_m = (g/m) s(x1; gamma) s(q0 x2; q0/gamma), g = sum_k u^k q0^{-k(k-1)/2}, u = -q0 x2/(x1 gamma),
#                u^m = (-1)^{m-1}, |g|^2 = m.
#   Corollary 114 (2.2): g^m = (-1)^{m(m+3)/2} q0^{2(m-1)m(m+1)/3} (m^m / D_m) u^{m(m+1)/2}, D_m = prod_{j<m} (1 - q0^j)^j.
import math, random, time
import mpmath as mp
mp.mp.dps = 40
random.seed(25)

def poch(a, q0, n):
    r = mp.mpc(1)
    for i in range(n): r *= (1 - a * q0**i)
    return r

t0 = time.time()
worst = {"T281": 0, "um": 0, "g2": 0, "c114": 0}; count = 0
for m in range(2, 21):
    for h in range(1, m):
        if math.gcd(h, m) != 1: continue
        q0 = mp.expjpi(mp.mpf(2 * h) / m)
        Dm = mp.fprod((1 - q0**j)**j for j in range(1, m))
        for _ in range(2):
            x1 = mp.mpc(random.uniform(-0.9, 0.9), random.uniform(-0.9, 0.9))
            X2m = -x1**m / (1 - x1**m)
            Gm = 1 / (1 - x1**m)
            for a in range(m):
                x2 = mp.root(X2m, m) * mp.expjpi(mp.mpf(2 * a) / m)
                T = mp.fsum(q0**r * poch(x1, q0, r) * poch(q0 * x2, q0, r) for r in range(m))
                for b in range(m):
                    gam = mp.root(Gm, m) * mp.expjpi(mp.mpf(2 * b) / m)
                    u = -q0 * x2 / (x1 * gam)
                    g = mp.fsum(u**k * q0**(-k * (k - 1) // 2) for k in range(m))
                    s1 = mp.fsum(poch(x1, q0, l) * gam**l for l in range(m))
                    s2 = mp.fsum(poch(q0 * x2, q0, l) * (q0 / gam)**l for l in range(m))
                    worst["T281"] = max(worst["T281"], abs(T - g / m * s1 * s2) / max(1, abs(T)))
                    worst["um"] = max(worst["um"], abs(u**m - (-1)**(m - 1)))
                    worst["g2"] = max(worst["g2"], abs(abs(g)**2 - m))
                    rhs = (-1)**(m * (m + 3) // 2) * q0**((2 * (m - 1) * m * (m + 1)) // 3) * mp.mpf(m)**m / Dm * u**(m * (m + 1) // 2)
                    worst["c114"] = max(worst["c114"], abs(g**m - rhs) / abs(g**m))
                    count += 1
    print("  m = %2d done (%d cases so far): %s [%.0f s]" % (m, count, ", ".join("%s %.1e" % (k, float(v)) for k, v in worst.items()), time.time() - t0), flush=True)
print("Theorem 281 and Corollary 114 for 2 <= m <= 20, all primitive roots, all x2 and gamma: %d cases; largest errors %s"
      % (count, ", ".join("%s %.1e" % (k, float(v)) for k, v in worst.items())))
