# 25d, Priority 2: v233 Theorem 244 (in modulus, with the table of Lemma P307) at m = 3, 5, 7, 9, 15, 25 and all h,
# including the points where the leading entry vanishes (5 | m). Own code: the series from their definitions in mpmath.
#   psi1(q) = sum q^{n(n+1)/2} (-q;q)_n,  psi0(q) = sum q^{(n+1)(n+2)/2} (-q;q)_n,  q = zeta e^{-t}, zeta = e(h/m)
#   |E1| = e^{11t/60} (pi/(m t))^{1/2} e^{pi^2/(60 m^2 t)},  |E0| = e^{-t/60} (same)
# t is chosen so that pi^2/(60 m^2 t) = K, K = 8, 12, 16. Printed: |psi|/|E| against the table, and
# (|psi| - tab |E|), which Theorem 244 says is O(1) (bounded as K grows).
# Where the entry is 0 we print psi itself at the three K (bounded, and its limit), and for psi1 also -f1(zeta e^{-t})/2,
# f1(q) = sum q^{n^2+n}/(-q;q)_n (v233 remark: by Bajpai-Kimport-Liang-Ma-Ricci the bounded term is -f1/2 + modular part);
# likewise psi0 + f0/2, f0 = sum q^{n^2}/(-q;q)_n.
import math, time
import mpmath as mp
mp.mp.dps = 50
s1, s2 = math.sin(math.pi / 5), math.sin(2 * math.pi / 5); k5 = 2 / math.sqrt(5)

def table(h, m):
    if m % 5 == 0:
        return (1.0, 0.0) if h % 5 in (1, 4) else (0.0, 1.0)
    return (k5 * s2, k5 * s1) if m % 5 in (1, 4) else (k5 * s1, k5 * s2)

def series(q, t):
    p1 = p0 = mp.mpc(0); pc = mp.mpc(1); n = 0; qn = mp.mpc(1)     # qn = q^n
    tri = mp.mpc(1)                                                # q^{n(n+1)/2}
    while True:
        p1 += tri * pc; p0 += tri * qn * q * pc
        n += 1; qn *= q; pc *= (1 + qn); tri *= qn
        if t * n * n / 2 > 3 * math.log(2) * n / 1 / 3 + 130 and n > 20: return p1, p0

def fser(q, t, shift):
    """f1 (shift = 1): sum q^{n^2+n}/(-q;q)_n;  f0 (shift = 0): sum q^{n^2}/(-q;q)_n"""
    s = mp.mpc(0); pc = mp.mpc(1); n = 0; qn = mp.mpc(1)
    while True:
        s += mp.power(q, n * n + shift * n) / pc
        n += 1; qn *= q; pc *= (1 + qn)
        if t * n * n > 130 + n * 0.7 and n > 20: return s

if __name__ == "__main__":
    t0 = time.time()
    worst = {}
    for m in (3, 5, 7, 9, 15, 25):
        for h in range(1, m):
            if math.gcd(h, m) != 1: continue
            T1, T0 = table(h, m)
            row = []
            for K in (8, 12, 16):
                t = math.pi**2 / (60 * m * m * K)
                q = mp.exp(2j * mp.pi * mp.mpf(h) / m - t)
                ps1, ps0 = series(q, t)
                E = math.sqrt(math.pi / (m * t)) * math.exp(K)
                E1, E0 = math.exp(11 * t / 60) * E, math.exp(-t / 60) * E
                row.append((K, t, ps1, ps0, E1, E0, q))
            line = "  h/m = %2d/%2d  tab (%.5f, %.5f): " % (h, m, T1, T0)
            for (K, t, ps1, ps0, E1, E0, q) in row:
                line += " K=%2d: %.6f %.6f (O(1): %+.2f %+.2f);" % (K, abs(ps1) / E1, abs(ps0) / E0, abs(ps1) - T1 * E1, abs(ps0) - T0 * E0)
                for idx, (val, T, E_) in enumerate(((ps1, T1, E1), (ps0, T0, E0))):
                    if T > 0:
                        worst[(K, idx)] = max(worst.get((K, idx), 0), abs(abs(val) / E_ - T))
            print(line, flush=True)
            for idx, T in enumerate((T1, T0)):
                if T == 0:
                    vals = [r[2 + idx] for r in row]
                    sh = 1 - idx
                    extra = "; |psi%d + f%d/2| at the same points: " % (sh, sh) + ", ".join(mp.nstr(abs(r[2 + idx] + fser(r[6], r[1], sh) / 2), 3) for r in row)
                    print("      bounded case, psi%d at K = 8, 12, 16: %s%s" % (sh, ", ".join(mp.nstr(v, 8) for v in vals), extra), flush=True)
    for K in (8, 12, 16):
        print("max over all cusps with nonzero entry, K = %d: ||psi1|/|E1| - tab| = %.2e, ||psi0|/|E0| - tab| = %.2e" % (K, worst[(K, 0)], worst[(K, 1)]))
    print("[%.0f s]" % (time.time() - t0))
