# 27, Priority 3: v179 Theorem 183 (b), the bound |c_{j,j'}| <= C t^{floor((j-1+M)/N) + floor((j'-1+M)/N)}.
# c_{j,j'} = 4 s^j s'^j' q^{((a-1)j^2-(d-1)j)/2 + b j j' + ((g-1)j'^2-(e-1)j')/2} (-q)_{j-1} (-q)_{j'-1},  q = zeta e^{-t}.
# For each sample, N in {4, 6}, t in {1e-2, 1e-3, 1e-4}, all j, j' <= 3N + 2: the ratio |c| / t^{k(j)+k(j')}. The bound holds with a
# constant C if the ratio stays bounded as t -> 0; it is sharp if the ratio has a nonzero limit (the limit is computed at q = zeta:
# 4 prod over the factors 1 + zeta^i with i not = M mod N, times prod i over i = M mod N).
import mpmath as mp
mp.mp.dps = 40
samples = [(1, 1, 3, 1, 1, 1, 1), (3, -1, 3, 1, -1, 1, -1), (3, 1, 3, -1, 3, -1, 1), (3, 2, 3, 1, 1, 1, 1), (1, -1, 3, 1, -3, -1, -1)]
#           (alpha, b, gamma, delta, eps, sigma, sigma')
def poch(q, n):
    p = mp.mpf(1)
    for i in range(1, n + 1): p *= 1 + q ** i
    return p
def c(q, j, jp, a, b, g, d, e, s, sp):
    E = mp.mpf((a - 1) * j * j - (d - 1) * j) / 2 + b * j * jp + mp.mpf((g - 1) * jp * jp - (e - 1) * jp) / 2
    return 4 * s ** j * sp ** jp * q ** E * poch(q, j - 1) * poch(q, jp - 1)
def kk(j, N): return (j - 1 + N // 2) // N
def limit(zeta, j, jp, N, a, b, g, d, e, s, sp):    # lim |c| / t^{k+k'}
    M = N // 2
    def part(jj, ex):
        p = mp.mpf(1)
        for i in range(1, jj):
            p *= (i if i % N == M else abs(1 + zeta ** i))
        return p
    return 4 * part(j, 0) * part(jp, 0)
for smp in samples:
    a, b, g, d, e, s, sp = smp
    for N in (4, 6):
        zeta = mp.expjpi(mp.mpf(2) / N)
        J = 3 * N + 2
        rmax = {}; worst_rel = 0; zero_lim = 0
        for t in (mp.mpf("1e-2"), mp.mpf("1e-3"), mp.mpf("1e-4")):
            q = zeta * mp.exp(-t); mx = 0
            for j in range(1, J + 1):
                for jp in range(1, J + 1):
                    r = abs(c(q, j, jp, *smp)) / t ** (kk(j, N) + kk(jp, N))
                    L = limit(zeta, j, jp, N, *smp)
                    if t == mp.mpf("1e-4"): worst_rel = max(worst_rel, abs(r - L) / L)
                    if L == 0: zero_lim += 1
                    mx = max(mx, r)
            rmax[float(t)] = mx
        print("(alpha,b,gamma,delta,eps,s,s') = %s, N = %d, j,j' <= %d: max ratio |c|/t^{k+k'} at t = 1e-2, 1e-3, 1e-4: %s; "
              "at t = 1e-4 the ratios are within %s (relative) of the limits at q = zeta, none of which is 0 (%d zero)" % (
              smp, N, J, ", ".join(mp.nstr(v, 6) for v in rmax.values()), mp.nstr(worst_rel, 2), zero_lim))
# the exponent cannot be raised: one more power of t would make the ratio grow like 1/t
print("the count of the factors 1 + q^i = 1 - e^{-ti} (i = M mod N) in (-q)_{j-1} equals floor((j-1+M)/N) for all j <= 500, N = 2..40 even:",
      all(sum(1 for i in range(1, j) if i % N == N // 2) == (j - 1 + N // 2) // N for N in range(2, 41, 2) for j in range(1, 501)))
