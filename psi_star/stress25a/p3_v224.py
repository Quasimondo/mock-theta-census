# 25a, Priority 3: v224 Observations M90 (b), (c), M91, M92 exactly, to at least twice the ranges of the text.
#  M91: for 40 <= n < N the n with V4(n) V4(n+1) > 0 (V4 = -p) are floor(t_m + 17 sqrt3/216), t_m = pi^2 (4m+1)^2/(16 V).
#  M92: for 250 <= n < N the n with V1(n), V1(n+1), V1(n+2) of one sign are 2 floor((t_m + D-)/2) and
#       2 floor((u_m + D+ - 1)/2) + 1, t_m = a (m + 1/4)^2, u_m = a (m + 3/4)^2, a = 4 pi^2/V,
#       D- = 77 sqrt3/216 - (sqrt3 - sqrt2)/3, D+ = 77 sqrt3/216 - (sqrt3 + sqrt2)/3; and the indices of El Bachraoui
#       (2 floor(t_m/2), 2 floor((u_m - 1)/2) + 1) with dist >= 1/4 that are not triples.
#  M90 (c): g(n) != 0 count and the coefficients of (1 + q) G(-1; q); (b): g(n) - (-1)^n Wt_J(n), with
#       Wt_J = Im[(1 + i)(2/sqrt3)^{1/2} sum beta_j B_j(A1, n)] (my reading of the text: (1 + i) Z_J has the parity
#       term of OE as real part and (-1)^n g(n) as imaginary part), and the leading term.
import math, pickle, time
import mpmath as mp
from large_n import EX, beta, Bj, J_of, V, A1
t0 = time.time()
N = len(EX["p"]) - 1
Vf = float(V)

# ---- M91 ----
p = EX["p"]
pairs = [n for n in range(40, N) if p[n] * p[n + 1] > 0]
pred, predt = set(), set()
m = 0
while True:
    tm = math.pi**2 * (4 * m + 1)**2 / (16 * Vf)
    if tm > N: break
    if tm >= 40:
        pred.add(math.floor(tm + 17 * math.sqrt(3) / 216)); predt.add((m, math.floor(tm), math.floor(tm + 17 * math.sqrt(3) / 216)))
    m += 1
pred = {x for x in pred if 40 <= x < N}
for (lim, nm) in ((12000, "text range"), (24000, "twice"), (N, "to n = %d" % N)):
    got = [x for x in pairs if x < lim]; pr = sorted(x for x in pred if x < lim)
    diff = [(m_, a, b) for (m_, a, b) in predt if b < lim and a != b]
    print("M91 (%s, 40 <= n < %d): %d pairs; equal to the predicted floor(t_m + 17 sqrt3/216): %s; m where floor(t_m) differs: %s"
          % (nm, lim, len(got), got == pr, [m_ for (m_, a, b) in sorted(diff)]))

# ---- M92 ----
V1 = EX["V1"]
sgn = lambda x: (x > 0) - (x < 0)
triples = [n for n in range(250, N - 2) if sgn(V1[n]) == sgn(V1[n + 1]) == sgn(V1[n + 2]) != 0]
a = 4 * math.pi**2 / Vf
Dm = 77 * math.sqrt(3) / 216 - (math.sqrt(3) - math.sqrt(2)) / 3
Dp = 77 * math.sqrt(3) / 216 - (math.sqrt(3) + math.sqrt(2)) / 3
predE, predO, paperE, paperO = [], [], [], []
m = 0
while True:
    tm = a * (m + 0.25)**2; um = a * (m + 0.75)**2
    if tm > N + 10 and um > N + 10: break
    predE.append((m, 2 * math.floor((tm + Dm) / 2), tm)); predO.append((m, 2 * math.floor((um + Dp - 1) / 2) + 1, um))
    paperE.append((m, 2 * math.floor(tm / 2), tm)); paperO.append((m, 2 * math.floor((um - 1) / 2) + 1, um))
    m += 1
for lim in (80000, 160000):
    lim = min(lim, N - 2)
    tr = set(x for x in triples if x < lim)
    pe = set(x for (_, x, _) in predE if 250 <= x < lim); po = set(x for (_, x, _) in predO if 250 <= x < lim)
    badE = [m_ for (m_, x, tm) in paperE if 250 <= x < lim and min(tm % 1, 1 - tm % 1) >= 0.25 and x not in tr]
    badO = [m_ for (m_, x, um) in paperO if 250 <= x < lim and min(um % 1, 1 - um % 1) >= 0.25 and x not in tr]
    print("M92 (250 <= n < %d): %d triples; equal to the shifted indices (%d even, %d odd): %s; paper's indices with dist >= 1/4 that are not triples: even m %s, odd m %s"
          % (lim, len(tr), len(pe), len(po), tr == (pe | po), badE, badO))
print("  D- = %.6f, D+ = %.6f (text 0.511498, -0.431311)" % (Dm, Dp))

# ---- M90 (c) ----
g = EX["g"]
nz = sum(1 for n in range(0, 801) if g[n] != 0)
h = [g[n] + (g[n - 1] if n else 0) for n in range(0, 801)]
first = [(n, h[n]) for n in range(0, 15) if h[n]]
print("M90 (c): g(n) != 0 for %d of n = 0..400, %d of n = 0..800; largest |g(n)|, n <= 400: %d; (1 + q)G(-1; q) begins %s; its largest |coefficient| to q^400: %d, to q^800: %d"
      % (sum(1 for n in range(401) if g[n]), nz, max(abs(g[n]) for n in range(401)), first, max(abs(x) for x in h[:401]), max(abs(x) for x in h)))
zeros = [n for n in range(801) if g[n] == 0]
print("   the n <= 800 with g(n) = 0: %s" % zeros)

# ---- M90 (b) ----
mp.mp.dps = 280
K3 = (1 + 1j) * mp.sqrt(2 / mp.sqrt(3))
print("M90 (b): g(n) - (-1)^n Wt_J(n) in units e^{sqrt(Vn)/2}, J = floor(sqrt n/2); leading term ratio")
for n in (1600, 1601, 6400, 6401, 12800, 12801, 25600, 25601, 51200, 51201, 100000, 99999):
    J = J_of(n)
    Wt = mp.im(K3 * mp.fsum(beta[j] * Bj(A1, n, j) for j in range(J)))
    r = (g[n] - (-1)**n * Wt) * mp.exp(-mp.sqrt(V * n) / 2)
    lead = (V / (6 * mp.pi**2))**mp.mpf(0.25) * n**mp.mpf(-0.75) * mp.exp(mp.sqrt(V * n)) * mp.sin(mp.sqrt(V * n) + 3 * mp.pi / 8)
    print("   n = %6d: (g - (-1)^n Wt_J) e^{-sqrt(Vn)/2} = %+.5f;  (-1)^n g/leading = %.5f" % (n, float(r), float((-1)**n * g[n] / lead)))
print("[%.0f s]" % (time.time() - t0))
