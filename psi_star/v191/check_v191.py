"""Independent check of docs/addendum-v191.md (Claude Opus, second instance). Own code from the text; nothing from radial.py.

Psi is evaluated from its definition sum a_m (with the precision set from the largest term) and, as a control, from
Rogers' false theta series (classical, not used in the proofs). Roots zeta = e^{2 pi i h/N} with several h.
"""
import time, math
import mpmath as mp

T0 = time.time()
results = []
def check(name, ok, info=''):
    results.append(bool(ok))
    print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''), flush=True)

def roots(N):
    return [mp.exp(2j * mp.pi * h / N) for h in range(1, N + 1) if math.gcd(h, N) == 1][:3]
def P(z, i):                      # (-z; z)_i
    p = mp.mpc(1)
    for k in range(1, i + 1): p *= 1 + z**k
    return p
def psi_def(q):
    """sum_m (-1)^m q^{m(m+1)/2}/(-q)_m, precision from the largest term."""
    def run(dps):
        with mp.workdps(dps):
            qq = mp.mpc(q); s = 0; term = mp.mpc(1); m = 0; big = 0
            while True:
                s += term; big = max(big, abs(term))
                if m > 10 and abs(term) < mp.mpf(10)**-(dps + 5) * max(1, big): return s, big
                m += 1; term = -term * qq**m / (1 + qq**m)
    s, big = run(30)
    dps = 40 + int(mp.log10(max(big, 1)))
    s, _ = run(dps)
    return s
def psi_ft(q):
    s = 0; n = 0
    while True:
        t1 = q**(n * (3 * n + 1) // 2) * (1 - q**(2 * n + 1))
        s += t1
        if abs(q**(n * (3 * n + 1) // 2)) < mp.mpf(10)**-(mp.mp.dps + 3): return s
        n += 1

mp.mp.dps = 40
# ---------------------------------------------------------------- the inputs
print("The inputs (Lemma P181 (a) of v185 at z = 1; the classical series of Psi, as a control)")
q0 = mp.mpc('0.31', '0.52')
lhs = psi_def(q0)
rhs = 1 - mp.fsum((-1)**j * q0**(j + 1) * P(q0, j) for j in range(400))
check("Psi(q) = 1 - sum_j (-1)^j q^{j+1}(-q)_j at q = 0.31 + 0.52i; = sum q^{n(3n+1)/2}(1 - q^{2n+1})", abs(lhs - rhs) < 1e-30 and abs(lhs - psi_ft(q0)) < 1e-30)

# ---------------------------------------------------------------- even order
print("Even order: Theorem 199, Lemma P195")
ok_lim = ok_rate = ok_SJ = ok_exp = ok_ctrl = True
for N in (2, 4, 6, 8, 10, 12):
    M = N // 2
    for z in roots(N):
        L1 = 1 - mp.fsum((-1)**j * z**(j + 1) * P(z, j) for j in range(M))
        L2 = 2 * mp.fsum((-1)**i * P(z, i) for i in range(M))
        ok_lim &= abs(L1 - L2) < 1e-30
        rates = []; sj = []
        for c in (0.2, 0.1, 0.05, 0.025):
            t = mp.mpf(c) / N**2; q = z * mp.exp(-t)
            ps = psi_def(q)
            if c == 0.2: ok_ctrl &= abs(ps - psi_ft(q)) < 1e-25 * max(1, abs(ps))
            rates.append(abs(ps - L2) / t)
            S = lambda J: 1 - mp.fsum((-1)**j * q**(j + 1) * P(q, j) for j in range(N * J))
            sj.append((abs(ps - S(1)) / t, abs(ps - S(2)) / t**2, abs(S(3) - S(2)) / t**2))
        ok_rate &= rates[-1] < 1.3 * rates[-2] + 1e-9
        ok_SJ &= all(x[0] < 1.3 * sj[-2][0] + 1e-6 for x in sj[-1:]) and sj[-1][1] < 1.3 * sj[-2][1] + 1e-6
        ok_exp &= sj[-1][2] < 1.3 * sj[-2][2] + 1e-6
    print(f"      N = {N}: (Psi - lim)/t at t = (0.2 ... 0.025)/N^2: " + ", ".join(mp.nstr(r, 4) for r in rates) +
          f";  (Psi - S_1)/t, (Psi - S_2)/t^2 at the smallest t: {mp.nstr(sj[-1][0], 3)}, {mp.nstr(sj[-1][1], 3)}   [{time.time()-T0:.0f} s]")
check("Theorem 199: 1 - sum_{j<M} (-1)^j zeta^{j+1} P(j) = 2 sum_{i<M} (-1)^i P(i), N = 2 ... 12, three roots each", ok_lim)
check("Theorem 199: (Psi(zeta e^{-t}) - limit)/t stays bounded as t -> 0 (Psi from its definition; the false theta series agrees)", ok_rate and ok_ctrl)
check("Theorem 199: Psi - S_1 = O(t), Psi - S_2 = O(t^2) (the theorem states t^{1/2}, t^{3/2}); S_3 - S_2 = O(t^2) (the Taylor coefficients up to t^1 do not depend on J >= 2)", ok_SJ and ok_exp)
tails = []
for N in (2, 4, 6):
    z = roots(N)[0]; row = []
    for G in (N, 2 * N):
        vals = []
        for c in (0.1, 0.03, 0.01):
            t = mp.mpf(c) / N**2; q = z * mp.exp(-t)
            s = 0; p = mp.mpc(1); g = 0
            while True:
                if g >= G: s += mp.exp(-t * g) * abs(p)
                g += 1; p *= 1 + q**g
                if g > G + 50 and mp.exp(-t * g) * abs(p) < 1e-30 * s: break
                if g > 200000: break
            vals.append(s / t**(mp.mpf(G) / N - mp.mpf(1) / 2))
        row.append(vals)
    tails.append(row)
    print(f"      Lemma P195, N = {N}: tail/t^{{G/N - 1/2}} for G = N, 2N at t = (0.1, 0.03, 0.01)/N^2: " + "; ".join(", ".join(mp.nstr(v, 3) for v in r) for r in row))
check("Lemma P195: the tail sum_{g>=G} e^{-tg}|(-q)_g| divided by t^{G/N - 1/2} does not grow as t -> 0 (G = N, 2N)",
      all(r[-1] < 1.5 * r[0] for row in tails for r in row))

# ---------------------------------------------------------------- odd order
print("Odd order: Theorem 200, Lemma P196")
def a_at(z, m):                    # a_m(z) for m >= 0
    return (-1)**m * z**(m * (m + 1) // 2) / P(z, m)
ok_per = ok_forms = ok_lim = True
for N in (1, 3, 5, 7, 9, 15):
    for z in roots(N):
        ok_per &= all(abs(a_at(z, m + N) + a_at(z, m) / 2) < 1e-30 for m in range(2 * N))
        f1 = 2 * mp.fsum(a_at(z, m) for m in range(N)) / 3
        f2 = 2 * mp.fsum((-1)**i * P(z, i) for i in range(N)) / 3
        ok_forms &= abs(f1 - f2) < 1e-30 and all(abs(a_at(z, N - 1 - i) - (-1)**i * P(z, i)) < 1e-30 for i in range(N))
        rs = []
        for c in (0.2, 0.1, 0.05, 0.025):
            t = mp.mpf(c) / N**2; ps = psi_def(z * mp.exp(-t)); rs.append(abs(ps - f1) / t)
        ok_lim &= rs[-1] < 1.3 * rs[-2] + 1e-9
    print(f"      N = {N}: (Psi - (2/3) sum_{{m<N}} a_m(zeta))/t at t = (0.2 ... 0.025)/N^2: " + ", ".join(mp.nstr(r, 4) for r in rs) + f"   [{time.time()-T0:.0f} s]")
check("Lemma P183 (b) used: a_{m+N}(zeta) = -a_m(zeta)/2; a_{N-1-i}(zeta) = (-1)^i P(i); the forms (2/3) sum a_m = (2/3) sum (-1)^i P(i)", ok_per and ok_forms)
check("Theorem 200: Psi(zeta e^{-t}) -> (2/3) sum_{m<N} a_m(zeta), with (Psi - limit)/t bounded; at zeta = 1 the limit 2/3", ok_lim and abs(psi_def(mp.exp(-mp.mpf('0.0005'))) - mp.mpf(2) / 3) < 1e-3)
maj = []
for N in (3, 5):
    D = 2**(N - 1) * N**2; t0 = mp.mpf(1) / (16 * D)
    z = roots(N)[0]; row = []
    for t in (t0, t0 / 10, t0 / 100, t0 / 1000):
        q = z * mp.exp(-t); best = 0; term = mp.mpc(1); m = 0
        while m < 60 * N:
            best = max(best, abs(term) * mp.mpf(1.3)**(m // N))
            m += 1; term = -term * q**m / (1 + q**m)
        row.append(best)
    maj.append(row)
    print(f"      Lemma P196, N = {N}: max_m |a_m| 1.3^{{floor(m/N)}} (m < 60N) at t = t0, t0/10, t0/100, t0/1000 (t0 = 1/(16 D) = {mp.nstr(t0, 3)}): " + ", ".join(mp.nstr(v, 4) for v in row))
check("Lemma P196: |a_m(zeta e^{-t})| 1.3^{floor(m/N)} bounded uniformly in m and 0 < t <= t0 (N = 3, 5)", all(max(r) < 10 for r in maj))
check("Lemma P196 proof constants: 1 + e^{-1} - 1/16 >= 1.3; e^{-1/2} < 1/1.3; t/(1 - e^{-tN}) <= 1/N + t", 1 + math.exp(-1) - 1 / 16 >= 1.3 and math.exp(-0.5) < 1 / 1.3
      and all(t / (1 - math.exp(-t * N)) <= 1 / N + t for N in (1, 3, 15) for t in (1e-4, 0.01, 0.5, 1)))

# ---------------------------------------------------------------- V_e
print("Lemma P197 (V_e at odd order)")
def c_n(q, e, n): return (-1)**n * q**(n * n + (e + 1) * n // 2) / (1 + q**n)
def V(q, e, upto=None):
    if upto is not None: return 1 + 2 * mp.fsum(c_n(q, e, n) for n in range(1, upto + 1))
    s = 0; n = 1
    while True:
        c = c_n(q, e, n); s += c
        if n > 10 and abs(q)**(n * n) < 1e-35: return 1 + 2 * s
        n += 1
def Vcirc(z, e, N): return 1 + mp.fsum(c_n(z, e, r) for r in range(1, N + 1))
ok_V = True
for N in (3, 5, 9):
    for e in (-1, 1, 3, 5):
        z = roots(N)[-1]
        ds = []
        for t in (mp.mpf('1e-3'), mp.mpf('2.5e-4'), mp.mpf('6.25e-5')):
            ds.append(abs(V(z * mp.exp(-t), e) - Vcirc(z, e, N)) / mp.sqrt(t))
        ok_V &= ds[2] < ds[1] < ds[0] * 1.01
    print(f"      N = {N}, e = 5: |V_e - V_e°|/t^{{1/2}} at t = 1e-3, 2.5e-4, 6.25e-5: " + ", ".join(mp.nstr(d, 3) for d in ds) + f"   [{time.time()-T0:.0f} s]")
check("Lemma P197: |V_e(zeta e^{-t}) - V_e°(zeta)|/t^{1/2} decreases to 0 (in fact halves: O(t)), N = 3, 5, 9, e = -1, 1, 3, 5", ok_V)
check("Lemma P197 proof: gamma_{r+N} = -gamma_r, c_{r+N}(zeta) = -c_r(zeta) (N odd, e odd)",
      all(abs(c_n(z, e, r + N) + c_n(z, e, r)) < 1e-30 for N in (3, 5, 9) for z in roots(N) for e in (-3, -1, 1, 5) for r in range(1, 2 * N)))

# ---------------------------------------------------------------- Corollary 51
print("Corollary 51")
def a_neg(z, m):                   # a_m for m < 0 by the recurrence a_{m-1} = -a_m (1 + q^m)/q^m
    a = mp.mpc(1)
    for k in range(0, m, -1): a = -a * (1 + z**k) / z**k
    return a
ok_a = True
for N in (2, 4, 6, 8):
    for z in roots(N):
        neg = mp.fsum(a_neg(z, m) for m in range(-1, -3 * N, -1))
        ok_a &= abs(-neg - 2 * mp.fsum((-1)**i * P(z, i) for i in range(N // 2))) < 1e-28 and abs(a_neg(z, -N // 2 - 1)) < 1e-28
for N in (3, 5, 7):
    for z in roots(N):
        blk = mp.fsum(a_neg(z, m) for m in range(-N, 0))
        ok_a &= abs(-(blk / 3) - 2 * mp.fsum(a_at(z, m) for m in range(N)) / 3) < 1e-28
        ok_a &= all(abs(a_neg(z, m - N) + 2 * a_neg(z, m)) < 1e-25 for m in range(-1, -N - 1, -1))
check("Corollary 51 (a): Psi(zeta) = -sum_{m<0} a_m(zeta): finite at even order (a_m(zeta) = 0 below -M), the block over -N <= m < 0 times 1/(1+2) at odd order", ok_a)
# (b): lim f_e against sum_{-N<=m<0} a_m V^{(m)} + 4 Psi° V°, with f_e = sum_m a_m V_e^{(m)} at q = zeta e^{-t}
def Vpart(q, e, m):                # V_e^{(m)}, continued to m < 0 by V_e^{(-1-i)} = 1 - V_{-e}^{(i)}
    if m >= 0: return V(q, e, m)
    return 1 - V(q, -e, -1 - m)
ok_b = True; devs = []
for N, e in ((3, -1), (5, 1), (7, 3), (5, -3)):
    z = roots(N)[0]
    rhs = mp.fsum(a_neg(z, m) * Vpart(z, e, m) for m in range(-N, 0)) + 4 * (2 * mp.fsum(a_at(z, m) for m in range(N)) / 3) * Vcirc(z, e, N)
    rows = []
    for c in (0.01, 0.0025):
        t = mp.mpf(c) / N**2; q = z * mp.exp(-t)
        f = 0; term = mp.mpc(1); Vm = mp.mpc(1); m = 0
        while True:                # term = a_m, Vm = V_e^{(m)}
            f += term * Vm
            m += 1; term = -term * q**m / (1 + q**m); Vm += 2 * c_n(q, e, m)
            if m > 60 * N and abs(term) < 1e-30: break
            if m > 400000: break
        rows.append(abs(f - rhs) / t)
    devs.append(rows)
    ok_b &= rows[1] < 1.5 * rows[0] + 1e-9
print("      |f_e(zeta e^{-t}) - [sum_{-N<=m<0} a_m V^{(m)} + 4 Psi° V°]|/t at t = 0.01/N^2, 0.0025/N^2: " + "; ".join(", ".join(mp.nstr(x, 3) for x in r) for r in devs))
check("Corollary 51 (b): the radial limit of f_e = sum_m a_m V_e^{(m)} is sum_{-N<=m<0} a_m V_e^{(m)}(zeta) + 4 (lim Psi)(lim V_e), N = 3, 5, 7, four (N, e)", ok_b)
print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
