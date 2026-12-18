"""Independent check of addendum v241 (Claude Opus, 18 Dec 2026). Own code; nothing from v241_verify.py, no sympy.

A. Lemma P325 (c) and Theorem 258 (a), computed directly in Z[zeta_m]/(5) = F_5[z]/(Phi_m(z) mod 5), not in
   R_r[pi]: the transfer matrix N_m(x; zeta) and its x-derivative at x = 1 are multiplied out with dual numbers
   (python-flint nmod_poly). Phi_m mod 5 = prod P_i^e with e = 4*5^(a-1); for k <= e, v_{p_i}(y) >= k iff P_i^k
   divides y in F_5[z]/(P_i^e), so each valuation is read off at each prime above 5 separately. Tested:
   (i) v_p(S'_{m-1}(1; zeta)) = v_p(T'_m(1; zeta)) = 2*5^(a-1) - 1 at every p | 5;
   (ii) N = 3I + pi^d D_r + O(pi^(d+1)) and N' = pi^(d-1) K_r + O(pi^d), with pi = zeta/z - 1 and z = zeta^c the
        r-th-root-of-unity part of zeta (c = 1 mod r, c = 0 mod 5^a), entry by entry with the stated coefficients;
   for all m = 5^a r <= 1000 with r odd, 5 not dividing r, and also m = 625 and m = 5^4 * 3 = 1875.
B. Theorem 259 (a) and (b): psi_0(q) = sum q^{(n+1)(n+2)/2} (-q; q)_n summed term by term near the root, at cusps of
   all four odd classes and at even orders, against the stated sizes kappa_0 and limits.
"""
from math import gcd
import flint
from flint import nmod_poly, fmpz_poly
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)

print("A. Lemma P325 (c), Theorem 258 (a)")
def ring(m):
    cyc = nmod_poly([int(c) % 5 for c in fmpz_poly.cyclotomic(m).coeffs()], 5)
    fac = cyc.factor()[1]
    return cyc, fac
def transfer(m_len, w, cyc):
    """N_L(x; w) and dN/dx at x = 1 for L = m_len, entries in F_5[z]/(cyc); w an element (power of z)."""
    one = nmod_poly([1], 5); zero = nmod_poly([], 5)
    A, B, C, D = one, zero, zero, one                 # N_0 = I, value part
    A1, B1, C1, D1 = zero, zero, zero, zero           # derivative part
    wk = one
    for k in range(1, m_len + 1):
        # M_k = [[1, x w^{k-1}], [1, 0]];  M_k N = [[A + x w^{k-1} C, B + x w^{k-1} D], [A, B]]
        nA = (A + wk * C) % cyc; nB = (B + wk * D) % cyc
        nA1 = (A1 + wk * (C1 + C)) % cyc; nB1 = (B1 + wk * (D1 + D)) % cyc
        A, B, C, D, A1, B1, C1, D1 = nA, nB, A, B, nA1, nB1, A1, B1
        wk = (wk * w) % cyc
    return (A, B, C, D), (A1, B1, C1, D1)
def val(y, fac, cyc):
    """list of v_{p_i}(y) (capped at e) over the primes above 5"""
    out = []
    y = y % cyc
    for Pi, e in fac:
        v = 0; t = y
        while v < e:
            if t == 0: v = e; break
            qt, rm = divmod(t, Pi)
            if rm != 0: break
            t = qt; v += 1
        out.append(v)
    return out
def powmod(base, n, cyc):
    r = nmod_poly([1], 5); b = base % cyc
    while n:
        if n & 1: r = (r * b) % cyc
        b = (b * b) % cyc; n >>= 1
    return r
ms = []
for m in list(range(5, 1001, 5)) + [1875]:
    a = 0; r = m
    while r % 5 == 0: r //= 5; a += 1
    if r % 2 == 1: ms.append((m, a, r))
bad258 = bad_lead = bad_shape = 0; nprimes = 0
for (m, a, r) in ms:
    cyc, fac = ring(m)
    e = 4 * 5**(a-1); d = 2 * 5**(a-1)
    assert all(ee == e for _, ee in fac)
    z = nmod_poly([0, 1], 5)
    (A, B, C, D), (A1, B1, C1, D1) = transfer(m, z, cyc)
    nprimes += len(fac)
    # (i) Theorem 258 (a): N'_{21} = S'_{m-1}, N'_{12} = T'_m
    if val(C1, fac, cyc) != [d-1]*len(fac) or val(B1, fac, cyc) != [d-1]*len(fac): bad258 += 1
    # shape: off-diagonal of N vanishes; diagonal of N - 3I exactly d; diagonal of N' at least d
    three = nmod_poly([3], 5)
    if B % cyc != 0 or C % cyc != 0: bad_shape += 1
    if val(A - three, fac, cyc) != [d]*len(fac) or val(D - three, fac, cyc) != [d]*len(fac): bad_shape += 1
    if min(val(A1, fac, cyc) + val(D1, fac, cyc)) < d: bad_shape += 1
    # (ii) leading coefficients
    c = next(c for c in range(0, m, 5**a) if c % r == 1 % r) if r > 1 else 0
    zr = powmod(z, c, cyc)                                   # r-th root of unity part (zr = 1 when r = 1)
    zinv_c = powmod(z, (1 - c) % m, cyc)                     # zeta / z_r
    piv = (zinv_c - nmod_poly([1], 5)) % cyc
    leg = 1 if r % 5 in (1, 4) else -1
    (Ar, Br, Cr, Dr), _ = transfer(r, zr, cyc)               # S_r, T_r, S_{r-1}, T_{r-1} at (1; z_r)
    Tr, Sr1 = Br, Cr
    pd = powmod(piv, d, cyc); pd1 = powmod(piv, d - 1, cyc)
    tests = [(A - three - leg * pd, d + 1), (D - three + leg * pd, d + 1),
             (B1 - r * Tr * pd1, d), (C1 + r * Sr1 * pd1, d)]
    for y, need in tests:
        if min(val(y % cyc, fac, cyc)) < need: bad_lead += 1
    # S_{r-1}(1; z) T_r(1; z) = 1 (z_r is a root of Phi_r in Z[zeta_m], so this holds exactly in the ring)
    if (Tr * Sr1) % cyc != nmod_poly([1], 5): bad_lead += 1
print("   %d values of m (largest 1875), %d primes above 5 in all" % (len(ms), nprimes))
ok(bad258 == 0, "Theorem 258 (a): v_p(S'_{m-1}(1; zeta)) = v_p(T'_m(1; zeta)) = 2*5^(a-1) - 1 at every prime p | 5, every m")
ok(bad_shape == 0, "N_m(1; zeta) is diagonal, v_p(N - 3I)_{ii} = d exactly, v_p(N')_{ii} >= d")
ok(bad_lead == 0, "Lemma P325 (c): N = 3I + pi^d (r/5) diag(1, -1) + O(pi^(d+1)), N' = pi^(d-1) K_r + O(pi^d), K_r = [[0, r T_r], [-r S_(r-1), 0]]")

print("B. Theorem 259")
phi_ = (1 + sqrt(5)) / 2
def psi0(q, dps):
    old = mp.dps; mp.dps = dps
    q = mpc(q); s = mpc(0); P = mpc(1); n = 0; big = mpf(0); L = -mp.log(abs(q))
    while True:
        term = q**((n+1)*(n+2)//2) * P; s += term; big = max(big, abs(term))
        if n > 30 and abs(term) < big * mpf(10)**(-dps) and (n*n/2) * L > 60 + dps * 2.31: break
        n += 1; P *= 1 + q**n
    mp.dps = old
    return +s
def psi0_stable(q):
    d = 40
    while True:
        a1 = psi0(q, d); a2 = psi0(q, d + 30)
        if abs(a1 - a2) <= abs(a2) * mpf(10)**-25 + mpf(10)**-25: return a2
        d += 60
def e(x): return exp(2j * pi * x)
mp.dps = 30
rows = []; allgood = True
growing = [((1, 0), 'm = +-1', sqrt(phi_ / sqrt(5)) / phi_), ((9, 2), 'm = +-1', sqrt(phi_ / sqrt(5)) / phi_),
           ((11, 3), 'm = +-1', sqrt(phi_ / sqrt(5)) / phi_),
           ((3, 1), 'm = +-2', sqrt(phi_ / sqrt(5))), ((7, 3), 'm = +-2', sqrt(phi_ / sqrt(5))),
           ((13, 5), 'm = +-2', sqrt(phi_ / sqrt(5))),
           ((5, 2), '5|m, h = +-2', mpf(1)), ((15, 7), '5|m, h = +-2', mpf(1)), ((25, 3), '5|m, h = +-2', mpf(1))]
for (m, h), cls, kap in growing:
    rs = []
    for T in (mpf('0.004'), mpf('0.002'), mpf('0.001')):
        t = T / m**2
        q = e(mpf(h)/m) * exp(-t)
        v = psi0_stable(q)
        rs.append(abs(v) / (sqrt(pi / (m*t)) * exp(pi**2 / (60 * m**2 * t))))
    dev = [abs(x - kap) for x in rs]
    good = dev[-1] < 2e-2 and dev[0] / dev[1] > 1.5 and dev[1] / dev[2] > 1.5
    allgood &= good
    print("   %2d/%-2d (%s): ratio at m^2 t = 0.004, 0.002, 0.001: %s; kappa_0 = %s" % (h, m, cls, ', '.join(nstr(x, 8) for x in rs), nstr(kap, 8)))
ok(allgood, "Theorem 259 (a), three growing classes at 9 cusps: |psi_0| / ((pi/(mt))^(1/2) e^(pi^2/(60 m^2 t))) -> kappa_0, deviation halving with t")
def psi0_trunc(z, n_end):
    s = mpc(0); P = mpc(1)
    for n in range(n_end):
        if n: P *= 1 + z**n
        s += z**((n+1)*(n+2)//2) * P
    return s
allgood = True
for (m, h) in [(5, 1), (15, 4), (25, 6), (35, 11)]:
    zeta = e(mpf(h)/m); target = -psi0_trunc(zeta, m)
    ds = []
    for T in (mpf('0.004'), mpf('0.002'), mpf('0.001')):
        t = T / m**2
        ds.append(abs(psi0_stable(zeta * exp(-t)) - target) / t)
    good = abs(ds[2] / ds[1] - 1) < 0.15 and abs(ds[1] / ds[0] - 1) < 0.3
    allgood &= good
    print("   %2d/%-2d (5|m, h = +-1): |psi_0 + (psi_0)_[m](zeta)| / t = %s" % (h, m, ', '.join(nstr(x, 6) for x in ds)))
ok(allgood, "Theorem 259 (a), fourth class: psi_0(zeta e^-t) = -(psi_0)_[m](zeta) + O(t) at 1/5, 4/15, 6/25, 11/35")
allgood = True
for (m, h) in [(2, 1), (4, 3), (6, 1), (10, 3), (12, 5), (20, 7)]:
    zeta = e(mpf(h)/m); target = psi0_trunc(zeta, m // 2)
    ds = []
    for T in (mpf('0.01'), mpf('0.005'), mpf('0.0025')):
        t = T / m**2
        ds.append(abs(psi0_stable(zeta * exp(-t)) - target) / t)
    good = abs(ds[2] / ds[1] - 1) < 0.05 and abs(ds[1] / ds[0] - 1) < 0.1
    allgood &= good
    print("   %2d/%-2d (even): |psi_0 - sum_{n < m/2}| / t at m^2 t = 0.01, 0.005, 0.0025: %s" % (h, m, ', '.join(nstr(x, 6) for x in ds)))
ok(allgood, "Theorem 259 (b): at even orders 2, 4, 6, 10, 12, 20 the radial limit is the finite sum to m/2 - 1, error O(t)")
print("\n%d of %d checks passed" % (N_OK, N_ALL))
