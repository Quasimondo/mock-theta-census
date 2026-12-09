"""Independent check of docs/addendum-v194.md (Claude Opus, second instance). Own code from the text; nothing from seven.py.
Integer power series in r (exact) and mpmath for Lemma P201 at complex (z, Q)."""
import time
import mpmath as mp
T0 = time.time(); results = []
def check(name, ok, info=''):
    results.append(bool(ok)); print(f"   [{'ok' if ok else 'FAIL'}] {name}" + (f"  ({info})" if info else ''), flush=True)

N = 1500
def mul(a, b):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(0, N + 1 - i):
                if b[j]: c[i + j] += x * b[j]
    return c
def div_1pm(f, k, sign):            # f / (1 + sign r^k)
    f = f[:]
    for i in range(k, N + 1): f[i] -= sign * f[i - k]
    return f
def mul_1pm(f, k, sign):            # f * (1 + sign r^k)
    g = f[:]
    for i in range(N, k - 1, -1): g[i] += sign * f[i - k]
    return g
# J(r) = sum_m r^{2m^2+m}/(-r^2; r^2)_m
J = [0] * (N + 1); inv = [0] * (N + 1); inv[0] = 1; m = 0
while 2 * m * m + m <= N:
    if m: inv = div_1pm(inv, 2 * m, 1)
    e = 2 * m * m + m
    for i in range(N + 1 - e): J[i + e] += inv[i]
    m += 1
# K(r) = 2 sum_n r^{(n+1)^2} (-r^2; r^2)_n
Kk = [0] * (N + 1); prod = [0] * (N + 1); prod[0] = 1; n = 0
while (n + 1)**2 <= N:
    if n: prod = mul_1pm(prod, 2 * n, 1)
    e = (n + 1)**2
    for i in range(N + 1 - e): Kk[i + e] += 2 * prod[i]
    n += 1
# right side: psi(r) (r^2; r^4)_inf O(r), O(r) = sum r^{k(k+1)/2}/(r^2; r^2)_k
psi = [0] * (N + 1); k = 0
while k * (k + 1) // 2 <= N: psi[k * (k + 1) // 2] += 1; k += 1
pr = [0] * (N + 1); pr[0] = 1; j = 0
while 4 * j + 2 <= N: pr = mul_1pm(pr, 4 * j + 2, -1); j += 1
O = [0] * (N + 1); inv = [0] * (N + 1); inv[0] = 1; k = 0
while k * (k + 1) // 2 <= N:
    if k: inv = div_1pm(inv, 2 * k, -1)
    e = k * (k + 1) // 2
    for i in range(N + 1 - e): O[i + e] += inv[i]
    k += 1
rhs = mul(mul(psi, pr), O)
lhs = [a + b for a, b in zip(J, Kk)]
check(f"Theorem 204 (identity (VII)): J + K = psi(r) (r^2; r^4)_inf O(r) as integer power series to r^{N}", lhs == rhs)
# the bilateral sum: J + K = sum_{m in Z} r^m Q^{m^2}/(-Q; Q)_m with 1/(-Q; Q)_{-n-1} = 2 Q^{-n(n+1)/2} (-Q; Q)_n
mp.mp.dps = 40
def inv_negQ(Q, m):                  # 1/(-Q; Q)_m = (-Q^{m+1}; Q)_inf/(-Q; Q)_inf for every integer m
    a = mp.mpc(1); b = mp.mpc(1); i = 0
    while True:
        ta = Q**(m + 1 + i); tb = Q**(1 + i)
        a *= 1 + ta; b *= 1 + tb; i += 1
        if abs(ta) < 1e-45 and abs(tb) < 1e-45 and i > 5: return a / b
Q = mp.mpc(0.3, 0.4)
ok = all(abs(inv_negQ(Q, -n - 1) - 2 * Q**(-n * (n + 1) / mp.mpf(2)) * mp.fprod(1 + Q**j for j in range(1, n + 1))) < 1e-30 * abs(inv_negQ(Q, -n - 1)) for n in range(6))
ok &= all(abs(inv_negQ(Q, m) - 1 / mp.fprod(1 + Q**j for j in range(1, m + 1))) < 1e-30 for m in range(6))
check("1/(-Q; Q)_m for every integer m: = 1/prod for m >= 0, = 2 Q^{-n(n+1)/2}(-Q; Q)_n for m = -n-1", ok)
r = mp.mpc(0.35, 0.3); Q = r * r
bil = mp.fsum(r**m * Q**(m * m) * inv_negQ(Q, m) for m in range(-40, 41))
Jv = mp.fsum(r**(2 * m * m + m) / mp.fprod(1 + Q**j for j in range(1, m + 1)) for m in range(40))
Kv = 2 * mp.fsum(r**((n + 1)**2) * mp.fprod(1 + Q**j for j in range(1, n + 1)) for n in range(40))
check("the two halves: J + K = sum_{m in Z} r^m Q^{m^2}/(-Q; Q)_m at r = 0.35 + 0.3i", abs(bil - Jv - Kv) < 1e-30)
def theta(x, Q): return mp.fsum(Q**(m * m) * x**m for m in range(-60, 61))
def poch(a, Q, n):
    p = mp.mpc(1)
    for i in range(n): p *= 1 - a * Q**i
    return p
def qpinf(a, Q):
    p = mp.mpc(1); i = 0
    while True:
        t = a * Q**i; p *= 1 - t; i += 1
        if abs(t) < 1e-45: return p
devs = []
for z, Q in ((mp.mpc(0.7, -1.3), mp.mpc(0.2, 0.35)), (mp.mpc(-2.5, 0.4), mp.mpc(-0.45, 0.1)), (mp.mpc(0.05, 0.02), mp.mpc(0.1, -0.6))):
    L = mp.fsum(z**m * Q**(m * m) * inv_negQ(Q, m) for m in range(-45, 46))
    S1 = mp.fsum(Q**(j * j + j) * z**(-j) / poch(Q, Q, 2 * j) for j in range(80))
    S2 = mp.fsum(Q**((j + 1)**2) * z**(-j) / poch(Q, Q, 2 * j + 1) for j in range(80))
    R = qpinf(Q, Q * Q) * (theta(z, Q) * S1 + theta(z * Q, Q) * S2)
    devs.append(abs(L - R) / abs(L))
check("Lemma P201 at three complex pairs (z, Q), z far from 1 included", max(devs) < 1e-28, f"max rel. difference {mp.nstr(max(devs), 2)}")
check("1/(-Q; Q)_inf = (Q; Q^2)_inf; Euler's expansion 1/(-Q; Q)_m = (Q; Q^2)_inf sum_k Q^{k(k+1)/2 + mk}/(Q; Q)_k for m = -3 ... 3",
      abs(1 / mp.fprod(1 + Q**j for j in range(1, 400)) - qpinf(Q, Q * Q)) < 1e-30 and
      all(abs(inv_negQ(Q, m) - qpinf(Q, Q * Q) * mp.fsum(Q**(k * (k + 1) // 2 + m * k) / poch(Q, Q, k) for k in range(200))) < 1e-25 for m in range(-3, 4)))
r = mp.mpc(0.3, 0.25); Q = r * r
check("theta(r) = psi(r) and theta(rQ) = psi(r)/r at Q = r^2", abs(theta(r, Q) - mp.fsum(r**(n * (n + 1) // 2) for n in range(200))) < 1e-30 and
      abs(theta(r * Q, Q) - mp.fsum(r**(n * (n + 1) // 2) for n in range(200)) / r) < 1e-30)
print(f"all checks passed: {all(results)}  ({len(results)} checks, {time.time()-T0:.0f} s)")
