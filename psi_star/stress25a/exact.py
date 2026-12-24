# 25a: exact coefficients to n = 10^5: OE(n) (O(q) = sum q^{m(m+1)/2}/(q^2;q^2)_m), c(n) (theta4 * O),
# V1(n) (v1(q) = sum q^{m(m+1)/2}/(-q^2;q^2)_m) and p(n) (P(q) = sum_{m>=1} (-1)^{m-1} q^{2m^2}/(-q;q^2)_{2m}),
# and g(n) (G(-1; q) = sum (-1)^m q^{m(m+1)/2}/(q^2;q^2)_m), each from its own definition, modulo 32 primes below 2^31 (numpy), then Chinese remainders.
# Checks: Ramanujan's identity (L1) theta4*O = v1(-q) - 2P exactly; and the first 3000
# coefficients of each series against a direct computation with Python integers.
import sys, time, pickle
import numpy as np

def primes_below(x, k):
    out = []; n = x - 1
    while len(out) < k:
        if n % 2 and all(n % d for d in range(3, int(n**0.5) + 1, 2)): out.append(n)
        n -= 2
    return out

def div_1mq(a, d, P):  # a /(1 - q^d) mod P, a shape (np, N+1)
    npr, L = a.shape
    pad = (-L) % d
    b = np.concatenate([a, np.zeros((npr, pad), dtype=np.int64)], axis=1).reshape(npr, -1, d)
    b = np.cumsum(b, axis=1) % P[:, None, None]
    return b.reshape(npr, -1)[:, :L]

def div_1pq(a, d, P):  # a /(1 + q^d): y_i = x_i - y_{i-1} along each chain
    npr, L = a.shape
    pad = (-L) % d
    b = np.concatenate([a, np.zeros((npr, pad), dtype=np.int64)], axis=1).reshape(npr, -1, d)
    rows = b.shape[1]
    sg = np.where(np.arange(rows) % 2 == 0, 1, -1).astype(np.int64)[None, :, None]
    c = np.cumsum((b * sg) % P[:, None, None], axis=1) % P[:, None, None]
    c = (c * sg) % P[:, None, None]
    return c.reshape(npr, -1)[:, :L]

def shift(a, k):
    out = np.zeros_like(a)
    if k < a.shape[1]: out[:, k:] = a[:, :a.shape[1] - k]
    return out

def series_mod(N, P):
    npr = len(P); L = N + 1
    one = np.zeros((npr, L), dtype=np.int64); one[:, 0] = 1
    # O and v1
    O = one.copy(); v1 = one.copy(); G = one.copy()
    T = one.copy(); U = one.copy(); m = 1
    while m * (m + 1) // 2 <= N:
        T = div_1mq(shift(T, m), 2 * m, P); O = (O + T) % P[:, None]
        G = (G + (T if m % 2 == 0 else (P[:, None] - T))) % P[:, None]     # G(-1; q): signs (-1)^m
        U = div_1pq(shift(U, m), 2 * m, P); v1 = (v1 + U) % P[:, None]
        m += 1
    # P(q)
    Pq = np.zeros((npr, L), dtype=np.int64)
    R = one.copy(); m = 1
    while 2 * m * m <= N:
        R = shift(R, 4 * m - 2)                       # q^{2m^2} = q^{2(m-1)^2} q^{4m-2}
        R = div_1pq(R, 4 * m - 3, P); R = div_1pq(R, 4 * m - 1, P)
        Pq = (Pq + (R if m % 2 == 1 else (P[:, None] - R))) % P[:, None]
        m += 1
    # theta4 * O
    c = O.copy(); k = 1
    while k * k <= N:
        s = shift(O, k * k)
        c = (c + 2 * (s if k % 2 == 0 else (P[:, None] - s))) % P[:, None]
        k += 1
    return O, c, v1, Pq, G

def crt(rows, P):
    P = [int(p) for p in P]
    M = 1
    for p in P: M *= p
    # Garner
    inv = {}
    out = []
    coef = []
    for i, p in enumerate(P):
        prod = 1
        for q in P[:i]: prod = prod * q % p
        coef.append(pow(prod, -1, p))
    cols = rows.T.tolist()
    for col in cols:
        x = 0; mod = 1
        for i, p in enumerate(P):
            t = ((col[i] - x) % p) * coef[i] % p
            x += t * mod; mod *= p
        if x > M // 2: x -= M
        out.append(x)
    return out, M

def direct(N):
    """Python integers, N small"""
    def mul(a, b):
        r = [0] * (N + 1)
        for i, x in enumerate(a):
            if x:
                for j in range(N + 1 - i): r[i + j] += x * b[j]
        return r
    O = [0] * (N + 1); v1 = [0] * (N + 1); Pq = [0] * (N + 1)
    m = 0
    while m * (m + 1) // 2 <= N:
        t = [0] * (N + 1); t[m * (m + 1) // 2] = 1
        u = t[:]
        for k in range(1, m + 1):
            d = 2 * k
            for n in range(d, N + 1): t[n] += t[n - d]; u[n] -= u[n - d]
        O = [a + b for a, b in zip(O, t)]; v1 = [a + b for a, b in zip(v1, u)]
        m += 1
    m = 1
    while 2 * m * m <= N:
        t = [0] * (N + 1); t[2 * m * m] = (-1) ** (m - 1)
        for k in range(2 * m):
            d = 2 * k + 1
            for n in range(d, N + 1): t[n] -= t[n - d]
        Pq = [a + b for a, b in zip(Pq, t)]
        m += 1
    th = [0] * (N + 1); k = 0
    while k * k <= N:
        th[k * k] += (1 if k == 0 else 2) * (-1) ** k; k += 1
    return O, mul(th, O), v1, Pq

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 160000
    t0 = time.time()
    P = np.array(primes_below(2**31, 32), dtype=np.int64)
    O, c, v1, Pq, G = series_mod(N, P)
    print("series mod %d primes to n = %d: %.0f s" % (len(P), N, time.time() - t0), flush=True)
    # (L1): theta4 O = v1(-q) - 2P, mod every prime
    sg = np.where(np.arange(N + 1) % 2 == 0, 1, -1)[None, :]
    lhs = c; rhs = (v1 * sg - 2 * Pq) % P[:, None]
    print("(L1) theta4*O = v1(-q) - 2P exactly to q^%d: %s" % (N, bool(np.all((lhs - rhs) % P[:, None] == 0))))
    res = {}
    for name, arr in (("OE", O), ("c", c), ("V1", v1), ("p", Pq), ("g", G)):
        vals, M = crt(arr, P)
        res[name] = vals
    print("CRT done: %.0f s; modulus 2^%d; largest |OE(n)| = 10^%.1f, |c| = 10^%.1f, |V1| = 10^%.1f, |p| = 10^%.1f"
          % (time.time() - t0, M.bit_length(), *[len(str(max(abs(x) for x in res[k]))) - 1 for k in ("OE", "c", "V1", "p")]))
    # direct check of the first coefficients
    Nd = 3000
    d = direct(Nd)
    ok = all(res[k][:Nd + 1] == d[i] for i, k in enumerate(("OE", "c", "V1", "p")))
    print("first %d coefficients of all four series equal to a direct computation in integers: %s" % (Nd, ok))
    # a second set of primes for the CRT range: the values must not change
    P2 = np.array(primes_below(2**30, 32), dtype=np.int64)
    O2, c2, v12, P2q, _ = series_mod(N, P2)
    same = all(crt(a2, P2)[0][-50:] == res[k][-50:] for a2, k in ((O2, "OE"), (c2, "c"), (v12, "V1"), (P2q, "p")))
    print("last 50 coefficients equal with 32 other primes: %s" % same)
    with open("exact_%d.pkl" % N, "wb") as fh:
        pickle.dump(res, fh)
    print("[%.0f s]" % (time.time() - t0))
