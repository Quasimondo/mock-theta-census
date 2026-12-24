"""Round 23e, Priority 2: the congruences against exact coefficients (mod 2^16 arithmetic, numpy int64).

Fifth order (v235 Theorem 246 / Corollary 100, which rest on v244 Theorem 263): psi0, psi1, f0, f1 mod 4, n <= 10^5.
Tenth order (v245 Theorem 264, Corollary 107, Corollary 108, Theorem 266; v247 Corollary 111): phi10, psi10 mod 8.
Hurwitz class numbers from PARI (qfbhclassno), 12 H integral. Factorisations by an own smallest-prime-factor sieve.
"""
import sys, time, math
import numpy as np
import cypari2

T0 = time.time()
pari = cypari2.Pari(); pari.allocatemem(2 * 10 ** 9)
MASK = (1 << 16) - 1


def pr(s):
    print(s, flush=True)


def div_1pm(v, e, sg):
    """v / (1 - sg q^e) mod 2^16: w[i] += sg w[i-e], blockwise"""
    N = len(v)
    for s in range(e, N, e):
        t = min(e, N - s)
        v[s:s + t] = (v[s:s + t] + sg * v[s - e:s - e + t]) & MASK
    return v


def mul_1pm(v, e, sg):
    """v * (1 + sg q^e)"""
    w = v.copy()
    w[e:] = (w[e:] + sg * v[:-e]) & MASK
    return w


def tenth(N):
    ph = np.zeros(N, np.int64); ps = np.zeros(N, np.int64)
    v = np.zeros(N, np.int64); v[0] = 1
    n = 0
    while n * (n + 1) // 2 < N:
        v = div_1pm(v, 2 * n + 1, 1)
        s = n * (n + 1) // 2
        ph[s:] = (ph[s:] + v[:N - s]) & MASK
        s2 = (n + 1) * (n + 2) // 2
        if s2 < N:
            ps[s2:] = (ps[s2:] + v[:N - s2]) & MASK
        n += 1
    return ph, ps


def fifth(N):
    p0 = np.zeros(N, np.int64); p1 = np.zeros(N, np.int64); f0 = np.zeros(N, np.int64); f1 = np.zeros(N, np.int64)
    u = np.zeros(N, np.int64); u[0] = 1          # (-q; q)_n
    w = np.zeros(N, np.int64); w[0] = 1          # 1/(-q; q)_n
    n = 0
    while n * (n + 1) // 2 < N:
        if n:
            u = mul_1pm(u, n, 1)
            w = div_1pm(w, n, -1)
        for arr, s, src in ((p1, n * (n + 1) // 2, u), (p0, (n + 1) * (n + 2) // 2, u), (f0, n * n, w), (f1, n * n + n, w)):
            if s < N:
                arr[s:] = (arr[s:] + src[:N - s]) & MASK
        n += 1
    return p0, p1, f0, f1


def theta4_times(v):
    N = len(v); out = v.copy(); k = 1
    while k * k < N:
        out[k * k:] = (out[k * k:] + 2 * (-1) ** k * v[:N - k * k]) & MASK
        k += 1
    return out


def spf_sieve(N):
    spf = np.zeros(N + 1, np.int64)
    for p in range(2, int(N ** 0.5) + 1):
        if spf[p] == 0:
            idx = np.arange(p * p, N + 1, p)
            sel = spf[idx] == 0
            spf[idx[sel]] = p
    r = np.arange(N + 1); spf[spf == 0] = r[spf == 0]
    return spf


def factor(n, spf):
    out = {}
    while n > 1:
        p = int(spf[n]); e = 0
        while n % p == 0:
            n //= p; e += 1
        out[p] = e
    return out


def jacobi(a, n):
    a %= n; res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def class246(D, spf):
    """predicted c(n) mod 4 class: 'odd', 2, 0 (Theorem 246)"""
    fa = factor(D, spf)
    odd = [p for p, e in fa.items() if e % 2]
    if len(odd) == 1 and fa[odd[0]] % 4 == 1:
        return "odd"
    if len(odd) == 2:
        p, q = odd
        if fa[p] % 4 == 1 and fa[q] % 4 == 1:
            S = {7, 17, 43, 53}
            ps, qs = p % 60 in S, q % 60 in S
            if ps and qs and jacobi(p, q) == 1:
                return 2
            if (not ps) and (not qs) and jacobi(p, q) == -1:
                return 2
    return 0


def block_fifth(N):
    p0, p1, f0, f1 = fifth(N + 1)
    spf = spf_sieve(60 * N + 12)
    pr("  fifth-order series mod 2^16 to q^%d [%.0f s]" % (N, time.time() - T0))
    for name, arr, Dof, ns in (("psi0", p0, lambda n: 60 * n - 1, range(1, N + 1)), ("psi1", p1, lambda n: 60 * n + 11, range(0, N + 1)),
                               ("f0 (odd n)", f0, lambda n: 60 * n - 1, range(1, N + 1, 2)), ("f1 (even n)", f1, lambda n: 60 * n + 11, range(0, N + 1, 2))):
        bad = 0; cnt = 0; stats = {"odd": 0, 2: 0, 0: 0}
        for n in ns:
            c = int(arr[n]) % 4
            cl = class246(Dof(n), spf)
            stats[cl] += 1; cnt += 1
            ok = (c % 2 == 1) if cl == "odd" else (c == cl)
            if not ok:
                bad += 1
                if bad <= 3:
                    pr("    mismatch %s n = %d: c mod 4 = %d, predicted %s" % (name, n, c, cl))
        pr("  v235 Theorem 246 / Cor 100, %s: %d values n <= %d, classes odd/2/0 = %d/%d/%d: %d mismatches   [%.0f s]" % (
            name, cnt, N, stats["odd"], stats[2], stats[0], bad, time.time() - T0))


def chi_m4(m):
    return 1 if m % 4 == 1 else -1


def block_tenth(N):
    ph, ps = tenth(N + 1)
    spf = spf_sieve(5 * N + 2)
    pr("  phi10, psi10 mod 2^16 to q^%d [%.0f s]" % (N, time.time() - T0))
    # Theorem 264
    for name, arr, Mof, n0 in (("phi10", ph, lambda n: 5 * n + 1, 0), ("psi10", ps, lambda n: 5 * n - 1, 1)):
        bad = 0; cnt = 0
        for n in range(n0, N + 1):
            M = Mof(n); c = int(arr[n]) % 4; cnt += 1
            s = math.isqrt(M)
            if s * s == M:
                so = s
                while so % 2 == 0:
                    so //= 2
                pred = ((-1) ** (2 * s // 5) * chi_m4(so)) % 4
            else:
                Mo = M
                while Mo % 2 == 0:
                    Mo //= 2
                fa = factor(Mo, spf)
                odd = [p for p, e in fa.items() if e % 2]
                pred = 2 if (len(odd) == 1 and odd[0] % 4 == 3 and fa[odd[0]] % 4 == 1) else 0
            if c != pred:
                bad += 1
                if bad <= 3:
                    pr("    mismatch %s n = %d: %d vs %d" % (name, n, c, pred))
        pr("  v245 Theorem 264, %s: %d values n <= %d: %d mismatches   [%.0f s]" % (name, cnt, N, bad, time.time() - T0))
    # Corollary 108 (1): c(phi10; 8k) = 0 mod 8 unless 40k+1 is a square; c(psi10; 8k+2) = 0 mod 8 unless 40k+9 is a square
    for name, arr, r, lin in (("phi10, 8k", ph, 0, lambda k: 40 * k + 1), ("psi10, 8k+2", ps, 2, lambda k: 40 * k + 9)):
        bad = 0; cnt = 0
        for k in range((N - r) // 8 + 1):
            L = lin(k)
            if math.isqrt(L) ** 2 != L:
                cnt += 1
                if int(arr[8 * k + r]) % 8:
                    bad += 1
        pr("  v245 Corollary 108 (1), %s: c = 0 mod 8 at the %d non-square cases: %d failures" % (name, cnt, bad))
    # Theorem 266 (n = 8k+6 phi, 8k psi; D = 7 mod 8) and Corollary 111 (n = 8k+2 phi, 8k+4 psi; D = 3 mod 8)
    tph = theta4_times(ph); tps = theta4_times(ps)
    Dmax = 5 * N + 2
    H12 = [0] + [int(x) for x in pari("vector(%d,n,12*qfbhclassno(n))" % Dmax)]
    for label, arr, tarr, r, Dof, kmin in (("Thm 266, phi10 n = 8k+6", ph, tph, 6, lambda n: 5 * n + 1, 0), ("Thm 266, psi10 n = 8k", ps, tps, 0, lambda n: 5 * n - 1, 1),
                                         ("Cor 111, phi10 n = 8k+2", ph, tph, 2, lambda n: 5 * n + 1, 0), ("Cor 111, psi10 n = 8k+4", ps, tps, 4, lambda n: 5 * n - 1, 0)):
        bad = 0; cnt = 0
        for k in range(kmin, (N - r) // 8 + 1):
            n = 8 * k + r; D = Dof(n)
            if H12[D] % 12:
                raise ValueError("H(D) not integral at D = %d" % D)
            H = H12[D] // 12
            sig = 0
            d = 1
            while d * d <= D:
                if D % d == 0:
                    for dd in {d, D // d}:
                        rr = dd % 5
                        sig += (0 if rr == 0 else (1 if rr in (1, 4) else -1)) * dd
                d += 1
            if sig % 2:
                raise ValueError("sigma odd at D = %d" % D)
            nh = 0; kk = 1
            while 4 * kk * kk < D:
                x2 = 20 * kk * kk - D
                if x2 > 0:
                    x = math.isqrt(x2)
                    if x * x == x2 and 0 < x < 4 * kk:
                        nh += 5 * kk - x
                kk += 1
            pred = (2 * H + sig // 2 + 2 * nh + int(tarr[n])) % 8
            cnt += 1
            if int(arr[n]) % 8 != pred:
                bad += 1
                if bad <= 3:
                    pr("    mismatch %s n = %d: c = %d, predicted %d" % (label, n, int(arr[n]) % 8, pred))
        pr("  v245/v247 %s: %d values n <= %d (D <= %d): %d mismatches   [%.0f s]" % (label, cnt, N, Dof(N), bad, time.time() - T0))


if __name__ == "__main__":
    pr("== 23e.2 the congruences against exact coefficients ==")
    block_fifth(int(sys.argv[1]) if len(sys.argv) > 1 else 100000)
    block_tenth(int(sys.argv[2]) if len(sys.argv) > 2 else 100000)
