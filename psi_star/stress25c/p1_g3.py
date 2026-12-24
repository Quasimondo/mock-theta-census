# 25c, Priority 1: v238 Theorem 250 (the four-way identity) exactly modulo primes, and the radial limits of g3
# (v238 Theorem 251, Corollary 103; v242 Theorem 260) numerically from the q-series.
#   g3(x, q) = sum_{n>=1} q^{n(n-1)} / (x, q/x; q)_n,  j(x, q) = (x, q/x, q; q)_inf,
#   G_m(x; q) = (1 + x^{3m})^{-1} sum_{j=1}^m (-1)^j x^{3j-2} q^{-(3j+1)j/2} (q^j + x)   (q a primitive m-th root)
#   F_tail = -1/x + x^{-2} (1 - Delta)^{-1} sum_{j=1}^m (q/x;q)_{j-1} (x;q)_j q^j,  Delta = (1 - x^m)(1 - x^{-m})
#   F_fwd  = (1 - 1/Delta)^{-1} sum_{j=1}^m q^{j(j-1)} / (x, q/x; q)_j
#   F_Sch  = (1 - x^m - x^{-m})^{-1} sum_{n<m} q^n (x;q)_n (q/x;q)_n
#   M^eps(q) = (q^B;q^B)^2 j(eps q^{B/2}, q^B)^2 / (z q^A j(eps z q^{A+B/2}, q^B)^2 j(z q^A, q^B)), z = zeta_b^a
import math, random, time, sys
import mpmath as mp
random.seed(25)

# ---------------- Theorem 250 modulo primes ----------------
def primes_1_mod(m, count, lo=10**6):
    out = []; p = lo - lo % m + 1
    while len(out) < count:
        if p > 2 and all(p % d for d in range(2, int(p**0.5) + 1)): out.append(p)
        p += m
    return out

def prim_roots_of_unity(m, p):
    # find a generator of F_p^*, then elements of exact order m
    fac = []; n = p - 1; d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: fac.append(n)
    g = 2
    while any(pow(g, (p - 1) // f, p) == 1 for f in fac): g += 1
    w = pow(g, (p - 1) // m, p)
    return [pow(w, e, p) for e in range(1, m + 1) if math.gcd(e, m) == 1]

def four_functions(m, q, x, p):
    inv = lambda a: pow(a % p, p - 2, p)
    xi = inv(x)
    def poch(a, n):
        r = 1
        for i in range(n): r = r * (1 - a * pow(q, i, p)) % p
        return r
    Delta = (1 - pow(x, m, p)) * (1 - pow(xi, m, p)) % p
    N = sum((-1)**j * pow(x, 3 * j - 2, p) * inv(pow(q, (3 * j + 1) * j // 2, p)) * (pow(q, j, p) + x) for j in range(1, m + 1)) % p
    G = N * inv(1 + pow(x, 3 * m, p)) % p
    St = sum(poch(q * xi, j - 1) * poch(x, j) * pow(q, j, p) for j in range(1, m + 1)) % p
    Ft = (-xi + xi * xi * St * inv(1 - Delta)) % p
    Sf = sum(pow(q, j * (j - 1), p) * inv(poch(x, j) * poch(q * xi, j)) for j in range(1, m + 1)) % p
    Ff = Sf * inv(1 - inv(Delta)) % p
    Ss = sum(pow(q, n, p) * poch(x, n) * poch(q * xi, n) for n in range(m)) % p
    Fs = Ss * inv(1 - pow(x, m, p) - pow(xi, m, p)) % p
    return G, Ft, Ff, Fs, N

def check_250(mmax=30, npr=2, nx=12):
    bad = 0; tested = 0; divfail = 0; sum3 = 0
    for m in range(1, mmax + 1):
        for p in primes_1_mod(3 * m, npr):
            w3 = pow(prim_roots_of_unity(3, p)[0], 1, p)
            for q in prim_roots_of_unity(m, p):
                for _ in range(nx):
                    x = random.randrange(2, p - 1)
                    try:
                        G, Ft, Ff, Fs, N = four_functions(m, q, x, p)
                        if not (G == Ft == Ff == Fs): bad += 1
                        if pow(x, m, p) == p - 1 and N % p: divfail += 1
                        Gs = [four_functions(m, q, x * pow(w3, e, p) % p, p)[0] for e in range(3)]
                        if sum(Gs) % p: sum3 += 1
                        tested += 1
                    except ZeroDivisionError:
                        pass
                # (1 + x^m) | N_m: N_m vanishes at every root of 1 + x^m in F_p (when they exist)
                for r in prim_roots_of_unity(2 * m, p) if (p - 1) % (2 * m) == 0 else []:
                    if sum((-1)**j * pow(r, 3 * j - 2, p) * pow(pow(q, (3 * j + 1) * j // 2, p), p - 2, p) * (pow(q, j, p) + r) for j in range(1, m + 1)) % p:
                        divfail += 1
    return tested, bad, divfail, sum3

# ---------------- radial limits of g3 ----------------
def zeta(n, k): return mp.expjpi(mp.mpf(2 * n) / k)

def G_exact(m, x, q):
    """the common value of Theorem 250: G_m, or F_Sch where 1 + x^{3m} = 0 (there G is a removable 0/0)"""
    if abs(1 + x**(3 * m)) > mp.mpf(10)**-8:
        N = mp.fsum((-1)**j * x**(3 * j - 2) * q**(-(3 * j + 1) * j // 2) * (q**j + x) for j in range(1, m + 1))
        return N / (1 + x**(3 * m))
    def poch(a, n):
        r = mp.mpc(1)
        for i in range(n): r *= (1 - a * q**i)
        return r
    S = mp.fsum(q**n * poch(x, n) * poch(q / x, n) for n in range(m))
    return S / (1 - x**m - x**(-m))

import numpy as np
def logpoch_inf(a, Q):
    """log (a; Q)_inf, numpy complex128, sum of log(1 - a Q^i) (only exp of the sum is used, so branches do not matter)"""
    a = complex(a); Q = complex(Q); lQ = np.log(Q)
    N = int(45 / (-lQ.real)) + 10
    i = np.arange(N)
    return complex(np.sum(np.log1p(-a * np.exp(i * lQ))))

def logj(x, Q):
    return logpoch_inf(x, Q) + logpoch_inf(complex(Q) / complex(x), Q) + logpoch_inf(Q, Q)

def g3(x, Q):
    """g3(x, Q) = sum_{n>=1} Q^{n(n-1)}/(x, Q/x; Q)_n, terms formed in log space (numpy complex128)"""
    x = complex(x); Q = complex(Q); lQ = np.log(Q)
    N = int(np.sqrt(60 / (-lQ.real))) + 50
    n = np.arange(1, N + 1)
    ld = np.cumsum(np.log1p(-x * np.exp((n - 1) * lQ)) + np.log1p(-np.exp(n * lQ) / x))
    return complex(np.sum(np.exp(n * (n - 1) * lQ - ld)))

def logpoch_mp(a, Q):
    """log (a; Q)_inf: the product itself is formed (mpmath exponents do not overflow), one log at the end"""
    P = mp.mpc(1); term = mp.mpc(a); eps = mp.mpf(10)**(-mp.mp.dps - 5)
    while abs(term) >= eps:
        P *= (1 - term); term *= Q
    return mp.log(P)

def g3_mp(x, Q):
    s = mp.mpc(0); den = mp.mpc(1); n = 1; Qn1 = mp.mpc(1); xi = 1 / x; Qp = mp.mpc(1)   # Qp = Q^{n(n-1)}
    while True:
        den *= (1 - x * Qn1) * (1 - Q * xi * Qn1)
        term = Qp / den
        s += term
        if abs(term) < mp.mpf(10)**(-mp.mp.dps) * max(1, abs(s)) and n > 10: return s
        Qp *= Q**(2 * n); Qn1 *= Q; n += 1

def radial(a, b, A, B, h, k, ts):
    z = zeta(a, b)
    kp = k // math.gcd(k, B); Bp = B // math.gcd(k, B)
    Q0 = zeta(h * Bp, kp); X0 = z * zeta(h * A, k)
    alpha = (kp * (mp.mpf(a) / b + mp.mpf(A * h) / k)) % 1
    nal = min(alpha, 1 - alpha)
    eps = (-1)**(h * Bp - 1)
    vals = []; Msize = []
    for t in ts:
        small = nal < mp.mpf(1) / 6 - mp.mpf(10)**-20
        if small:     # M^eps is exponentially large: 60 digits, mpmath
            tau = mp.mpf(h) / k + 1j * t / (2 * mp.pi)
            q = mp.exp(2j * mp.pi * tau); qB2 = mp.exp(1j * mp.pi * B * tau)
            Q = q**B; zc = z; X = zc * q**A
            G3 = g3_mp(X, Q)
            ljm = lambda x: logpoch_mp(x, Q) + logpoch_mp(Q / x, Q) + logpoch_mp(Q, Q)
            lM = 2 * logpoch_mp(Q, Q) + 2 * ljm(eps * qB2) - mp.log(zc * q**A) - 2 * ljm(eps * zc * q**A * qB2) - ljm(zc * q**A)
            Mv = mp.exp(lM); Msize.append(float(abs(Mv)))
            vals.append(G3 - Mv)
            continue
        tau = complex(mp.mpf(h) / k) + 1j * float(t) / (2 * math.pi)
        q = np.exp(2j * np.pi * tau)
        qB2 = np.exp(1j * np.pi * B * tau)
        Q = q**B; zc = complex(z); X = zc * q**A
        G3 = g3(X, Q)
        if abs(nal - mp.mpf(1) / 6) < mp.mpf(10)**-20:
            lM = 2 * logpoch_inf(Q, Q) + 2 * logj(eps * qB2, Q) - np.log(zc * q**A) - 2 * logj(eps * zc * q**A * qB2, Q) - logj(zc * q**A, Q)
            Mv = np.exp(lM)
            Msize.append(abs(Mv))
            fac = mp.mpf(1) / 2 if abs(nal - mp.mpf(1) / 6) < mp.mpf(10)**-20 else 1
            vals.append(G3 - fac * Mv)
        else:
            vals.append(G3)
    # prediction
    if abs(nal - mp.mpf(1) / 6) < mp.mpf(10)**-20:
        cA = 3 * (mp.mpf(1) / 2 - mp.mpf(A) / B)
        f = lambda u: mp.exp(cA * u) * G_exact(kp, X0 * mp.exp(u), Q0)
        # [u^0] of a function with a simple pole at 0: average over a small circle
        r = mp.mpf("0.01"); Nn = 64
        pred = mp.fsum(f(r * mp.expjpi(mp.mpf(2 * i) / Nn)) for i in range(Nn)) / Nn
        kind = "boundary 1/6"
    else:
        pred = G_exact(kp, X0, Q0)
        kind = "||alpha|| < 1/6" if nal < mp.mpf(1) / 6 else "||alpha|| > 1/6"
    return [mp.mpc(v) for v in vals], pred, kind, float(nal), kp, (max(Msize) if Msize else 0)

if __name__ == "__main__":
    t0 = time.time()
    tested, bad, divfail, sum3 = check_250(int(sys.argv[1]) if len(sys.argv) > 1 else 24)
    print("Theorem 250 modulo primes p = 1 mod 3m (two primes per m, all primitive m-th roots q, 12 random x): %d evaluations, G = F_tail = F_fwd = F_Sch fails %d times; (1 + x^m) | N_m fails %d times; G(x) + G(w x) + G(w^2 x) != 0: %d times [%.0f s]"
          % (tested, bad, divfail, sum3, time.time() - t0), flush=True)
    mp.mp.dps = 60
    KSMALL = 6      # cusps with ||alpha|| < 1/6 (where |M| is large and 60-digit arithmetic is used) only for k <= 6
    families = [(1, 3, 0, 1), (1, 4, 0, 1), (1, 2, 1, 2), (2, 5, 1, 3), (1, 6, 0, 1), (1, 1, 1, 3)]
    print("Radial limits of g3(zeta_b^a q^A, q^B) (minus M^eps or M^eps/2 where the theorems subtract it) at q = zeta_k^h e^{-t}, k <= 12:")
    worst = {}; count = {}; bigM = {}
    for (a, b, A, B) in families:
        print("  family (a,b,A,B) = (%d,%d,%d,%d) started [%.0f s]" % (a, b, A, B, time.time() - t0), flush=True)
        for k in range(1, 13):
            for h in range(k):
                if math.gcd(h, k) != 1: continue
                kp = k // math.gcd(k, B)
                z0 = zeta(a, b); X0 = z0 * zeta(h * A, k); al = (kp * (mp.mpf(a) / b + mp.mpf(A * h) / k)) % 1
                small = min(al, 1 - al) < mp.mpf(1) / 6 - mp.mpf(10)**-20
                if small and k > KSMALL: continue
                T = [mp.mpf(x) / (kp * kp * B) for x in (("0.06", "0.045", "0.035", "0.03") if small else ("0.04", "0.02", "0.01", "0.005"))]
                try:
                    vals, pred, kind, nal, kp, Msz = radial(a, b, A, B, h, k, T)
                except (ZeroDivisionError, RuntimeError) as e:
                    print("  (a,b,A,B) = (%d,%d,%d,%d), h/k = %d/%d: skipped (%s)" % (a, b, A, B, h, k, e)); continue
                # Richardson: cubic in t through the four values
                Mt = mp.matrix([[t**p for p in range(4)] for t in T]); y = mp.matrix(vals)
                L = mp.lu_solve(Mt, y)[0]
                err = abs(L - pred); raw = abs(vals[-1] - pred)
                key = kind
                worst[key] = max(worst.get(key, 0), float(err)); count[key] = count.get(key, 0) + 1
                bigM[key] = max(bigM.get(key, 0), Msz)
                if err > 1e-3:
                    print("  (a,b,A,B) = (%d,%d,%d,%d), h/k = %d/%d (k' = %d, ||alpha|| = %.4f, %s): extrapolated %s vs predicted %s, error %.1e (raw %.1e)"
                          % (a, b, A, B, h, k, kp, nal, kind, mp.nstr(L, 10), mp.nstr(pred, 10), float(err), float(raw)), flush=True)
    for key in worst:
        print("  %-16s %3d cusps: largest error of the extrapolated limit %.1e (largest |M| subtracted %.1e)" % (key, count[key], worst[key], bigM.get(key, 0)))
    print("[%.0f s]" % (time.time() - t0))
