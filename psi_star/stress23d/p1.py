"""Round 23d, Priority 1: g_r = gcd_i Tr(R_r rho^{-i}) for odd r (v273 Lemma P369, Theorem 304), extended beyond r = 99.

Own code. Definitions (v261 §3, v272): d = (r-1)/2, c_n(p) = (-1)^n p^{n(n+1)} (p; p^2)_n,
A_r(T) = sum_{n<=d} c_n(rho) T^n,  B_r(T) = T^d A_r(1/T)|_{rho -> rho^{-1}} = sum_n c_n(rho^{-1}) T^{d-n},
R_r = Res_T(A_r, B_r) in Z[rho].

Method (exact, multi-modular): for primes q = 1 mod r (about 60 bits) Phi_r splits; with w a primitive r-th root of unity
mod q the embeddings are rho -> w^k, k in (Z/r)^*; R_r(w^k) mod q is the resultant of the reduced polynomials over F_q
(the leading coefficient c_d(w^k) is a unit mod q because 1 - rho^m, 0 < m < r, divides a power of the primes of r,
and q is prime to r; B has leading coefficient 1). The traces Tr(R_r rho^{-i}) = sum_k R_r(w^k) w^{-ik} mod q are
combined by the Chinese remainder theorem until the modulus exceeds 2 phi(r) H with the proved bound
H = ((4^{d+1} - 1)/3)^d >= max |sigma(R_r)|  (Hadamard: |Res(A, B)| <= ||A||_2^{deg B} ||B||_2^{deg A}, and
|c_n(sigma rho)| <= 2^n because |1 - rho^m| <= 2). Symmetric residues give the exact integers.
The conjugates sigma_k(R_r) are recovered from the r traces by the inverse discrete Fourier transform (high precision),
which gives log10 max |sigma(R_r)| without a separate computation.
"""
import sys, time, math
import mpmath as mp
from flint import nmod_poly, fmpz

T0 = time.time()


def pr(s):
    print(s, flush=True)


def is_prime(n):
    return fmpz(n).is_prime()


def primes_1_mod(r, count, start_bits=61):
    out = []
    k = ((1 << start_bits) - 1) // (2 * r)
    while len(out) < count:
        q = 2 * k * r + 1
        if is_prime(q):
            out.append(q)
        k -= 1
    return out


def prim_root_r(q, r):
    """an element of exact order r mod q"""
    fac = [p for p in range(2, r + 1) if r % p == 0 and all(p % s for s in range(2, int(p ** 0.5) + 1))]
    g = 2
    while True:
        w = pow(g, (q - 1) // r, q)
        if w != 1 and all(pow(w, r // p, q) != 1 for p in fac):
            return w
        g += 1


def coeffs(rho, d, q):
    """c_n(rho) mod q, n = 0..d"""
    out = [1]; poch = 1
    for n in range(1, d + 1):
        poch = poch * (1 - pow(rho, 2 * n - 1, q)) % q
        out.append(((-1) ** n * pow(rho, n * (n + 1), q) * poch) % q)
    return out


def traces_mod(r, q):
    d = (r - 1) // 2
    w = prim_root_r(q, r)
    units = [k for k in range(1, r) if math.gcd(k, r) == 1]
    Rk = {}
    for k in units:
        rho = pow(w, k, q); rinv = pow(rho, q - 2, q)
        a = coeffs(rho, d, q); b = coeffs(rinv, d, q)
        A = nmod_poly(a, q); B = nmod_poly(b[::-1], q)
        Rk[k] = int(A.resultant(B))
    tr = []
    for i in range(r):
        s = 0
        for k in units:
            s += Rk[k] * pow(w, (-i * k) % r, q)
        tr.append(s % q)
    return tr


def g_r(r):
    d = (r - 1) // 2
    phi = sum(1 for k in range(1, r) if math.gcd(k, r) == 1)
    logH = d * math.log2((4 ** (d + 1) - 1) / 3)
    need_bits = logH + math.log2(2 * phi) + 2
    qs = primes_1_mod(r, int(need_bits / 60) + 2)
    M = 1; vals = [0] * r
    for q in qs:
        t = traces_mod(r, q)
        # CRT combine
        inv = pow(M % q, q - 2, q)
        for i in range(r):
            vals[i] = vals[i] + M * (((t[i] - vals[i]) * inv) % q)
        M *= q
    assert M.bit_length() > need_bits
    vals = [v - M if v > M // 2 else v for v in vals]
    g = 0
    for v in vals:
        g = math.gcd(g, v)
    return g, vals, phi, len(qs), need_bits


def conj_max(r, vals):
    """sigma_k(R) = (1/r) sum_i T_i w^{ik} (w = e^{2 pi i/r} in C); returns log10 max |sigma_k|"""
    digs = max(len(str(abs(v))) for v in vals) + 30
    mp.mp.dps = digs
    best = mp.mpf(0)
    for k in range(1, r):
        if math.gcd(k, r) != 1:
            continue
        s = mp.fsum(vals[i] * mp.expjpi(mp.mpf(2 * i * k) / r) for i in range(r)) / r
        best = max(best, abs(s))
    return float(mp.log10(best))


def factor_report(g, r):
    """split g into the part from 2, the part from the primes of r, and the rest"""
    rest = abs(g); two = 0
    while rest and rest % 2 == 0:
        rest //= 2; two += 1
    rp = {}
    for p in range(3, r + 1, 2):
        if r % p == 0 and all(p % s for s in range(3, int(p ** 0.5) + 1, 2)):
            while rest % p == 0:
                rest //= p; rp[p] = rp.get(p, 0) + 1
    return two, rp, rest


def main(r_lo, r_hi, conj=True):
    pr("== 23d.1 g_r for odd r in [%d, %d] ==" % (r_lo, r_hi))
    for r in range(r_lo, r_hi + 1, 2):
        t = time.time()
        g, vals, phi, nq, bits = g_r(r)
        two, rp, rest = factor_report(g, r)
        lc = conj_max(r, vals) if conj else float('nan')
        flag = "" if rest == 1 else "   <-- ODD PRIME FACTOR NOT DIVIDING r: %d" % rest
        pr("  r = %3d (phi %3d): g_r = 2^%d * %s * %d; log10 max|sigma(R_r)| = %.1f (0.037 r^2 = %.1f); %d primes q, bound %d bits   [%.1f s, total %.0f s]%s" % (
            r, phi, two, "*".join("%d^%d" % (p, e) for p, e in rp.items()) if rp else "1", rest, lc, 0.037 * r * r, nq, int(bits),
            time.time() - t, time.time() - T0, flag))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), conj=(len(sys.argv) < 4))
