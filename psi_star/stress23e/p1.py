"""Round 23e, Priority 1: the finite verifications behind the proofs (v244 Lemma P330, v245 Theorem 265, v245 Lemma P333,
v247 Theorem 269, v247 Theorem 270), with the bounds recomputed.

Own code. Tools: PARI/GP 2.19 through cypari2 (qfbhclassno, mfsturm, mfdim) as an independent tool; python-flint not
needed. Hurwitz class numbers in Zagier's normalisation (H(3) = 1/3, H(4) = 1/2); 12 H(n) is an integer. As a check of
the PARI values, 12 H(n) is also computed by counting reduced binary quadratic forms for n <= 3000.
Series: exact integer power series (Python ints).
"""
import sys, time, math
from fractions import Fraction
import cypari2

T0 = time.time()
pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)


def pr(s):
    print(s, flush=True)


# ------------------------------------------------------------------ Hurwitz class numbers
def H12_table(N):
    v = pari("vector(%d,n,12*qfbhclassno(n))" % N)
    return [0] + [int(x) for x in v]          # H12[n] = 12 H(n), n >= 1; H12[0] unused


def H12_forms(n):
    """12 H(n) by counting reduced forms ax^2 + bxy + cy^2 with b^2 - 4ac = -n (weights 1/2 for a = b = c, 1/3 for a = b = c... )"""
    if n % 4 in (1, 2):
        return 0
    tot = Fraction(0)
    b = n % 2
    while b * b <= n // 3 + 1:
        m = (b * b + n)
        if m % 4 == 0:
            m //= 4
            a = max(b, 1)
            while a * a <= m:
                if m % a == 0:
                    c = m // a
                    if c >= a:
                        w = Fraction(1)
                        if a == b == c:
                            w = Fraction(1, 3)
                        elif b == 0 and a == c:
                            w = Fraction(1, 2)
                        # count (a, b, c) and (a, -b, c) when 0 < b < a < c
                        if b == 0 or b == a or a == c:
                            tot += w
                        else:
                            tot += 2 * w
                a += 1
        b += 2
    return int(12 * tot)


def legendre5(n):
    r = n % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)


# ------------------------------------------------------------------ bounds
def index_G0(N):
    out = N; m = N; p = 2
    while p * p <= m:
        if m % p == 0:
            out = out * (p + 1) // p
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out = out * (m + 1) // m
    return out


def block_bounds():
    pr("-- the bounds, recomputed (index of the group, weight, Sturm/valence bound) against the text --")
    rows = [
        ("v244 Lemma P330", "h in M2(G0(1200), chi60), h^2 in M4(G0(1200))", 1200, 1, 2, 480, "D <= 480"),
        ("v245 Lemma P333", "h in M2(G0(400), chi20), h^2 in M4(G0(400))", 400, 1, 2, 120, "D <= 120"),
        ("v247 Theorem 270", "h in M2(G0(160), chi40), h^2 in M4(G0(160)) mod 2", 160, 1, 2, 48, "D <= 48 (h = O(q^51))"),
        ("v245 Theorem 265", "Delta_r of weight 9/2 on G0(40) cap {d = +-1 mod 5}", 40, 2, Fraction(9, 2), 54, "ord <= 54"),
        ("v247 Theorem 269", "Delta of weight 3/2 on G0(80) cap {d = +-1 mod 5}", 80, 2, Fraction(3, 2), 36, "ord <= 36"),
    ]
    for name, what, N, extra, k, text_b, text_s in rows:
        idx = index_G0(N) * extra
        bound = Fraction(k) * idx / 12
        if k == 2:
            # the argument: if c_D(h) = 0 for D <= B then ord(h^2) >= 2(B+1) > Sturm(M4) = 4 idx/12
            st4 = Fraction(4) * idx / 12
            B = st4 / 2
            ps = int(pari("mfsturm([%d,4])" % N))
            pr("  %-18s %-55s index %4d; Sturm(M4(G0(%d))) = 4*%d/12 = %s (PARI mfsturm: %d); so c_D(h) = 0 for D <= %s suffices; text: %s" % (
                name, what, idx, N, idx, st4, ps, B, text_s))
        else:
            pr("  %-18s %-55s index %4d (= [SL2:G0(%d)] * [G0(%d):G] = %d * 2; -I in G); valence bound k*index/12 = %s; text: %s" % (
                name, what, idx, N, N, index_G0(N), bound, text_s))


# ------------------------------------------------------------------ Lemma P330, Lemma P333
def block_P330(Dmax):
    H12 = H12_table(Dmax + 10)
    bad = 0; cnt = 0
    for D in range(3, Dmax + 1, 4):
        if legendre5(D) != 1:
            continue
        cnt += 1
        lhs = 0   # 12 * sum_y (-1)^y H(D - 15 y^2)
        y = 0
        while 15 * y * y < D:
            t = H12[D - 15 * y * y] * (1 if y == 0 else 2) * (-1) ** y
            lhs += t
            y += 1
        rhs = 0
        y = 1
        while 6 * y * y < D:            # 0 < x < 3y and 15 y^2 - x^2 = D  ->  6 y^2 < D < 15 y^2
            x2 = 15 * y * y - D
            if x2 > 0:
                x = math.isqrt(x2)
                if x * x == x2 and 0 < x < 3 * y:
                    rhs += (-1) ** (y - 1) * (3 * y - x)
            y += 1
        if lhs != 12 * rhs:
            bad += 1
            if bad <= 5:
                pr("    mismatch at D = %d: 12*LHS = %d, 12*RHS = %d" % (D, lhs, 12 * rhs))
    pr("  v244 Lemma P330: sum_y (-1)^y H(D - 15y^2) = sum (-1)^{y-1}(3y - x), all %d values D = 3 mod 4, (D/5) = 1, D <= %d: %d mismatches   [%.0f s]" % (
        cnt, Dmax, bad, time.time() - T0))
    return H12


def block_P333(Dmax, H12):
    bad = 0; cnt = 0
    for D in range(3, Dmax + 1, 4):
        if legendre5(D) != 1:
            continue
        cnt += 1
        lhs = 0
        y = 0
        while 5 * y * y < D:
            lhs += H12[D - 5 * y * y] * (1 if y == 0 else 2) * (-1) ** y
            y += 1
        nh = 0
        k = 1
        while 4 * k * k < D:            # 0 < x < 4k, 20k^2 - x^2 = D -> 4k^2 < D < 20 k^2
            x2 = 20 * k * k - D
            if x2 > 0:
                x = math.isqrt(x2)
                if x * x == x2 and 0 < x < 4 * k:
                    nh += 5 * k - x
            k += 1
        sig = sum(legendre5(d) * d for d in divisors(D))
        # lhs/12 + nh = sig/4  <=>  lhs + 12 nh = 3 sig
        if lhs + 12 * nh != 3 * sig:
            bad += 1
            if bad <= 5:
                pr("    mismatch at D = %d" % D)
    pr("  v245 Lemma P333: sum_y (-1)^y H(D - 5y^2) + nh5(D) = (1/4) sum_{d|D} (5/d) d, all %d values D = 3 mod 4, (D/5) = 1, D <= %d: %d mismatches   [%.0f s]" % (
        cnt, Dmax, bad, time.time() - T0))


def divisors(n):
    out = []; i = 1
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            if i * i != n:
                out.append(n // i)
        i += 1
    return out


# ------------------------------------------------------------------ Theorem 270 (1), (2)
def block_T270(Dmax):
    H12 = H12_table(Dmax + 10)
    bad1 = 0; bad2 = 0; cnt = 0; cnt2 = 0; nonint = 0
    for D in range(3, Dmax + 1, 8):
        cnt += 1
        s1 = 0           # sum 3 H((D - 5j^2)/2) = sum H12/4
        j = 1
        while 5 * j * j < D:
            d = (D - 5 * j * j) // 2
            s1 += H12[d]
            j += 2
        if s1 % 4:
            nonint += 1
        s1 //= 4
        s2 = 0
        j = 1
        while j * j < 2 * D:   # 5j^2 - 2m^2 = D with 0 < 2m < 3j forces D > 5j^2 - 9j^2/2 = j^2/2
            m2 = 5 * j * j - D
            if m2 > 0 and m2 % 2 == 0:
                m = math.isqrt(m2 // 2)
                if 2 * m * m == m2 and 0 < 2 * m < 3 * j:
                    s2 += (5 * j - 3 * m) // 2
            j += 2
        c3 = s1 + s2
        h3 = H12[D]
        assert h3 % 4 == 0          # 3 H(D) is an integer
        if (c3 - h3 // 4) % 2:
            bad1 += 1
        if legendre5(D) == 1:
            cnt2 += 1
            nh = 0
            k = 1
            while 4 * k * k < D:
                x2 = 20 * k * k - D
                if x2 > 0:
                    x = math.isqrt(x2)
                    if x * x == x2 and 0 < x < 4 * k:
                        nh += 5 * k - x
                k += 1
            assert h3 % 12 == 0         # H(D) integral when (D/5) = 1
            if s2 != 0 or nh % 2 or (s1 - (h3 // 12) - nh) % 2:
                bad2 += 1
    pr("  v247 Theorem 270 (1): 3 c_D(F10) = 3H(D) mod 2 for all %d values D = 3 mod 8, D <= %d: %d mismatches (3H((D-5j^2)/2) non-integral in %d cases)" % (
        cnt, Dmax, bad1, nonint))
    pr("  v247 Theorem 270 (2): for the %d values with (D/5) = 1: the Pell sum vanishes, nh5(D) is even and sum 3H((D-5j^2)/2) = H(D) + nh5(D) mod 2: %d failures   [%.0f s]" % (
        cnt2, bad2, time.time() - T0))


# ------------------------------------------------------------------ tenth-order series and Theorems 265, 269
def phi10_psi10(N):
    """phi10 = sum q^{n(n+1)/2}/(q;q^2)_{n+1}, psi10 = sum q^{(n+1)(n+2)/2}/(q;q^2)_{n+1}, exact to q^{N-1}"""
    ph = [0] * N; ps = [0] * N
    v = [1] + [0] * (N - 1)
    n = 0
    while n * (n + 1) // 2 < N:
        e = 2 * n + 1
        for i in range(e, N):                 # v /= (1 - q^{2n+1})
            v[i] += v[i - e]
        s = n * (n + 1) // 2
        for i in range(N - s):
            ph[i + s] += v[i]
        s2 = (n + 1) * (n + 2) // 2
        for i in range(N - s2):
            ps[i + s2] += v[i]
        n += 1
    return ph, ps


def mul(a, b, N):
    out = [0] * N
    for i, x in enumerate(a[:N]):
        if x:
            for j in range(min(len(b), N - i)):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def inv(a, N):
    out = [0] * N; out[0] = 1  # a[0] = 1
    for n in range(1, N):
        s = 0
        for k in range(1, n + 1):
            if a[k]:
                s += a[k] * out[n - k]
        out[n] = -s
    return out


def theta3(N, step=1):
    out = [0] * N; k = 0
    while step * k * k < N:
        out[step * k * k] += 1 if k == 0 else 2
        k += 1
    return out


def theta4(N):
    out = [0] * N; k = 0
    while k * k < N:
        out[k * k] += 1 if k == 0 else 2 * (-1) ** k
        k += 1
    return out


def psi_ser(N, step=1):
    out = [0] * N; j = 0
    while step * j * (j + 1) // 2 < N:
        out[step * j * (j + 1) // 2] += 1
        j += 1
    return out


def qprod5(N, a, b):
    """(q^a, q^b, q^5; q^5)_inf"""
    out = [1] + [0] * (N - 1)
    for e0 in (a, b, 5):
        e = e0
        while e < N:
            for i in range(N - 1, e - 1, -1):
                out[i] -= out[i - e]
            e += 5
    return out


MEVEN = 2000


def block_T265(K):
    N = max(8 * K + 8, 2 * MEVEN + 2)
    t = time.time()
    ph, ps = phi10_psi10(N)
    pr("  phi10, psi10 exact to q^%d [%.0f s]" % (N - 1, time.time() - t))
    th3 = theta3(K); th4 = theta4(K); th3_2 = theta3(K, 2)
    i4sq = inv(mul(th4, th4, K), K)
    ps1 = psi_ser(K); ps2 = psi_ser(K, 2); ps4 = psi_ser(K, 4)
    R1 = qprod5(K, 2, 3); R2 = qprod5(K, 1, 4)
    common = {
        "th3^2/th4^2": mul(mul(th3, th3, K), i4sq, K),
        "2 psi(q^2) th3/th4^2": [2 * x for x in mul(mul(ps2, th3, K), i4sq, K)],
        "4 psi(q^2)^2/th4^2": [4 * x for x in mul(mul(ps2, ps2, K), i4sq, K)],
        "2 psi(q) th3(q^2)/th4^2": [2 * x for x in mul(mul(ps1, th3_2, K), i4sq, K)],
        "4 psi(q) psi(q^4)/th4^2": [4 * x for x in mul(mul(ps1, ps4, K), i4sq, K)],
    }
    cases = [("Phi_0", ph, 0, "th3^2/th4^2", R1), ("Phi_2", ph, 2, "2 psi(q^2) th3/th4^2", R1), ("Phi_4", ph, 4, "4 psi(q^2)^2/th4^2", R1),
             ("Phi_1", ph, 1, "2 psi(q) th3(q^2)/th4^2", R1), ("Phi_5", ph, 5, "4 psi(q) psi(q^4)/th4^2", R1),
             ("Psi_2", ps, 2, "th3^2/th4^2", R2), ("Psi_4", ps, 4, "2 psi(q^2) th3/th4^2", R2), ("Psi_6", ps, 6, "4 psi(q^2)^2/th4^2", R2),
             ("Psi_3", ps, 3, "2 psi(q) th3(q^2)/th4^2", R2), ("Psi_7", ps, 7, "4 psi(q) psi(q^4)/th4^2", R2)]
    for name, f, r, key, R in cases:
        comp = [f[8 * k + r] for k in range(K)]
        rhs = mul(common[key], R, K)
        first = next((k for k in range(K) if comp[k] != rhs[k]), None)
        pr("  v245 Theorem 265: %s = (%s) * (q^a, q^b, q^5; q^5): %s (to q^%d; bound 54)" % (
            name, key, "agree" if first is None else "FIRST DIFFERENCE at k = %d" % first, K - 1))
    # the three genuine mock components must NOT be such products (control): Phi_3 against the same pattern
    comp = [ph[8 * k + 3] for k in range(K)]
    pr("  control: Phi_3 against th3^2/th4^2 * R1: first difference at k = %s" % next((k for k in range(K) if comp[k] != mul(common["th3^2/th4^2"], R1, K)[k]), None))
    return ph, ps


def chi10s(x):
    return 1 if x % 10 == 1 else (-1 if x % 10 == 9 else 0)


def chi10t(x):
    return 1 if x % 10 == 7 else (-1 if x % 10 == 3 else 0)


def block_T269(ph, ps, M):
    th4 = theta4(M)
    for name, f, sgn, chi in (("phi", ph, 1, chi10s), ("psi", ps, -1, chi10t)):
        ev = [f[2 * m] for m in range(M)]
        lhs = mul(th4, ev, M)
        rhs = [0] * M
        # x^2 - 10 y^2 = 10 m + sgn, x > 0, |10 y| < 3x  ->  x^2 - 10 y^2 > x^2 - 0.9 x^2 = 0.1 x^2, so x^2 < 10 (10 M + 1)
        xmax = math.isqrt(10 * (10 * M + 2)) + 2
        for x in range(1, xmax):
            c = chi(x)
            if not c:
                continue
            ymax = (3 * x - 1) // 10
            for y in range(-ymax, ymax + 1):
                val = x * x - 10 * y * y - sgn
                if val >= 0 and val % 10 == 0:
                    m = val // 10
                    if m < M:
                        rhs[m] += (-1) ** (y % 2) * c
        first = next((m for m in range(M) if lhs[m] != rhs[m]), None)
        pr("  v247 Theorem 269 (%s): theta4 %s10,even = the Q(sqrt10) sum: %s (to q^%d; bound 36)" % (name, name, "agree" if first is None else "FIRST DIFFERENCE at m = %d" % first, M - 1))


if __name__ == "__main__":
    pr("== 23e.1 the finite verifications ==")
    H12s = H12_table(3000)
    badH = [n for n in range(1, 3001) if H12s[n] != H12_forms(n)]
    pr("  12 H(n): PARI qfbhclassno against my own count of reduced forms for n <= 3000: %d differences; H(3) = %s, H(4) = %s, H(11) = %s, H(59) = %s" % (
        len(badH), Fraction(H12s[3], 12), Fraction(H12s[4], 12), Fraction(H12s[11], 12), Fraction(H12s[59], 12)))
    block_bounds()
    Dm = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    H12 = block_P330(Dm)
    block_P333(Dm, H12)
    block_T270(int(sys.argv[2]) if len(sys.argv) > 2 else 1000000)
    MEVEN = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
    ph, ps = block_T265(int(sys.argv[3]) if len(sys.argv) > 3 else 600)
    block_T269(ph, ps, MEVEN)
    pr("   [%.0f s]" % (time.time() - T0))
