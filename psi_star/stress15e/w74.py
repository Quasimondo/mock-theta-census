"""Round 15e, block 2: Theorem 69 (b) of v74 (proved in v130): W(-e^{-eps}) ~ C0 e^{pi^2/(20 eps)} sum b_k eps^k.

Own code. W = s0 + (-R;R^2)_inf m(-R) at R = -e^{-eps} (definitions quoted in v71 §0: s0(R) = -sum_n eps_n R^{-n(n+1)/2}
sum_{m>n} R^{m^2}/(R^2;R^2)_m, signs (+,+,-,-), m(q) = [1 + 4 sum_{n>=1} q^{n(n+1)/2}/(1+q^n)]/(4(-q;q)^2(q;q))).
b_1, b_2, b_3 closed forms of v74, b_4 the closed form of round 12b, b_5 = -0.084343 (v74, 6 digits).
Test: r_K(eps) = (T(eps) - sum_{k<K} b_k eps^k)/eps^K -> b_K for K = 1..5 (T = W/(C0 e^{pi^2/(20 eps)})), mpmath 60 digits."""
import mpmath as mp
mp.mp.dps = 60
s5 = mp.sqrt(5)
phi = (s5 - 1) / 2
C0 = mp.sqrt(2) * phi / mp.mpf(5) ** (mp.mpf(1) / 4)
b = [mp.mpf(1), mp.mpf(3) / 5 - 17 * s5 / 40, mp.mpf(12389) / 3200 - 67 * s5 / 40,
     mp.mpf(468999) / 16000 - 5046773 * s5 / 384000, (19305935321 - 8631978080 * s5) / 61440000, mp.mpf("-0.084343")]

def s0(R):
    R2 = R * R
    # tails T_n = sum_{m>n} R^{m^2}/(R^2;R^2)_m
    terms = []
    p = mp.mpf(1)
    m = 0
    while True:
        if m:
            p *= 1 - R2 ** m
        t = R ** (m * m) / p
        terms.append(t)
        if m > 20 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 20):
            break
        m += 1
    tot = sum(terms)
    sgn = [1, 1, -1, -1]
    s = mp.mpf(0)
    part = mp.mpf(0)
    for n in range(len(terms) - 1):
        part += terms[n]
        tail = tot - part
        s += sgn[n % 4] * R ** (-(n * (n + 1) // 2)) * tail
    return -s

def qpi(a, q):
    r = mp.mpf(1); t = mp.mpf(a)
    while abs(t) > mp.mpf(10) ** (-mp.mp.dps - 10):
        r *= 1 - t
        t *= q
    return r

def mfun(q):
    s = 1 + 4 * mp.nsum(lambda n: q ** (n * (n + 1) / 2) / (1 + q ** n), [1, mp.inf])
    return s / (4 * qpi(-q, q) ** 2 * qpi(q, q))

def W(eps):
    R = -mp.exp(-eps)
    return s0(R) + qpi(-R, R * R) * mfun(-R)

print("== 15e.2 Theorem 69 (b): residues r_K(eps) against b_K ==")
print("  b_0..b_5 =", [mp.nstr(x, 8) for x in b])
rows = []
for eps in (mp.mpf("0.2"), mp.mpf("0.1"), mp.mpf("0.05"), mp.mpf("0.025"), mp.mpf("0.0125")):
    T = W(eps) / (C0 * mp.exp(mp.pi ** 2 / (20 * eps)))
    rs = []
    for K in range(1, 6):
        r = (T - sum(b[k] * eps ** k for k in range(K))) / eps ** K
        rs.append(r)
    rows.append(rs)
    print(f"  eps = {mp.nstr(eps, 3)}: r_1..r_5 = " + ", ".join(mp.nstr(x, 7) for x in rs))
ok = True
for K in range(1, 6):
    d = [abs(rows[i][K - 1] - b[K]) for i in range(5)]
    print(f"  K={K}: |r_K - b_K| = " + ", ".join(mp.nstr(x, 3) for x in d))
    ok &= d[-1] < d[0] and d[-1] < 0.05 * max(abs(b[K]), 0.1) * 10
print("15e.2 results:", ok)
