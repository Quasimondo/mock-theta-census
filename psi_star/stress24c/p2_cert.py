"""Round 24c, Priority 2: v246 Corollary 109, rebuilt. For each odd m, a prime p = 1 (mod m) of my own choice (the
smallest such prime above 10^6, then the next ones if needed), q in F_p of exact order m, eta = q^{(m+1)/2}, d = (m-1)/2.
T_m(x; q) from the recurrence of v234 Lemma P309: P_k = P_{k-1} + x q^{k-1} P_{k-2}, (T_{-1}, T_0) = (1, 0).
Q_m(u) = (eta/u) T_m(u/eta), Q*_m(u) = u^d Q_m(1/u). Certificate: deg gcd(Q_m, Q*_m) over F_p equals deg F_m
(F_m = u + 1 for m = 3, (u - eta)(u - eta^{-1}) for 5 | m, 1 otherwise), and the gcd equals F_m mod p."""
import sys, time
from flint import nmod_poly, nmod
from sympy import isprime, factorint

T0 = time.time()
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 501


def order_m_element(p, m):
    fac = list(factorint(m))
    g = 2
    while True:
        qv = pow(g, (p - 1) // m, p)
        if pow(qv, m, p) == 1 and all(pow(qv, m // l, p) != 1 for l in fac):
            return qv
        g += 1


def Qpoly(m, p, qv):
    x = nmod_poly([0, 1], p)
    Tm1, T = nmod_poly([1], p), nmod_poly([], p)      # T_{-1}, T_0
    for k in range(1, m + 1):
        T, Tm1 = T + x * pow(qv, k - 1, p) * Tm1, T
    eta = pow(qv, (m + 1) // 2, p)
    inv = pow(eta, p - 2, p)
    # Q(u) = (eta/u) T(u/eta): coefficients T = sum t_k x^k -> Q = sum eta t_k eta^{-k} u^{k-1}
    tc = [int(c) for c in T.coeffs()]
    assert tc[0] == 0, "T_m(0) != 0"
    qc = [(eta * tc[k] * pow(inv, k, p)) % p for k in range(1, len(tc))]
    return nmod_poly(qc, p), eta


def cert(m, p):
    qv = order_m_element(p, m)
    Q, eta = Qpoly(m, p, qv)
    d = (m - 1) // 2
    c = [int(v) for v in Q.coeffs()]
    ok_shape = Q.degree() == d and c[0] == 1 and c[-1] == 1
    Qs = nmod_poly(c[::-1], p)
    G = Q.gcd(Qs)
    if m == 3:
        F = nmod_poly([1, 1], p)
    elif m % 5 == 0:
        F = nmod_poly([1, (-(eta + pow(eta, p - 2, p))) % p, 1], p)
    else:
        F = nmod_poly([1], p)
    return ok_shape, G.degree(), F.degree(), G == F, qv


results = []; bad_primes = []; shape_fail = []
nfrac = 0
for m in range(3, MMAX + 1, 2):
    p = ((10 ** 6) // m + 1) * m + 1
    tries = 0
    while True:
        while not isprime(p):
            p += m
        ok_shape, dg, df, eqF, qv = cert(m, p)
        if not ok_shape:
            shape_fail.append((m, p))
        if dg == df and eqF:
            results.append((m, p, dg))
            break
        bad_primes.append((m, p, dg))
        tries += 1
        p += m
        if tries > 5:
            results.append((m, None, dg)); break
    from sympy import totient
    nfrac += int(totient(m))
fails = [r for r in results if r[1] is None]
print("== 24c.2 Corollary 109 (v246), rebuilt over F_p with my own primes (the smallest p = 1 mod m above 10^6) ==")
print("  odd m = 3 ... %d: %d orders, %d primitive fractions; certified: %d; not certified: %s" % (MMAX, len(results), nfrac, len(results) - len(fails), fails[:5]))
print("  Q_m monic of degree d with Q_m(0) = 1 at every prime used: %s" % (not shape_fail))
print("  primes that did not certify (deg gcd > deg F_m: the prime divides the resultant), retried with the next prime: %s" % (bad_primes if bad_primes else "none"))
print("  the gcd equals F_m mod p exactly (u + 1 at m = 3, (u - eta)(u - eta^{-1}) at 5 | m) at every certifying prime")
print("  examples: " + ", ".join("m = %d: p = %d, deg gcd = %d" % r for r in results if r[0] in (3, 5, 25, 29, 105, 225, 375, 501, 999)) )
print("  [%.0f s]" % (time.time() - T0))
# control: the two accidental primes named in v246 must fail the certificate (they divide the resultant)
for m, p in ((29, 59), (511, 6133)):
    ok_shape, dg, df, eqF, qv = cert(m, p)
    print("  control: m = %d at p = %d (named in v246 as dividing the resultant): deg gcd = %d against deg F_m = %d -> %s" % (m, p, dg, df, "fails, as it must" if dg > df else "CERTIFIES (unexpected)"))
print("  why F_p suffices: Q~ = Q/F_m and Q~* are monic in Z[zeta][u]; reduction zeta -> q (Phi_m irreducible, q of exact order m) commutes with")
print("  the resultant of monic polynomials; deg gcd_Fp(Q, Q*) = deg F_m gives gcd_Fp(Q~, Q~*) = 1, so phi(Res(Q~, Q~*)) != 0, so Res != 0 in Z[zeta],")
print("  hence != 0 under every embedding (all primitive zeta at once)")
