"""Round 23d, Priority 2: Theorem 303 / Lemma P369 (v272, v273) and Theorem 293 (v261) on 500 pairs (r, l), three ways.

For odd r <= 45 and a prime l not dividing r:
 (1) traces: l | g_r = gcd_i Tr(R_r rho^{-i})  (g_r and the traces exactly, from p1.py);
 (2) reduction: R_r = sum_i c_i rho^i in the power basis (exact rational solve of Tr(R rho^{-j}) = sum_i c_i Tr(rho^{i-j}),
     j < phi(r), with Tr(rho^m) the Ramanujan sum); then R_r(x) mod (l, f) for every irreducible factor f of Phi_r mod l;
 (3) gcd: A_r and B_r over F_{l^k} = F_l[x]/(f) (python-flint fq_default) at the root x of each f; a common root means
     the prime (l, f(rho)) divides R_r.
 l | R_r in Z[rho] iff R_r lies in every prime above l: (2) and (3) must give "all factors", (1) must give l | g_r.
 Theorem 293: if l does not divide N_r = Norm(R_r) (= Res(Phi_r, R_r(x)) up to sign) then l does not divide R_r.
Pairs: all pairs with l a prime factor < 10^4 of N_r (22 of them) (where some, but by
Theorem 304 not all, primes above l may divide R_r), plus l = 2 for r = 3, 7 (the known positives),
and random pairs (fixed seed 23, l < 10^4 prime) up to 500 in all.
"""
import sys, time, math, random
from fractions import Fraction
import flint
from flint import fmpz_poly, nmod_poly, fmpq_mat, fmpz
import p1

T0 = time.time()


def pr(s):
    print(s, flush=True)


def mobius(n):
    res = 1; p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            res = -res
        p += 1
    return -res if n > 1 else res


def ramanujan(r, m):
    """Tr_{Q(rho)/Q}(rho^m) = sum_{d | gcd(m, r)} d mu(r/d)"""
    g = math.gcd(m % r, r) if m % r else r
    return sum(d * mobius(r // d) for d in range(1, g + 1) if g % d == 0)


def power_basis(r, traces):
    phi = sum(1 for k in range(1, r) if math.gcd(k, r) == 1)
    M = fmpq_mat(phi, phi, [ramanujan(r, i - j) for j in range(phi) for i in range(phi)])
    t = fmpq_mat(phi, 1, [traces[j] for j in range(phi)])
    c = M.solve(t)
    coeffs = [c[i, 0] for i in range(phi)]
    assert all(x.q == 1 for x in coeffs), "R_r not integral in the power basis?"
    coeffs = [int(x.p) for x in coeffs]
    # verify all r traces from the coefficients
    for j in range(r):
        assert sum(coeffs[i] * ramanujan(r, i - j) for i in range(phi)) == traces[j]
    return coeffs


def irreducible_factors_mod(r, l):
    Phi = fmpz_poly.cyclotomic(r)
    f = nmod_poly([int(c) % l for c in Phi.coeffs()], l)
    return [g for g, e in f.factor()[1]]


def method2(coeffs, r, l):
    Rx = nmod_poly([c % l for c in coeffs], l)
    return [(Rx % f).is_zero() for f in irreducible_factors_mod(r, l)]


def method3(r, l):
    out = []
    d = (r - 1) // 2
    for f in irreducible_factors_mod(r, l):
        R = flint.fmpz_mod_poly_ctx(l)
        m = R([int(c) for c in f.coeffs()])
        if f.degree() == 1:
            # F_l itself: rho = the root of f
            rho = (-int(f.coeffs()[0])) * pow(int(f.coeffs()[1]), -1, l) % l
            a = p1.coeffs(rho, d, l); b = p1.coeffs(pow(rho, l - 2, l), d, l)
            A = nmod_poly(a, l); B = nmod_poly(b[::-1], l)
            out.append(A.gcd(B).degree() > 0)
            continue
        ctx = flint.fq_default_ctx(modulus=m)
        P = flint.fq_default_poly_ctx(ctx)
        rho = ctx.gen(); rinv = rho ** -1

        def cf(x):
            res = [ctx.one()]; poch = ctx.one()
            for n in range(1, d + 1):
                poch = poch * (1 - x ** (2 * n - 1))
                res.append((-1) ** n * x ** (n * (n + 1)) * poch)
            return res
        A = P(cf(rho)); B = P(cf(rinv)[::-1])
        out.append(A.gcd(B).degree() > 0)
    return out


def primes_below(n):
    s = [True] * n; s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(n) if s[i]]


def main():
    pr("== 23d.2 Theorem 303 / Lemma P369 / Theorem 293 on 500 pairs (r, l), three ways ==")
    data = {}
    for r in range(3, 46, 2):
        g, vals, phi, nq, bits = p1.g_r(r)
        coeffs = power_basis(r, vals)
        Phi = fmpz_poly.cyclotomic(r)
        N = int(abs(Phi.resultant(fmpz_poly(coeffs))))
        data[r] = (g, vals, coeffs, N)
    pr("  R_r in the power basis recovered exactly from the traces for r = 3..45 (all r traces re-checked)   [%.0f s]" % (time.time() - T0))
    PR = primes_below(10000)
    rng = random.Random(23)
    cands = []
    for r, (g, vals, coeffs, N) in data.items():
        for l in PR:
            if N % l == 0 and r % l:
                cands.append((r, l))
    rng.shuffle(cands)
    pairs = [(r, l, "l | N_r") for r, l in cands[:250]] + [(3, 2, "known"), (7, 2, "known")]
    nrand = 500 - len(pairs)
    while len(pairs) < 500:
        r = rng.choice(range(3, 46, 2)); l = rng.choice(PR)
        if r % l:
            pairs.append((r, l, "random"))
    agree = 0; disagree = []; partial = 0; full = 0; t293_used = 0; t293_bad = 0
    for r, l, kind in pairs:
        g, vals, coeffs, N = data[r]
        m1 = (g % l == 0)
        m2 = method2(coeffs, r, l)
        m3 = method3(r, l)
        div2 = all(m2); div3 = all(m3)
        if m2 != m3 or div2 != m1:
            disagree.append((r, l, m1, m2, m3))
        else:
            agree += 1
        if any(m2) and not all(m2):
            partial += 1
        if all(m2):
            full += 1
        if N % l:
            t293_used += 1
            if m1:
                t293_bad += 1
    pr("  %d pairs (%d random, %d with l | N_r, 2 known): the three methods agree on %d; disagreements: %s" % (
        len(pairs), nrand, min(250, len(cands)), agree, disagree if disagree else "none"))
    pr("  l | R_r (all primes above l contain R_r): %d pairs, namely %s" % (full, sorted(set((r, l) for r, l, k in pairs if all(method2(data[r][2], r, l))))))
    pr("  some but not all primes above l contain R_r: %d pairs (these are the cases Theorem 303 needs beyond Theorem 293)" % partial)
    pr("  Theorem 293 (l not dividing N_r => l not dividing R_r) applies to %d pairs; contradicted in %d" % (t293_used, t293_bad))
    pr("  the 2-part of g_r for r <= 45: %s   [%.0f s]" % ({r: (data[r][0] & -data[r][0]).bit_length() - 1 for r in data if data[r][0] % 2 == 0}, time.time() - T0))


if __name__ == "__main__":
    main()
