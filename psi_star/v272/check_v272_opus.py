"""Independent check of addendum v272 (Claude Opus 5.5, 23 Dec 2026). Own code; nothing from weak_criterion.py.

R_r is computed here exactly, by a route different from v272/v273: for primes q = 1 (mod r) the values
sigma_m(R_r) mod q are determinants of Sylvester matrices over F_q (rho -> omega^m, omega of order r in F_q),
and the integers Tr(R_r rho^-i), N_r are put together by the Chinese remainder theorem, with enough primes for a
Hadamard bound. For the 14 pairs the reductions modulo the primes above l are computed in F_{l^k} directly.

  1  N_5, N_7, N_9 as stated; for r = 11, 13, 15 the exponents of the primes below 10^7 in N_r and the digits
     of the cofactor; |N_r|^(1/phi(r)); so Corollary 139 (a) (no odd l not dividing r with l^phi(r) | N_r).
  2  The table of the 14 pairs: the number of orbits (irreducible factors of Phi_r mod l), and in how many of
     them R_r reduces to 0, i.e. A_r, B_r have a common root ((b) of Theorem 303), with (c) as a cross-check
     (gcd of the reductions of A_r, B_r over F_{l^k}).
  3  Theorem 303, its algebra checked on the data: R_r in the prime above l <=> gcd(A~, B~) nontrivial, on all
     14 pairs and on 200 random pairs (r <= 31, l < 400, l not dividing r).
"""
import sys, math, random
from math import gcd
import flint
from sympy import primerange, isprime, totient, factorint
from sympy import Poly, symbols, cyclotomic_poly
X = symbols('X')

def sylvester(a, b):
    """a, b: coefficient lists, lowest first; returns Sylvester matrix rows (highest first)."""
    da, db = len(a) - 1, len(b) - 1
    N = da + db
    rows = []
    A = a[::-1]; B = b[::-1]
    for i in range(db):
        rows.append([0] * i + A + [0] * (N - da - 1 - i))
    for i in range(da):
        rows.append([0] * i + B + [0] * (N - db - 1 - i))
    return rows

def sigma_mod_q(r, q, omega):
    """{m: sigma_m(R_r) mod q} for m prime to r."""
    d = (r - 1) // 2
    out = {}
    for m in range(1, r):
        if gcd(m, r) != 1:
            continue
        rho = pow(omega, m, q); rhoi = pow(rho, q - 2, q)
        def cs(z):
            res = []; poch = 1
            for n in range(d + 1):
                if n > 0:
                    poch = poch * (1 - pow(z, 2 * n - 1, q)) % q
                c = pow(z, n * (n + 1), q) * poch % q
                res.append((-c) % q if n % 2 else c)
            return res
        a = cs(rho)                     # A_r(T) = sum c_n(rho) T^n
        b = cs(rhoi)[::-1]              # B_r(T) = sum c_n(rho^-1) T^{d-n}
        M = flint.nmod_mat(sylvester(a, b), q)
        out[m] = int(M.det())
    return out

def primitive_root_of_order(r, q):
    g = 2
    while True:
        w = pow(g, (q - 1) // r, q)
        if all(pow(w, r // p, q) != 1 for p in factorint(r)):
            return w
        g += 1

def exact_data(r):
    """Exact traces t_i = Tr(R_r rho^-i), 0 <= i < r, and N_r, by CRT."""
    d = (r - 1) // 2
    phi = int(totient(r))
    rowbound = math.log2(sum(4 ** n for n in range(d + 1))) / 2
    bits_sigma = 2 * d * rowbound            # Hadamard
    bits_t = bits_sigma + math.log2(phi) + 2
    bits_N = phi * bits_sigma + 2
    need = max(bits_t, bits_N) + 10
    mods = []; residues_t = []; residues_N = []
    q = (2 ** 62 // r) * r + 1
    total = 0.0
    while total < need:
        q -= r
        if not isprime(q):
            continue
        w = primitive_root_of_order(r, q)
        s = sigma_mod_q(r, q, w)
        t = [sum(v * pow(w, (-m * i) % r, q) for m, v in s.items()) % q for i in range(r)]
        Nm = 1
        for v in s.values():
            Nm = Nm * v % q
        mods.append(q); residues_t.append(t); residues_N.append(Nm)
        total += math.log2(q)
    M = 1
    for q in mods:
        M *= q
    def crt(res):
        x = 0
        for q, a in zip(mods, res):
            Mi = M // q
            x += a * Mi * pow(Mi, -1, q)
        x %= M
        return x - M if x > M // 2 else x
    t = [crt([res[i] for res in residues_t]) for i in range(r)]
    N = crt(residues_N)
    return t, N

if __name__ == "__main__":
    fails = 0
    def report(name, ok, extra=""):
        global fails
        print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
        fails += (not ok)
    # 1
    Ns = {}
    for r in (5, 7, 9, 11, 13, 15):
        t, N = exact_data(r)
        Ns[r] = N
    report("1 N_5 = 29^2", abs(Ns[5]) == 29 ** 2, str(Ns[5]))
    report("1 N_7 = 2^6 * 338687^2", abs(Ns[7]) == 2 ** 6 * 338687 ** 2, str(Ns[7]))
    report("1 N_9 = 512009^2 * 939349^2", abs(Ns[9]) == 512009 ** 2 * 939349 ** 2, str(Ns[9]))
    sieve = list(primerange(2, 10 ** 7))
    ok1 = True; info = []
    for r in (11, 13, 15):
        n = abs(Ns[r]); exps = {}
        for p in sieve:
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p; e += 1
                exps[p] = e
        phi = int(totient(r))
        maxe = max([e for p, e in exps.items() if p % 2 and r % p], default=0)
        need_digits = 7 * phi
        info.append(f"r={r}: small primes {exps}, max odd exponent {maxe}, cofactor {len(str(n))} digits (needs >= {need_digits})")
        ok1 &= maxe < phi and len(str(n)) < need_digits + 1
    for x in info:
        print("     " + x)
    report("1 r = 11, 13, 15: no l^phi(r) | N_r with l odd, l not dividing r (exponents, cofactor digits)", ok1)
    sizes = {r: abs(Ns[r]) ** (1 / int(totient(r))) for r in Ns}
    print("     |N_r|^(1/phi(r)):", {r: f"{v:.3g}" for r, v in sizes.items()})
    stated = {5: 5.4, 7: 139, 9: 7.8e3, 11: 3.5e5, 13: 5.8e6, 15: 1.0e9}
    report("1 |N_r|^(1/phi(r)) = 5.4, 139, 7.8e3, 3.5e5, 5.8e6, 1.0e9 (to 2 digits)",
           all(abs(sizes[r] / v - 1) < 0.02 for r, v in stated.items()))

    # 2 the 14 pairs
    pairs = {(5, 29): (2, 1), (15, 419): (4, 1), (21, 41): (6, 1), (21, 167): (6, 1), (21, 211): (12, 2), (23, 47): (22, 2),
             (25, 349): (10, 1), (27, 53): (9, 1), (27, 109): (18, 2), (27, 271): (18, 2), (41, 163): (20, 1),
             (49, 197): (42, 2), (57, 7): (12, 2), (69, 137): (22, 1)}
    def orbit_data(r, l):
        """number of irreducible factors of Phi_r mod l, and how many of them give R_r = 0 resp. a common root."""
        d = (r - 1) // 2
        P = flint.nmod_poly([int(c) for c in Poly(cyclotomic_poly(r, X), X).all_coeffs()[::-1]], l)
        fac = P.factor()[1]
        k = fac[0][0].degree()
        F = flint.fq_default_ctx(l, k)
        Pk = flint.fq_default_poly_ctx(F)
        zero_res = 0; common = 0
        for f, e in fac:
            fk = Pk([F(int(c)) for c in f.coeffs()])
            roots = fk.roots()
            z = roots[0][0]
            zi = z ** -1
            def cs(w):
                res = []; poch = F(1)
                for n in range(d + 1):
                    if n > 0:
                        poch = poch * (F(1) - w ** (2 * n - 1))
                    c = w ** (n * (n + 1)) * poch
                    res.append(-c if n % 2 else c)
                return res
            a = cs(z); b = cs(zi)[::-1]
            # determinant over F by Gaussian elimination
            M = [[F(x) if isinstance(x, int) else x for x in row] for row in sylvester(a, b)]
            n_ = len(M); det = F(1)
            for col in range(n_):
                piv = next((i for i in range(col, n_) if M[i][col] != 0), None)
                if piv is None:
                    det = F(0); break
                if piv != col:
                    M[col], M[piv] = M[piv], M[col]; det = -det
                det = det * M[col][col]
                inv = M[col][col] ** -1
                for i in range(col + 1, n_):
                    if M[i][col] != 0:
                        fct = M[i][col] * inv
                        M[i] = [M[i][j] - fct * M[col][j] for j in range(n_)]
            zero_res += (det == 0)
            g = Pk(a).gcd(Pk(b))
            common += (g.degree() > 0)
        return len(fac), zero_res, common
    ok2 = True; ok3 = True
    for (r, l), (orb, bad) in pairs.items():
        o, z, c = orbit_data(r, l)
        ok2 &= (o, z) == (orb, bad)
        ok3 &= z == c
        if (o, z) != (orb, bad):
            print("     mismatch", (r, l), (o, z), "text", (orb, bad))
    report("2 the table of the 14 pairs (orbits; orbits with R_r = 0 modulo the prime)", ok2)
    random.seed(1)
    for _ in range(200):
        r = random.choice([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31])
        l = random.choice([p for p in primerange(3, 400) if r % p])
        o, z, c = orbit_data(r, l)
        ok3 &= z == c
    report("3 (b) <=> (c) of Theorem 303 on the 14 pairs and 200 random pairs (Res = 0 mod prime <=> common root)", ok3)
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    sys.exit(fails)
