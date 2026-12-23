"""Independent check of addendum v273 (Claude Opus 5.5, 23 Dec 2026). Own code; nothing from content.py.

The traces t_i = Tr(R_r rho^-i) are computed exactly by a route different from v273 (which uses ball arithmetic
over C): modulo primes q = 1 (mod r), the values sigma_m(R_r) are Sylvester determinants over F_q, the traces are
finite Fourier sums there, and the integers come from the Chinese remainder theorem with a Hadamard bound
(the helper is in ../v272/check_v272_opus.py, also mine).

  1  Theorem 304: g_r = gcd(t_0, ..., t_{r-1}) for every odd 3 <= r <= 99, against the table; the odd primes of
     g_r divide r.
  2  R_r lies in the real subfield: t_i = t_{-i} for every odd r <= 99; R_5 = -1 + 6(rho + rho^-1).
  3  Lemma P369 on random elements x of Z[rho] (r <= 21, l prime to r): l | x <=> l | Tr(x rho^-i) for all i.
  4  Corollary 140, the coverage: every odd h = l1^a l2^b < 10^4 is covered; 2431 is not; the smallest odd
     h > 9999 covered by neither Corollary 140 nor Corollary 125 (4) is 10005 = 3*5*23*29 (the text had
     10403 = 101*103, which is the smallest with at most two prime factors; corrected in v273).
  5  The sizes: log10 max_m |sigma_m(R_r)| at r = 5, 15, 25, 49, 75, 99 (floating point, slogdet).
  6  The heuristic sum of v273 section 3 (corrected there: the second largest term) (sum over odd r >= 101 and odd primes l not dividing r of l^(-phi(r)/2)).
"""
import sys, os, math, random, importlib.util
from math import gcd
from functools import reduce
import numpy as np
from sympy import totient, factorint, primerange, isprime
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("c272", os.path.join(here, "..", "v272", "check_v272_opus.py"))
c272 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c272)

def traces(r):
    """exact t_i by CRT (traces only; no norm)."""
    d = (r - 1) // 2
    phi = int(totient(r))
    rowbound = math.log2(sum(4 ** n for n in range(d + 1))) / 2
    need = 2 * d * rowbound + math.log2(phi) + 12
    mods, res = [], []
    q = (2 ** 62 // r) * r + 1; tot = 0.0
    while tot < need:
        q -= r
        if not isprime(q):
            continue
        w = c272.primitive_root_of_order(r, q)
        s = c272.sigma_mod_q(r, q, w)
        res.append([sum(v * pow(w, (-m * i) % r, q) for m, v in s.items()) % q for i in range(r)])
        mods.append(q); tot += math.log2(q)
    M = reduce(lambda a, b: a * b, mods)
    out = []
    for i in range(r):
        x = 0
        for qq, rr in zip(mods, res):
            Mi = M // qq
            x += rr[i] * Mi * pow(Mi, -1, qq)
        x %= M
        out.append(x - M if x > M // 2 else x)
    return out

def tr_of_poly(coeffs, r):
    """Tr of sum_j a_j rho^j (rho of order r) and its products with rho^-i: Tr(rho^k) = Ramanujan sum c_r(k)."""
    def ram(k):
        return sum(math.cos(2 * math.pi * m * k / r) for m in range(1, r) if gcd(m, r) == 1)
    rs = [round(ram(k)) for k in range(r)]
    return [sum(a * rs[(j - i) % r] for j, a in enumerate(coeffs)) for i in range(r)]

if __name__ == "__main__":
    fails = 0
    def report(name, ok, extra=""):
        global fails
        print(("ok   " if ok else "FAIL ") + name + (f"  [{extra}]" if extra else ""))
        fails += (not ok)
    table = {3: 2, 7: 2, 9: 3, 27: 9, 45: 3, 63: 3, 81: 27, 99: 3, 25: 5, 75: 5, 49: 7}
    ok1 = ok2 = True; T = {}
    for r in range(3, 100, 2):
        t = traces(r); T[r] = t
        g = reduce(gcd, t)
        want = table.get(r, 1)
        bad = [p for p in factorint(g) if p % 2 and r % p]
        ok1 &= (g == want) and not bad
        ok2 &= all(t[i] == t[(-i) % r] for i in range(r))
        if g != want or bad:
            print("     r =", r, "g_r =", g, "text", want, "odd primes prime to r:", bad)
    report("1 Theorem 304: g_r for every odd 3 <= r <= 99 as in the table; no odd prime of g_r prime to r", ok1)
    t5 = tr_of_poly([-1, 6, 0, 0, 6], 5)
    report("2 R_r in the real subfield (t_i = t_-i), r <= 99; R_5 = -1 + 6(rho + rho^-1) up to sign",
           ok2 and (T[5] == t5 or T[5] == [-x for x in t5]), f"t(R_5) = {T[5]}")
    # 3 Lemma P369
    random.seed(7); ok3 = True; n3 = 0
    for _ in range(300):
        r = random.choice([3, 5, 7, 9, 11, 13, 15, 21])
        l = random.choice([p for p in primerange(3, 60) if r % p])
        y = [random.randint(-50, 50) for _ in range(r)]
        if random.random() < 0.5:
            x = [l * a for a in y]
        else:
            x = list(y)
        # is x divisible by l in Z[rho]? decide by reducing to the power basis 1..rho^(phi-1) modulo Phi_r
        from sympy import Poly, symbols, cyclotomic_poly
        X_ = symbols('X')
        red = Poly(sum(a * X_ ** j for j, a in enumerate(x)), X_).rem(Poly(cyclotomic_poly(r, X_), X_))
        div = all(int(c) % l == 0 for c in red.all_coeffs())
        trs = tr_of_poly(x, r)
        ok3 &= div == all(v % l == 0 for v in trs); n3 += 1
    report(f"3 Lemma P369 on {n3} random elements", ok3)
    # 4 coverage
    def covered140(h):
        return any(h // (p ** e) <= 99 for p, e in factorint(h).items())
    ok4 = True
    for h in range(3, 10000, 2):
        f = factorint(h)
        if len(f) == 2:
            ok4 &= covered140(h)
    ok4 &= not covered140(2431)
    first = next(h for h in range(10001, 10 ** 6, 2) if not covered140(h))
    first2 = next(h for h in range(10001, 10 ** 6, 2) if not covered140(h) and len(factorint(h)) <= 2)
    report("4 Corollary 140: all odd h = l1^a l2^b < 10^4 covered; 2431 not; first uncovered odd h > 9999 is 10005, with <= 2 primes 10403",
           ok4 and first == 10005 and first2 == 10403, f"first = {first}, first with <= 2 primes = {first2}")
    # 5 sizes
    def logmax(r):
        d = (r - 1) // 2; best = -1e9
        for m in range(1, r):
            if gcd(m, r) != 1:
                continue
            def cs(z):
                res = []; poch = 1
                for n in range(d + 1):
                    if n > 0:
                        poch *= (1 - z ** (2 * n - 1))
                    c = z ** (n * (n + 1)) * poch
                    res.append(-c if n % 2 else c)
                return res
            rho = np.exp(2j * np.pi * m / r)
            M = np.array(c272.sylvester(cs(rho), cs(1 / rho)[::-1]), dtype=complex)
            sgn, ld = np.linalg.slogdet(M)
            best = max(best, ld / math.log(10))
        return best
    stated = {5: 1.0, 15: 12.1, 25: 30.1, 49: 99.8, 75: 218.8, 99: 364.8}
    got = {r: round(logmax(r), 1) for r in stated}
    report("5 log10 of the largest |sigma(R_r)|", all(abs(got[r] - v) <= 0.15 for r, v in stated.items()), str(got))
    # 6 heuristic sum
    S = 0.0; top = []
    for r in range(101, 4001, 2):
        ph = int(totient(r))
        for l in primerange(3, 2000):
            if r % l == 0:
                continue
            term = l ** (-ph / 2)
            S += term; top.append((term, r, l))
            if term < 1e-60:
                break
    top.sort(reverse=True)
    report("6 heuristic sum below 1e-20; largest terms 3^-44 (r = 115), 3^-48 (r = 119), 3^-50 (r = 101, 125) (as corrected)",
           S < 1e-20 and [(t[1], t[2]) for t in top[:2]] == [(115, 3), (119, 3)] and {(t[1], t[2]) for t in top[2:4]} == {(101, 3), (125, 3)},
           f"sum = {S:.2e}, top = {[(r, l) for _, r, l in top[:4]]}")
    print("ALL PASS" if fails == 0 else f"FAILURES: {fails}")
    sys.exit(fails)
