"""Priority 1 (b): the Habiro test of v50 with my own exact saddle series (nahm10.py; own derivation, exact over number fields).
 a: figure-eight knot (validation), R0, R1, G(i), G(ir), the golden saddle(s) of O, Rogers-Ramanujan (control), to order K:
    primes in the denominators (in u = Q - 1) of f, f(h)f(-h), f(h)fbar(h), f(h)fbar(-h); fbar = conjugate saddle
 b: traces over all saddles and all primitive s of f(h)f(-h) for sum s^k q^{k^2}/(q;q)_k, N = 2, 3, 4, 6 (v50) and 5, 7, 8, 10, 12;
    the primes of the norm of 1 + 4s"""
import sys
import time
from fractions import Fraction as Fr
from nahm10 import *
import sympy as sp

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def conj(nf, f):
    """X -> -X on each coefficient (complex conjugation on Q(sqrt-3), Galois conjugation on Q(sqrt5))"""
    return [tuple(v * (-1) ** i for i, v in enumerate(c)) for c in f]


def fmt(c):
    return "(%s)" % " + ".join("%s%s" % (str(v), "" if i == 0 else "*X") for i, v in enumerate(c) if v) if any(c) else "0"


def part_a(K):
    F3 = NF([3, 0, 1])     # X = sqrt(-3)
    F5 = NF([-5, 0, 1])    # X = sqrt(5)
    h = Fr(1, 2)
    cases = [
        ("figure-eight, sum (-1)^k q^{k(k+1)/2}/(q;q)_k^2", F3, F3.el([h, h]), 1, h, 2),
        ("R0 = sum (-1)^k q^{k^2}/(q;q)_k", F3, F3.el([h, h]), 2, 0, 1),
        ("R1 = sum (-1)^k q^{k^2+k}/(q;q)_k", F3, F3.el([h, h]), 2, 1, 1),
        ("G(i) = sum i^m r^{m(m+1)/2}/(r^2;r^2)_m (base Q = r^2)", F3, F3.el([h, -h]), h, Fr(1, 4), 1),
        ("G(ir) = sum i^m r^{m(m+3)/2}/(r^2;r^2)_m", F3, F3.el([h, -h]), h, Fr(3, 4), 1),
        ("O = G(1), saddle (3 - sqrt5)/2 (base Q = q^2)", F5, F5.el([Fr(3, 2), -h]), h, Fr(1, 4), 1),
        ("O = G(1), saddle (3 + sqrt5)/2", F5, F5.el([Fr(3, 2), h]), h, Fr(1, 4), 1),
        ("control: sum q^{k^2}/(q;q)_k at (sqrt5 - 1)/2", F5, F5.el([-h, h]), 2, 0, 1),
    ]
    print("(a) saddle series to order %d in h, exact; primes in the denominators of the coordinates (basis 1, X; X = sqrt-3 or sqrt5)" % K)
    print("    of the coefficients in u = Q - 1, Q = e^{-h}. Saddle equation 1 - x = s x^A.")
    for name, nf, x0, A, B, lam in cases:
        # check the saddle equation is consistent with the chosen x0 (for A = 1/2: (1 - x)^2 = s^2 x)
        f = saddle_series(K, nf, x0, A, B, lam)
        fb = conj(nf, f)
        fu = to_u(nf, f)
        s1 = to_u(nf, sym(nf, f))
        fm = [nf.scal(Fr((-1) ** i), c) for i, c in enumerate(fb)]
        s2 = to_u(nf, ser_mul(nf, f, fb, K + 1))
        s3 = to_u(nf, ser_mul(nf, f, fm, K + 1))
        print("   %s: a1 = %s, a2 = %s %s" % (name, fmt(f[1]), fmt(f[2]), el()))
        print("      f: %s\n      f(h)f(-h): %s\n      f(h)fbar(h): %s\n      f(h)fbar(-h): %s" %
              (den_primes(nf, fu), den_primes(nf, s1), den_primes(nf, s2), den_primes(nf, s3)))
        print("      f(h)f(-h) = 1 + %s" % " + ".join("%s u^%d" % (fmt(s1[k]), k) for k in range(1, 7)))
        if "figure" in name:
            # remove the elementary factor e^{h/12}? report a1, a2 after dividing by e^{c h} with c = Re a1
            pass
        sys.stdout.flush()


def part_b(K):
    print("\n(b) traces of f(h)f(-h) for f_s = sum s^k q^{k^2}/(q;q)_k over all saddles and all primitive N-th roots s, to order %d" % K)
    print("    (the field Q(x), x a root of the norm of s x^2 + x - 1; Tr over Q(x) sums over all pairs (s, x)); controls Tr f, Tr f^2")
    X = sp.symbols("X")
    for N in (2, 3, 4, 6, 5, 8, 10, 12, 7):
        S = sp.symbols("S")
        cyc = sp.cyclotomic_poly(N, S)
        # s = (1 - x)/x^2: numerator of cyc((1 - X)/X^2) * X^(2 deg)
        deg = sp.degree(cyc, S)
        poly = sp.expand(sp.together(cyc.subs(S, (1 - X) / X ** 2) * X ** (2 * deg)))
        poly = sp.Poly(poly, X)
        lc = poly.LC()
        fac = sp.factor_list(poly)
        irr = len(fac[1]) == 1 and fac[1][0][1] == 1
        m = [Fr(int(c)) / Fr(int(lc)) for c in reversed(poly.all_coeffs())]
        nf = NF(m)
        x0 = nf.el([0, 1])
        f = saddle_series(K, nf, x0, 2, 0, 1)
        s1 = to_u(nf, sym(nf, f))
        tr = [nf.trace(c) for c in s1]
        trf = [nf.trace(c) for c in to_u(nf, f)]
        trf2 = [nf.trace(c) for c in to_u(nf, ser_mul(nf, f, f, K + 1))]
        pr = lambda L: sorted({p for v in L for p in primes_of(Fr(v).denominator)}, key=lambda t: t if isinstance(t, int) else 10 ** 30)
        # norm of 1 + 4s over Q(zeta_N)
        z = sp.exp(2 * sp.pi * sp.I / N)
        nrm = sp.Integer(1)
        for k in range(1, N + 1):
            if sp.gcd(k, N) == 1:
                nrm *= (1 + 4 * z ** k)
        nrm = sp.nsimplify(sp.expand(sp.N(nrm, 60)).as_real_imag()[0])
        print("   N = %2d: degree %d (irreducible: %s), discriminant of the field poly %s; Norm(1 + 4s) = %s = %s" %
              (N, nf.d, irr, sp.factorint(sp.discriminant(poly)), nrm, sp.factorint(int(nrm))))
        print("      Tr f(h)f(-h): %s;  controls Tr f: %s, Tr f^2: %s %s" % (pr(tr), pr(trf), pr(trf2), el()))
        print("      Tr f(h)f(-h) = %s + ..." % ", ".join(str(v) for v in tr[:6]))
        sys.stdout.flush()


def part_c():
    """the golden saddle of O to order 120 from sexact.py (S(w) = f(2w), base Q = q^2): primes in f and in f(h)f(-h), in u = Q - 1"""
    import pickle
    S = pickle.load(open("q1_exact.pkl", "rb"))
    F5 = NF([-5, 0, 1])
    f = [F5.el([a / 2 ** k, b / 2 ** k]) for k, (a, b) in enumerate(S)]
    fu = to_u(F5, f)
    s1 = to_u(F5, sym(F5, f))
    print("\n(c) the golden saddle of O to order %d (exact, sexact.py): primes in f: %s; in f(h)f(-h): %s %s" %
          (len(f) - 1, den_primes(F5, fu), den_primes(F5, s1), el()))


if __name__ == "__main__":
    if sys.argv[1] == "c":
        part_c()
        sys.exit()
    if sys.argv[1] == "a":
        part_a(int(sys.argv[2]) if len(sys.argv) > 2 else 50)
    else:
        part_b(int(sys.argv[2]) if len(sys.argv) > 2 else 16)
