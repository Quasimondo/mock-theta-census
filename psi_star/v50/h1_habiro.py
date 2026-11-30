"""Addendum v50: the sharp test of docs/related-arithmetic.md section 3.3.
   For a saddle series f(h) = 1 + a_1 h + a_2 h^2 + ... (coefficients in a number field, denominators growing factorially) the prediction is that
   the symmetrisation f(h) f(-h), written in u = q - 1 (q = e^(-h)), has coefficients that are integral away from finitely many primes.
   (a) validation: the figure-eight knot, sum_k (-1)^k q^(k(k+1)/2)/(q;q)_k^2 at x0 = e^(pi i/3): f(h) f(-h) = 1 - u^2/27 + ..., denominators powers of 3.
   (b) R_0, R_1: the Nahm sums of psi_1*, psi_0*, sum_k (-1)^k q^(k^2 + m k)/(q;q)_k, m = 0, 1, at x0 = e^(pi i/3).
   (c) G(i), G(ir): the sums of the sign twist at y = -q^(1/2) and of O(-q), sum_m i^m r^(m(m+1)/2 + m j)/(r^2;r^2)_m, j = 0, 1 (base Q = r^2), at x0 = e^(-pi i/3).
   (d) G(1) = O(q): the golden saddle x0 = (3 - sqrt 5)/2 and its Galois conjugate (3 + sqrt 5)/2.
   (e) control: the Rogers-Ramanujan sum (modular: f is an exponential).
   For each: the primes in the denominators of f, f(h)f(-h), f(h)f^conj(h), f(h)f^conj(-h) in u, to order M.
Usage: python3 h1_habiro.py [M]      (default 30)"""
import sys
from habiro_lib import *
M = int(sys.argv[1]) if len(sys.argv) > 1 else 30
prec = 6000; mp.dps = 1300; ctx.prec = prec; DIG = 1200
pi = acb.pi()
xp = mid((acb(0, 1)*pi/3).exp()); xm = mid((acb(0, -1)*pi/3).exp())
def run(name, A, B, es, factors, x0, d, conj_x0=None, show=0):
    a, res = saddle_series(A, B, es, factors, x0, M, prec)
    ac = saddle_series(A, B, es, factors, conj_x0, M, prec, False)[0] if conj_x0 is not None else None
    f = to_field(a, d, DIG, ac)
    print(f"{name}\n   a_1 = {f.al[1]} + ({f.be[1]}) sqrt({d});  a_2 = {f.al[2]} + ({f.be[2]}) sqrt({d});  denominator of a_{M}: {len(str(f.al[M].denominator))} digits")
    f.in_u().report("f in u")
    P = (f*f.flip()).in_u(); P.report("f(h) f(-h) in u")
    (f*f.conj()).in_u().report("f(h) f^conj(h) in u")
    (f*f.conj().flip()).in_u().report("f(h) f^conj(-h) in u")
    if show: print("   f(h) f(-h) in u, first coefficients:", ", ".join(f"{x}" + (f" + ({y}) sqrt({d})" if y else "") for x, y in list(zip(P.al, P.be))[:show]))
one = [(acb(1), Fr(1))]
print(f"order M = {M}")
run("(a) figure-eight knot: sum (-1)^k q^(k(k+1)/2)/(q;q)_k^2, x0 = e^(pi i/3)", Fr(1), Fr(1, 2), Fr(1, 2), one + one, xp, -3, show=7)
run("(b) R_0 = sum (-1)^k q^(k^2)/(q;q)_k, x0 = e^(pi i/3)", Fr(2), Fr(0), Fr(1, 2), one, xp, -3, show=6)
run("(b) R_1 = sum (-1)^k q^(k^2+k)/(q;q)_k, x0 = e^(pi i/3)", Fr(2), Fr(1), Fr(1, 2), one, xp, -3, show=6)
run("(c) G(i) = sum i^m r^(m(m+1)/2)/(r^2;r^2)_m, x0 = e^(-pi i/3)", Fr(1, 2), Fr(1, 4), Fr(1, 4), one, xm, -3, show=6)
run("(c) G(ir) = sum i^m r^(m(m+3)/2)/(r^2;r^2)_m, x0 = e^(-pi i/3)", Fr(1, 2), Fr(3, 4), Fr(1, 4), one, xm, -3, show=6)
s5 = arb(5).sqrt()
run("(d) G(1) = O(q) = sum q^(m(m+1)/2)/(q^2;q^2)_m, golden saddle x0 = (3 - sqrt 5)/2; conjugate = the second saddle", Fr(1, 2), Fr(1, 4), Fr(0), one, acb((3 - s5)/2), 5, conj_x0=acb((3 + s5)/2), show=5)
run("(e) control: Rogers-Ramanujan, sum q^(k^2)/(q;q)_k, x0 = (sqrt 5 - 1)/2", Fr(2), Fr(0), Fr(0), one, acb((s5 - 1)/2), 5, conj_x0=acb((-s5 - 1)/2))
