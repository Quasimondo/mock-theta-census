"""Addendum v43: the odd-even partition function of Andrews and Jang,  O(q) = sum q^(m(m+1)/2)/(q^2;q^2)_m,  and its twists
   G(s; q) = sum s^m q^(m(m+1)/2)/(q^2;q^2)_m,  s a fourth root of unity   (O(q) = G(1; q),  O(-q) = Re (1+i) G(i; q) for real q).
   a: Proposition J (Theorem C of v12 at u_k = b/2 + k/(2b), x = i eps/pi, nome of the integral q^2 = e^(2 pi i x), p = e^(-pi i/x)):
        e^(pi i u_k^2/2) I(u_k)/c = G(i^k) - i p^(1 - k/2) ... :  the state integral by quadrature against the series, k = 0, 1, -1,
        with the size of the first correction term  p^(3/2 - k/2) |G(-i^k)/G(i^k)|/(1 - p^2)
   b: q = e^(-eps) -> 1 (series only, 140 digits):
        O(e^(-eps)) against Jang's Corollary 3.3, sqrt(2/sqrt 5) e^(pi^2/(20 eps));  the first correction
        G(i; e^(-eps)):  modulus against sqrt(2/sqrt 3),  phase against Cl2(pi/3)/(2 eps);  O(-e^(-eps)) against (2/3^(1/4)) cos(Cl2(pi/3)/(2 eps) + pi/4)
Usage: python3 j1_jang.py [a b]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v12"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, arg, clsin, cos
from common import Setup, I
parts = sys.argv[1:] or ["a", "b"]

def G(s, q):
    tot = mpc(0); term = mpc(1); m = 0
    while True:
        tot += term; m += 1
        term *= s*q**m/(1 - q**(2*m))
        if m > 20 and abs(term) < mpf(10)**(-mp.dps - 5): return tot

if "a" in parts:
    mp.dps = 20
    print("(a) Proposition J, 20 digits: the state integral (quadrature) against the series")
    for eps in (mpf(1)/2, mpf(1)/4, mpf(1)/8):
        qJ = exp(-eps); S = Setup(I*eps/pi); b = S.b; c = S.cconst(); p = S.p
        print(f"   eps = {nstr(eps, 4)}, p = {nstr(abs(p), 3)}:")
        for k in (0, 1, -1):
            u = b/2 + k/(2*b); g = G(I**k, qJ); lhs = exp(pi*I*u*u/2)*S.Iu(u)/c
            corr = abs(p)**(mpf(3 - k)/2)*abs(G(-I**k, qJ)/g)/(1 - abs(p)**2)
            print(f"      k = {k:2d}: G(i^k) = {nstr(g, 12)};  |formula/G - 1| = {nstr(abs(lhs/g - 1), 3)};  first correction term {nstr(corr, 3)}")
        sys.stdout.flush()

if "b" in parts:
    mp.dps = 140                                  # the terms of the series reach e^(pi^2/(20 eps)) = 10^55 at eps = 1/256 (60 digits were too few there; corrected in v45)
    Cl = clsin(2, pi/3); amp = sqrt(2/sqrt(3))
    print(f"(b) q = e^(-eps) -> 1, 140 digits;  Cl2(pi/3) = {nstr(Cl, 15)},  sqrt(2/sqrt 3) = {nstr(amp, 12)},  sqrt(5)/40 = {nstr(sqrt(5)/40, 8)}")
    for k in range(1, 9):
        eps = mpf(1)/2**k; q = exp(-eps); g1 = G(1, q); gi = G(I, q)
        r = g1/(sqrt(2/sqrt(5))*exp(pi**2/(20*eps)))
        Om = ((1 + I)*gi).real; pred = 2/mpf(3)**(mpf(1)/4)*cos(Cl/(2*eps) + pi/4)
        print(f"   eps = 1/{2**k:3d}:  O/Jang = {nstr(r.real, 10)}, (1 - O/Jang)/eps = {nstr((1 - r.real)/eps, 6)};  |G(i)| - sqrt(2/sqrt 3) = {nstr(abs(gi) - amp, 3)};"
              f"  [arg G(i) - Cl2/(2 eps)]/eps = {nstr(arg(gi*exp(-I*Cl/(2*eps)))/eps, 7)};  O(-q) = {nstr(Om, 8)}, cosine formula {nstr(pred, 8)}")
