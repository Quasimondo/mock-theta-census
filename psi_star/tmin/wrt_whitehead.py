# T3 of docs/related-tmin.md: Witten-Reshetikhin-Turaev invariants of the closed hyperbolic manifold Vol3 = m007(3,1),
# the (-6, -3/2) surgery on the Whitehead link (the manifold that Gang-Tachikawa-Yonekura attach to U(1)_{-3/2} + one chiral),
# and a comparison with values of the z-family at roots of unity.
#   I_A(M) = <L(Omega,...,Omega)> / (<U_+(Omega)>^{b_+} <U_-(Omega)>^{b_-}),  Omega = sum_{n=0}^{r-2} Delta_n S_n   (I(S^3) = 1),
#   A a primitive 4r-th root of unity, Delta_n = (-1)^n [n+1], mu_n = (-1)^n A^{n(n+2)} per positive twist  (Lickorish; BHMV).
# Coloured bracket of the Whitehead link W (closure of sigma_1 sigma_2^-1 sigma_1 sigma_2^-2, zero framings), a = A^2, {x} = a^x - a^-x:
#   (-1)^{M+N} <W(S_{M-1}, S_{N-1})> = (1/{1}) sum_n (-1)^n a^{n(n+3)/2} {M+n}! {N+n}! {n}! / ({M-n-1}! {N-n-1}! {2n+1}!)
# (Habiro's formula, from memory; checked below against direct computation for colours up to (4, 3)).
# Usage: python3 wrt_whitehead.py [rmax for the table, default 30]
import sys, itertools
from math import gcd
import numpy as np
from mpmath import *
from tl_bracket import colored_bracket, self_writhe
from wrt_lib import *
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
print("1. the coloured bracket of the Whitehead link: direct computation (cabling, Temperley-Lieb) against the formula, at a generic A")
A0 = np.exp(0.23j)*1.07; w, lk = self_writhe(W_WORD, 3)
def formula(M, N, a):
    brc = lambda x: a**x - a**(-x)
    fac = lambda k: np.prod([brc(i) for i in range(1, k + 1)]) if k > 0 else 1.0
    return sum((-1)**n*a**(n*(n + 3)/2)*fac(M + n)*fac(N + n)*fac(n)/(fac(M - n - 1)*fac(N - n - 1)*fac(2*n + 1)) for n in range(min(M, N)))/brc(1)
worst = 0
for M, N in ((1, 1), (2, 1), (2, 2), (3, 2), (2, 3), (3, 3), (4, 2), (4, 3)):
    mu0 = lambda n: (-1)**n*A0**(n*(n + 2))
    b = colored_bracket(W_WORD, 3, [M - 1, N - 1], A0)*mu0(M - 1)**(-w[0])*mu0(N - 1)**(-w[1])*(-1)**(M + N)
    worst = max(worst, abs(b - formula(M, N, A0**2))/abs(b))
print(f"   colours up to (4, 3): largest relative difference {worst:.2e}   (self-writhes of the diagram {w}, linking number {lk})")
print("2. W(+1, f) = f-surgery on the figure-eight knot, W(-1, f) = f-surgery on the left-handed trefoil;  the chain: W(fA, (f1, +-1)) = W(fA, (f1 -+ 1))")
worst = 0
for r in (5, 7, 8):
    for f in (-1, 1, 2, -3):
        worst = max(worst, abs(wrt_whitehead(r, 1, 1, (f,)) - wrt_knot(r, 1, f, '41')), abs(wrt_whitehead(r, 1, -1, (f,)) - wrt_knot(r, 1, f, '31')))
    worst = max(worst, abs(wrt_whitehead(r, 1, -6, (-2, 1)) - wrt_whitehead(r, 1, -6, (-3,))), abs(wrt_whitehead(r, 1, -6, (-2, -1)) - wrt_whitehead(r, 1, -6, (-1,))))
print(f"   r = 5, 7, 8: largest difference {nstr(worst, 3)}")
print("3. Vol3 = W(-6, -3/2) = W(-6, (-2, -2)):  I at A = e^{2 pi i/4r} and at A = e^{2 pi i (r+1)/4r} (a = A^2 = -e^{i pi/r})")
for r in range(3, RMAX + 1):
    v1 = wrt_whitehead(r, 1, -6, (-2, -2)); v2 = wrt_whitehead(r, r + 1, -6, (-2, -2)) if r % 2 == 0 else mpc(0)
    print(f"   r = {r:2d}:  {nstr(v1.real, 12):>16s}  (imaginary part {nstr(abs(v1.imag), 2)})    {nstr(v2.real, 12):>16s}")
print("4. all Galois conjugates at r = 8, 12 (I is real; I(-A) = (-1)^{r/2} I(A))")
for r in (8, 12):
    js = [j for j in range(1, 2*r) if gcd(j, 4*r) == 1]
    print(f"   r = {r}: " + "  ".join(f"j={j}: {nstr(wrt_whitehead(r, j, -6, (-2, -2)).real, 8)}" for j in js))
print("5. comparison with the family: is I_j = (constant) * c_j over the Galois orbit, for c = Re, Im, |.|, |.|^2, Re(.^2) of F(z; q),")
print("   q = +-A^e (e = +-1, +-2, +-4, +-8), z = +-A^k (|k| <= 8)?  The smallest values of the relative spread of |I_j/c_j| (0 would be a match):")
res = {}
for r in (8, 12, 16):
    js = [j for j in range(1, 4*r) if gcd(j, 4*r) == 1]
    I = {j: wrt_whitehead(r, j, -6, (-2, -2)).real for j in js}
    for e, k, sq, sz in itertools.product((1, 2, 4, 8, -1, -2, -4, -8), range(-8, 9), (1, -1), (1, -1)):
        vals = []
        for j in js:
            A = exp(2j*pi*mpf(j)/(4*r)); v = Ffam(sz*A**k, sq*A**e, 8*r + 5)
            if v is None: vals = None; break
            vals.append(v)
        if vals is None: continue
        for tag, f in (("Re", lambda v: v.real), ("Im", lambda v: v.imag), ("abs", abs), ("abs2", lambda v: abs(v)**2), ("ReSq", lambda v: (v*v).real)):
            c = [f(v) for v in vals]
            if min(abs(x) for x in c) < mpf(10)**(-12): continue
            ratios = [abs(I[j]/cj) for j, cj in zip(js, c)]; m = sum(ratios)/len(ratios)
            res.setdefault((e, k, sq, sz, tag), []).append(float(max(abs(x - m) for x in ratios)/m))
full = sorted((max(v), key) for key, v in res.items() if len(v) == 3)
print(f"   {len(full)} candidates defined at r = 8, 12, 16; the five best (largest spread over the three r): " + ", ".join(f"{s:.2f}" for s, _ in full[:5]))
