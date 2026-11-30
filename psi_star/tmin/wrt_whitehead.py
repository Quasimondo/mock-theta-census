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
mp.dps = 40
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
W_WORD = [1, -2, 1, -2, -2]
def setup(r, j=1):
    A = exp(2j*pi*mpf(j)/(4*r)); a = A*A
    br = [a**x - a**(-x) for x in range(0, 4*r + 4)]
    qi = lambda k: (a**k - a**(-k))/(a - 1/a)
    Delta = [(-1)**n*qi(n + 1) for n in range(r - 1)]
    mu = [(-1)**n*A**(n*(n + 2)) for n in range(r - 1)]
    return A, a, br, qi, Delta, mu
def unknot_pm(r, j, sign):
    A, a, br, qi, Delta, mu = setup(r, j)
    return sum(Delta[n]**2*mu[n]**sign for n in range(r - 1))
def lap(r, j, f, hopf=None):
    """over n: sum_M Delta_{M-1} mu_{M-1}^f (-1)^{M-1} {M+n}!/{M-n-1}! (times a weight);  the terms with 2n+1 >= r vanish"""
    A, a, br, qi, Delta, mu = setup(r, j)
    out = []; coef = []
    for n in range((r - 2)//2 + 1):
        s = mpc(0)
        for M in range(n + 1, r):
            p = mpc(1)
            for x in range(M - n, M + n + 1): p *= br[x]
            wgt = Delta[M - 1]*mu[M - 1]**f*(-1)**(M - 1)
            if hopf is not None: wgt *= hopf[M - 1]
            s += wgt*p
        out.append(s)
        fn = mpc(1); f2 = mpc(1)
        for i in range(1, n + 1): fn *= br[i]
        for i in range(1, 2*n + 2): f2 *= br[i]
        coef.append((-1)**n*A**(n*(n + 3))*fn/(f2*br[1]))
    return out, coef
def wrt_whitehead(r, j, fA, chainB):
    """framing fA on one component of W; on the other a chain of integer framings (f_1 on the component, f_2 on its meridian, ...),
    which is the rational slope f_1 - 1/(f_2 - 1/...)."""
    A, a, br, qi, Delta, mu = setup(r, j)
    def chain_weight(fs):
        if not fs: return [mpc(1)]*(r - 1)
        nxt = chain_weight(fs[1:])
        return [sum(Delta[k]*mu[k]**fs[0]*(-1)**k*qi((n + 1)*(k + 1))/qi(n + 1)*nxt[k] for k in range(r - 1)) for n in range(r - 1)]
    LA, coef = lap(r, j, fA)
    LB, _ = lap(r, j, chainB[0], hopf=chain_weight(list(chainB[1:])))
    val = sum(c*x*y for c, x, y in zip(coef, LA, LB))
    k = len(chainB); Mx = np.zeros((k + 1, k + 1)); Mx[0, 0] = fA
    for i in range(k):
        Mx[i + 1, i + 1] = chainB[i]
        if i + 1 < k: Mx[i + 1, i + 2] = Mx[i + 2, i + 1] = 1
    ev = np.linalg.eigvalsh(Mx)
    return val/(unknot_pm(r, j, 1)**int(sum(ev > 0))*unknot_pm(r, j, -1)**int(sum(ev < 0)))
def wrt_knot(r, j, f, knot):
    """integer surgery on a knot with J_N = sum_n c_n prod_{k=1}^n {N+k}{N-k}: figure-eight c_n = 1; left-handed trefoil c_n = (-1)^n a^{n(n+3)}"""
    A, a, br, qi, Delta, mu = setup(r, j); tot = mpc(0)
    for N in range(1, r):
        J = mpc(0)
        for n in range(0, N):
            p = mpc(1)
            for k in range(1, n + 1): p *= br[N + k]*br[N - k]
            J += (1 if knot == '41' else (-1)**n*a**(n*(n + 3)))*p
        tot += Delta[N - 1]*mu[N - 1]**f*(-1)**(N - 1)*qi(N)*J
    return tot/unknot_pm(r, j, 1 if f > 0 else -1)
def Ffam(z, q, N):                       # F(z; q) = sum z^n q^{n(n+1)/2} (-q;q)_n at a root of unity of even order
    s = mpc(0); poch = mpc(1)
    for n in range(N):
        s += z**n*q**(n*(n + 1)//2)*poch; poch *= 1 + q**(n + 1)
        if abs(poch) < mpf(10)**(-25): return s
    return None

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
