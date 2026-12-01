# T3 of docs/related-tmin.md, continued: (1) calibration on the Poincare sphere; (2) a scan of surgeries on the Whitehead link.
# (1) Lawrence-Zagier: A(q) = sum_{n>0} chi(n) q^{(n^2-1)/120}, chi = +1 on 1, 11, 19, 29 and -1 on 31, 41, 49, 59 modulo 60.
#     Checked here: q (q - 1) I(q) = 1 - A(q)/2 for the Poincare sphere W(-1, -1) (radial limit of A at the root of unity q), and
#     psi_0(zeta) = -A(zeta^-2)/2 for Ramanujan's psi_0 at roots of unity zeta of even order (a finite sum).
#     So 1 + psi_0(zeta) = xi (xi - 1) I(xi), xi = zeta^-2.
# (2) For 43 surgeries M: is (q - 1)^h I_M(q) = a1 A^s1 + a2 A^s2 F(z; zeta) on Galois orbits, q = A^4, zeta = +-A^e (e = +-2, +-4),
#     z = +-A^k (|k| <= 8), |s1|, |s2| <= 14, h = 0, 1, with the same (s1, s2) at r = 14, 16, 22?  (double precision; the calibration case
#     is h = 1, zeta = A^-2, z = zeta, s1 = -4, s2 = -6.)
from math import gcd
import numpy as np
from wrt_lib import *
mp.dps = 30
def chiA(n):
    m = n % 60
    return 1 if m in (1, 11, 19, 29) else (-1 if m in (31, 41, 49, 59) else 0)
def A_limit(xi, order):          # c(n) = chi(n) xi^{(n^2-1)/120} has period M = 60*order and mean zero; the limit is -sum_{n<=M} c(n) (n/M - 1/2)
    M = 60*order
    return -sum(chiA(n)*xi**((n*n - 1)//120)*(mpf(n)/M - mpf(1)/2) for n in range(1, M + 1) if chiA(n))
print("1. calibration")
w1 = max(abs(q*(q - 1)*wrt_whitehead(r, j, -1, (-1,)) - (1 - A_limit(q, r)/2)) for r in (5, 7, 8, 11) for j in (1, 3) for q in [exp(2j*pi*mpf(j)/r)])
print(f"   q (q - 1) I(q) = 1 - A(q)/2 for W(-1, -1), r = 5, 7, 8, 11, two roots each: largest difference {nstr(w1, 3)}")
w2 = mpf(0)
for X in (4, 6, 8, 10, 12, 14):
    z = exp(2j*pi/X); w2 = max(w2, abs(z*Ffam(z, z, 400) + A_limit(z**-2, X//2)/2))
print(f"   psi_0(zeta) = -A(zeta^-2)/2 at zeta = e^(2 pi i/X), X = 4 ... 14: largest difference {nstr(w2, 3)}")
def galois(r): return [j for j in range(1, 4*r) if gcd(j, 4*r) == 1]
RS = (14, 16, 22); S = np.arange(-14, 15)
manifolds = {"Poincare = W(-1,-1)": (-1, (-1,)), "Sigma(2,3,7) = W(-1,1)": (-1, (1,)), "W(1,1)": (1, (1,)), "W(1,-1)": (1, (-1,)),
             "W(-1,-1/2)": (-1, (-1, 2)), "W(-1,1/2)": (-1, (1, -2)), "W(1,-1/2)": (1, (-1, 2)), "W(1,1/2)": (1, (1, -2)),
             "W(-1,-1/3)": (-1, (-1, 3)), "W(1,-1/3)": (1, (-1, 3)), "W(1,1/3)": (1, (1, -3)), "W(-1,1/3)": (-1, (1, -3)),
             "W(-1,-2)": (-1, (-2,)), "W(1,-2)": (1, (-2,)), "W(1,2)": (1, (2,)), "W(-1,2)": (-1, (2,)), "W(-2,-2)": (-2, (-2,)), "W(2,-2)": (2, (-2,)), "W(2,2)": (2, (2,)),
             "W(-1,-3)": (-1, (-3,)), "W(1,-3)": (1, (-3,)), "W(1,3)": (1, (3,)), "W(-1,3)": (-1, (3,)), "W(-2,-3)": (-2, (-3,)), "W(2,-3)": (2, (-3,)), "W(-3,-3)": (-3, (-3,)),
             "W(1,-4)": (1, (-4,)), "W(-1,-4)": (-1, (-4,)), "W(1,4)": (1, (4,)), "W(-1,4)": (-1, (4,)), "W(-2,-4)": (-2, (-4,)), "W(2,-4)": (2, (-4,)),
             "W(1,-5)": (1, (-5,)), "W(1,5)": (1, (5,)), "W(1,-6)": (1, (-6,)), "W(1,6)": (1, (6,)), "W(-1,-6)": (-1, (-6,)),
             "Vol3 = W(-6,-3/2)": (-6, (-2, -2)), "W(6,3/2)": (6, (2, 2)), "W(-6,-2)": (-6, (-2,)), "W(-6,-1)": (-6, (-1,)), "W(-3,-3/2)": (-3, (-2, -2)), "W(-2,-3/2)": (-2, (-2, -2))}
cands = [(e, k, sq, sz) for e in (2, -2, 4, -4) for sq in (1, -1) for k in range(-8, 9) for sz in (1, -1)]
fam = {}; Aarr = {}
for r in RS:
    As = [exp(2j*pi*mpf(j)/(4*r)) for j in galois(r)]; Aarr[r] = np.array([complex(a) for a in As])
    for c in cands:
        e, k, sq, sz = c; vals = []
        for A in As:
            v = Ffam(sz*A**k, sq*A**e, 8*r + 5)
            if v is None: vals = None; break
            vals.append(complex(v))
        fam[(r, c)] = None if vals is None else np.array(vals)
def residuals(T, C, A):          # for all (s1, s2): relative residual of the least-squares fit T = a1 A^s1 + a2 A^s2 C
    P = A[None, :]**S[:, None]; PC = P*C[None, :]; n = len(A)
    a12 = np.conj(P) @ PC.T; a22 = np.sum(np.abs(C)**2)
    b1 = (np.conj(P) @ T)[:, None]*np.ones((1, len(S))); b2 = (np.conj(PC) @ T)[None, :]*np.ones((len(S), 1))
    det = n*a22 - a12*np.conj(a12); det[np.abs(det) < 1e-9] = np.nan
    al1 = (b1*a22 - a12*b2)/det; al2 = (n*b2 - np.conj(a12)*b1)/det
    res2 = np.sum(np.abs(T)**2) - np.real(np.conj(al1)*b1 + np.conj(al2)*b2)
    return np.nan_to_num(np.sqrt(np.abs(res2)/np.sum(np.abs(T)**2)), nan=9.0)
print("2. the scan: for each manifold the smallest value, over all candidates and (s1, s2), of the largest relative residual over r = 14, 16, 22")
for name, (fA, ch) in manifolds.items():
    I = {r: np.array([complex(wrt_whitehead(r, j, fA, ch)) for j in galois(r)]) for r in RS}
    out = []
    for h in (0, 1):
        best = None
        for c in cands:
            if any(fam[(r, c)] is None for r in RS) or any(np.max(np.abs(I[r])) < 1e-12 for r in RS): continue
            worst = None
            for r in RS:
                res = residuals(I[r]*(Aarr[r]**4 - 1)**h, fam[(r, c)], Aarr[r])
                worst = res if worst is None else np.maximum(worst, res)
            i, j = np.unravel_index(np.argmin(worst), worst.shape)
            if best is None or worst[i, j] < best[0]: best = (worst[i, j], c, int(S[i]), int(S[j]))
        w, c, s1, s2 = best
        out.append(f"h = {h}: {w:.1e}" + (f" [zeta = {'-' if c[2] < 0 else ''}A^{c[0]}, z = {'-' if c[3] < 0 else ''}A^{c[1]}, s1 = {s1}, s2 = {s2}]" if w < 1e-5 else ""))
    print(f"   {name:24s} " + ";  ".join(out), flush=True)
