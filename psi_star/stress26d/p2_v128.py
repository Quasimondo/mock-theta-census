# 26d (copied from my stress26b), Priority 2: v128 Lemma P104, the closed forms of phi_alpha, psi_m, against their definitions (Theorem 113, v105):
#   T1 x = x,  T1[x^{-j}(x)_{j+1}] = x^{-j}(1-x)(x q^{-j})_{2j+1},  T1 phi_{2j+3} = x^{-j}(1 + x^{2j+3})/(1 + x)
#   T2[x^{-j}(qx)_j] = x^{-j}(x q^{1-j})_{2j},  T2 psi_m = x^{1-m}(1 - q^m x^{2m})/(1 - q x^2)
#   phi_{2j+3} = x + sum_{r<=j} q^{-(r+1)(j-r)} [j+r+2; 2r+2] x^{-r}(x)_{r+1},  psi_m = sum_{r<m} q^{-r(m-1-r)} [m+r; 2r+1] x^{-r}(qx)_r
# exactly, as Laurent polynomials in x with Laurent-polynomial coefficients in q, for j <= 40, m <= 40 (text: j <= 7, m <= 8; round 26b: 30). Copied from my own stress26b (round 26b), extended.
import time
from flint import fmpz_poly
from laurent import L, qbin
ZERO = L(fmpz_poly([]))

class BX(dict):
    """Laurent polynomial in x: {exponent: L(q)}"""
    def __add__(a, b):
        out = BX(a)
        for e, c in b.items():
            out[e] = out.get(e, ZERO) + c
            if out[e].is_zero(): del out[e]
        return out
    def mul(a, b):
        out = BX()
        for e1, c1 in a.items():
            for e2, c2 in b.items():
                out[e1 + e2] = out.get(e1 + e2, ZERO) + c1 * c2
        return BX({e: c for e, c in out.items() if not c.is_zero()})
    def scale(a, c): return BX({e: v * c for e, v in a.items() if not (v * c).is_zero()})

def lin(qe):
    """1 - x q^{qe}"""
    return BX({0: L(fmpz_poly([1])), 1: L.mono(qe, -1)})

def prod_lin(exps):
    out = BX({0: L(fmpz_poly([1]))})
    for e in exps: out = out.mul(lin(e))
    return out

def xpow(e): return BX({e: L(fmpz_poly([1]))})

if __name__ == "__main__":
    t0 = time.time(); bad1 = []; bad2 = []
    for j in range(0, 41):
        lhs = xpow(1)
        for r in range(0, j + 1):
            img = xpow(-r).mul(BX({0: L(fmpz_poly([1])), 1: L(fmpz_poly([-1]))})).mul(prod_lin([i - r for i in range(2 * r + 1)]))
            lhs = lhs + img.scale(L.mono(-(r + 1) * (j - r)) * qbin(j + r + 2, 2 * r + 2))
        tgt = BX({-j + i: L(fmpz_poly([(-1)**i])) for i in range(2 * j + 3)})
        d = lhs + tgt.scale(L(fmpz_poly([-1])))
        if d: bad1.append(j)
    print("Lemma P104, phi_{2j+3}: T1(closed form) = target for j = 0..40; failures:", bad1, "[%.0f s]" % (time.time() - t0), flush=True)
    for m in range(1, 41):
        lhs = BX()
        for r in range(0, m):
            img = xpow(-r).mul(prod_lin([1 - r + i for i in range(2 * r)]))
            lhs = lhs + img.scale(L.mono(-r * (m - 1 - r)) * qbin(m + r, 2 * r + 1))
        tgt = BX({1 - m + 2 * i: L.mono(i) for i in range(m)})
        d = lhs + tgt.scale(L(fmpz_poly([-1])))
        if d: bad2.append(m)
    print("Lemma P104, psi_m: T2(closed form) = target for m = 1..40; failures:", bad2, "[%.0f s]" % (time.time() - t0), flush=True)
    # control: one exponent changed must fail
    j = 5; lhs = xpow(1)
    for r in range(0, j + 1):
        img = xpow(-r).mul(BX({0: L(fmpz_poly([1])), 1: L(fmpz_poly([-1]))})).mul(prod_lin([i - r for i in range(2 * r + 1)]))
        lhs = lhs + img.scale(L.mono(-(r + 1) * (j - r) + (1 if r == 2 else 0)) * qbin(j + r + 2, 2 * r + 2))
    tgt = BX({-j + i: L(fmpz_poly([(-1)**i])) for i in range(2 * j + 3)})
    print("control (one power of q changed at j = 5, r = 2) fails:", bool(lhs + tgt.scale(L(fmpz_poly([-1])))))
