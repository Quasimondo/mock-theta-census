"""Addendum v98: the two halves of the Maass forms of the member y = q agree to all orders at every rational point.

A. The expansion at x = 0, exactly: e^{-kappa t} G(-q^j; q) at q = e^{-t} as a power series in t (kappa = 11/60, j = 0
   and kappa = 59/60, j = 1). Its coefficients are (-1)^k D+(-k)/k!, D+ the Dirichlet series of the positive coefficients.
B. Corollary 5: D+(-k) = (-1)^(k+1) 2 k!^2/(2 pi)^(2k+2) N L_(k+1)(k+1), with the absolutely convergent L-series
   L_eps(s) = sum_{Q(r) > 0} c(r) Q(r)^(-s) + (-1)^eps sum_{Q(r) < 0} c(r) |Q(r)|^(-s) over the two cones (k = 1, ..., 5).
C. Theorem 106: at x0 = h/k the remainder F(x0 + w) - sum_{m < K} C_m w^m, divided by |w|^K, for w = +- i eps
   (F from the cone sums: positive halves above, minus the negative halves below; C_m from the formal expansion of the
   q-series at the root of unity). The quotient should tend to |C_K|. Entries whose remainder is below the rounding
   error of the double-precision sums are printed as nan.

python3 expansions.py     (about one minute; numpy, double precision except part A)
"""
import math
import numpy as np
from fractions import Fraction as Fr

KAP = (Fr(11, 60), Fr(59, 60))
s1, s2 = np.sin(np.pi/5), np.sin(2*np.pi/5)
N = 2/np.sqrt(5)*np.array([[-s2, s1], [s1, s2]])

# ---------------------------------------------------------------- A
KA = 8
def mul(a, b, K=KA):
    c = [Fr(0)]*(K + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:K + 1 - i]): c[i + j] += x*y
    return c
def expser(c, K=KA):                       # e^{-c t}
    out = [Fr(1)]
    for k in range(1, K + 1): out.append(out[-1]*(-c)/k)
    return out
def Gser(j):                               # G(-q^j; q) at q = e^{-t}: only the terms n <= K contribute to order K
    tot = [Fr(0)]*(KA + 1); po = [Fr(1)] + [Fr(0)]*KA
    for n in range(0, KA + 1):
        term = mul(expser(Fr(n*(n + 1), 2) + j*n), po)
        tot = [a + (-1)**n*b for a, b in zip(tot, term)]
        om = [-x for x in expser(Fr(n + 1))]; om[0] += 1
        po = mul(po, om)
    return tot
print("A. D+(-k), k = 0, ..., %d  (exact)" % KA)
DP = []
for j in (0, 1):
    s = mul(expser(KAP[j]), Gser(j))
    D = [(-1)**k*math.factorial(k)*s[k] for k in range(KA + 1)]
    DP.append(D)
    print("   form %d (kappa = %s): %s" % (j + 1, KAP[j], ", ".join(str(d) for d in D)))

# ---------------------------------------------------------------- lattice
def lattice(cut):
    out = []
    for x0 in (3, -1):
        Rn = int(np.sqrt(cut)) + 3; Rv = int(np.sqrt(cut*60)/6) + 3      # |X| <= 10 sqrt(cut), |Y| <= sqrt(60 cut) on the cones
        n = np.arange(-Rn, Rn + 1)[:, None]; v = np.arange(-Rv, Rv + 1)[None, :]
        X = 10*n + x0; Y = 6*v + 1
        Qr = (3*X.astype(float)**2 - 5*Y.astype(float)**2)/120
        sg = np.where((n + v) % 2 == 0, 1.0, -1.0)
        pos = (3*np.abs(X) > 5*np.abs(Y)) & (Qr <= cut)
        ins = (np.abs(X) < np.abs(Y)) & (-Qr <= cut); bd = (np.abs(X) == np.abs(Y)) & (-Qr <= cut)
        out.append(((sg[pos], Qr[pos]), (np.concatenate((sg[ins], sg[bd]/2)), np.concatenate((-Qr[ins], -Qr[bd])))))
    return out

# ---------------------------------------------------------------- B
print("B. D+(-k) from the L-series at k + 1 (lattice sums with |Q(r)| <= 8e5), relative difference to A:")
LAT = lattice(8e5)
for k in range(1, 6):
    eps = (k + 1) % 2
    Lv = np.array([np.sum(LAT[j][0][0]*LAT[j][0][1]**(-(k + 1.0))) + (-1)**eps*np.sum(LAT[j][1][0]*LAT[j][1][1]**(-(k + 1.0))) for j in (0, 1)])
    val = (-1)**(k + 1)*2*math.factorial(k)**2/(2*np.pi)**(2*k + 2)*(N @ Lv)
    print("   k = %d: %.12g, %.12g;   %.1e, %.1e" % (k, val[0], val[1], abs(val[0]/float(DP[0][k]) - 1), abs(val[1]/float(DP[1][k]) - 1)))

# ---------------------------------------------------------------- C
def Fvec(LAT, x):
    if x.imag > 0:
        return np.array([np.sum(LAT[j][0][0]*np.exp(2j*np.pi*LAT[j][0][1]*x)) for j in (0, 1)])
    return -np.array([np.sum(LAT[j][1][0]*np.exp(-2j*np.pi*LAT[j][1][1]*x)) for j in (0, 1)])

def formal(x0, K):
    """coefficients C_0..C_K (two components) of e(kappa_j (x0 + w)) G(-q^j; q), q = xi e^{2 pi i w}, in powers of w"""
    x0 = Fr(x0); k0 = x0.denominator; xi = np.exp(2j*np.pi*float(x0))
    def qpow(a):                            # q^a = xi^a e^{2 pi i a w}
        c = np.zeros(K + 1, dtype=complex); c[0] = 1
        for m in range(1, K + 1): c[m] = c[m - 1]*(2j*np.pi*a)/m
        return xi**a*c
    cm = lambda a, b: np.convolve(a, b)[:K + 1]
    out = []
    for j in (0, 1):
        tot = np.zeros(K + 1, dtype=complex); po = np.zeros(K + 1, dtype=complex); po[0] = 1
        for n in range(0, (K + 1)*k0):
            tot += (-1)**n*cm(qpow(n*(n + 1)//2 + j*n), po)
            om = -qpow(n + 1); om[0] += 1
            po = cm(po, om)
        kap = float(KAP[j])
        pre = np.zeros(K + 1, dtype=complex); pre[0] = np.exp(2j*np.pi*kap*float(x0))
        for m in range(1, K + 1): pre[m] = pre[m - 1]*(2j*np.pi*kap)/m
        out.append(cm(pre, tot))
    return np.array(out)                    # shape (2, K+1)

print("C. max over the two forms of |F(x0 + w) - sum_{m<K} C_m w^m| / |w|^K,  w = +i eps (above) and -i eps (below)")
for x0 in (Fr(0), Fr(1, 2), Fr(1, 3), Fr(2, 5)):
    k0 = x0.denominator; xf = float(x0)
    C = formal(x0, 8)
    epss = [0.004/k0**2/2**i for i in range(4)]
    LAT = lattice(37/(2*np.pi*epss[-1]))
    print("   x0 = %s  (|C_m| of the first form, m = 0..8: %s)" % (x0, ", ".join("%.3g" % abs(c) for c in C[0])))
    for K in (2, 4, 6, 8):
        rows = []
        for sgn in (1, -1):
            r = []
            for e in epss:
                w = 1j*sgn*e
                approx = np.array([sum(C[j][m]*w**m for m in range(K)) for j in (0, 1)])
                rem = np.max(np.abs(Fvec(LAT, xf + w) - approx))
                r.append(rem/e**K if rem > 1e-10*np.max(np.abs(C[:, 0])) else float('nan'))      # nan: below the rounding error
            rows.append(r)
        print("      K = %d: above %s;  below %s   (|C_K| = %.3g, %.3g)" % (K, ", ".join("%.3g" % v for v in rows[0]), ", ".join("%.3g" % v for v in rows[1]), abs(C[0][K]), abs(C[1][K])))
