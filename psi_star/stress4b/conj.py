"""Priority 1: the second conjecture of v47 §3.

 c(n) = sum_j (-1)^j OE(n - j^2) (coefficients of theta4 O), p(n) (coefficients of P), V1(n): exact to n = N - 1.
 C(n) = (-1)^n sqrt(pi) Re{ (1+i) sqrt(2/sqrt3) sum_k beta_k (A1/n)^{(2k+1)/4} I_{-(k+1/2)}(2 sqrt(A1 n)) },  A1 = i Cl2/2,
 with beta_k from fits.py (own interpolation, not v45's). The transform: (1/2 pi i) int w^{k-1/2} e^{A/w + n w} dw
 = (A/n)^{(2k+1)/4} I_{-(k+1/2)}(2 sqrt(A n)) for Re w > 0, principal branches (v47 writes I_{k+1/2}; the difference is
 (2/pi) sin((k+1/2) pi) K_{k+1/2}, of relative size e^{-4 Re sqrt(A1 n)}, checked here).
 Conjecture: -2 p(n) = C(n) + (smaller) and c(n) = C(n) + (-1)^n V1(n) + (smaller). Since c(n) = (-1)^n V1(n) - 2 p(n) exactly,
 both remainders are the same sequence R(n) = -2 p(n) - C(n).
"""
import sys
import time
from core4b import *
import fits

T0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20001

Os, v1s, Ps, th4 = O_ser(N), v1_ser(N), P_ser(N), theta4_ser(N)
cs = mul(th4, Os, N)
assert cs == [(-1) ** n * a - 2 * b for n, (a, b) in enumerate(zip(v1s, Ps))]
if __name__ == "__main__":
    print("exact series to n = %d; c(n) = (-1)^n V1(n) - 2 p(n) holds for all n < %d  [%.0f s]" % (N - 1, N, time.time() - T0))

mp.mp.dps = 120
B = fits.load("beta")
K = 60
# enforce the field pattern (beta_k real for even k, imaginary for odd k): the other part is fit noise
B = [mp.re(b) if k % 2 == 0 else I * mp.im(b) for k, b in enumerate(B[:K])]
A1 = I * mp.clsin(2, PI / 3) / 2
lam = mp.sqrt(2 / mp.sqrt(3))


def Cn(n, Kt=K, sign_nu=-1, info=False):
    """optimal truncation: the terms are summed up to the smallest one (at most Kt terms)"""
    z = 2 * mp.sqrt(A1 * n)
    terms = []
    for k in range(Kt):
        nu = sign_nu * (k + mp.mpf(1) / 2)
        terms.append(B[k] * (A1 / n) ** (mp.mpf(2 * k + 1) / 4) * mp.besseli(nu, z))
    kmin = min(range(Kt), key=lambda k: abs(terms[k]))
    val = (-1) ** n * mp.sqrt(PI) * mp.re((1 + I) * lam * sum(terms[:kmin]))
    if info:
        return val, kmin, abs(terms[kmin]) / abs(sum(terms[:kmin]))
    return val


if __name__ == "__main__":
    Cl = mp.clsin(2, PI / 3)
    print("\n   n      -2p(n)/C(n) - 1    c(n)/(C(n) + (-1)^n V1(n)) - 1   (c - C)/((-1)^n V1) - 1   R = -2p - C     log|R|/sqrt(n)  "
          "|C_v47 - C|/|C| (I_{k+1/2})   terms used, smallest term/|C|")
    rows = {}
    for n in [100, 200, 201, 400, 800, 1600, 1601, 3000, 3200, 5000, 6000, 6001, 8000, 10000, 12000, 15000, 15001, 18000, 20000]:
        if n >= N:
            continue
        C = Cn(n)
        R = -2 * Ps[n] - C
        rows[n] = R
        Cv = Cn(n, sign_nu=1)
        _, kmin, lastt = Cn(n, info=True)
        V = (-1) ** n * v1s[n]
        print("   %-6d %-18s %-32s %-25s %-15s %-15s %-30s %s" %
              (n, mp.nstr(-2 * Ps[n] / C - 1, 3), mp.nstr(cs[n] / (C + V) - 1, 3), mp.nstr((cs[n] - C) / V - 1, 3) if V else "V1 = 0",
               mp.nstr(R, 5), mp.nstr(mp.log(abs(R)) / mp.sqrt(n), 4), mp.nstr(abs(Cv - C) / abs(C), 3), "%d, %s" % (kmin, mp.nstr(lastt, 2))))
    print("   envelope of C: 3^{-1/4} n^{-1/2} e^{sqrt(Cl2 n)}; sqrt(Cl2) = %s" % mp.nstr(mp.sqrt(Cl), 6))
    print("run time %.0f s" % (time.time() - T0))
