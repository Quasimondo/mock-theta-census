"""Addendum v41: the Casoratian summation at the sign twist, as exact power series with Gaussian-integer coefficients.
   G(x) = sum_m x^m r^(m(m+1)/2)/(r^2;r^2)_m;   u = U_0, v = U_1,  U_j = sum_k (-1)^k r^(k^2+k+2jk) (-r;r^2)_k;
   T_n = sum_(m <= n) (-r)^m/(r^2;r^2)_m;   TT(x) = sum_n x^n r^(n(n+1)/2) T_n.
   (1) the recurrences  U_j + r^(2j+2) U_(j+1) + r^(2j+3) U_(j+2) = 1  and  G(i r^j) = G(i r^(j+2)) + i r^(j+1) G(i r^(j+1)),  j = 0..5
   (2) Theorem 31:  G(ir) u - i r G(i) v = sum_j (-i)^j r^(j(j+1)/2) G(i r^(j+1)) = TT(-i)
   (3) the Casoratian of the homogeneous solutions:  G(i) G(-ir) + G(ir) G(-i) = 2
   (4) real forms:  mu_+ = A3 u - r B1 v = sum e'_n r^(n(n+1)/2) T_n,   mu_- = A2 u + r A1 v = sum e_n r^(n(n+1)/2) T_n,   A1 A3 + A2 B1 = 2
   (5) the inversion:  2 u = mu_+ A1 + mu_- B1,   2 r v = mu_- A3 - mu_+ A2
   (6) the leading terms: sum e'_n r^(n(n+1)/2) over n >= 0 is half the sum over all integers (a theta series); for e the sum over all integers is 0
   (7) mu_- times and divided by simple infinite products: zero coefficients and largest coefficient; growth of mu_+ and mu_-
Usage: python3 t1_series.py [order]"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200

class S:                                     # power series with Gaussian-integer coefficients, truncated at r^N
    def __init__(s, re=None, im=None): s.re = re or [0]*(N + 1); s.im = im or [0]*(N + 1)
    def __add__(s, t): return S([a + b for a, b in zip(s.re, t.re)], [a + b for a, b in zip(s.im, t.im)])
    def __sub__(s, t): return S([a - b for a, b in zip(s.re, t.re)], [a - b for a, b in zip(s.im, t.im)])
    def __eq__(s, t): return s.re == t.re and s.im == t.im
    def __mul__(s, t):
        re = [0]*(N + 1); im = [0]*(N + 1)
        for i in range(N + 1):
            a, b = s.re[i], s.im[i]
            if a or b:
                for j in range(N + 1 - i):
                    c, d = t.re[j], t.im[j]
                    if c or d: re[i + j] += a*c - b*d; im[i + j] += a*d + b*c
        return S(re, im)
    def conj(s): return S(s.re[:], [-b for b in s.im])
def mono(e, c=1):                            # c r^e, c a Gaussian integer given as a Python complex with integer parts
    s = S(); c = complex(c)
    if e <= N: s.re[e] = int(c.real); s.im[e] = int(c.imag)
    return s
def inv(a):                                  # real series with a[0] = 1
    b = [0]*(N + 1); b[0] = 1
    for n in range(1, N + 1): b[n] = -sum(a.re[k]*b[n - k] for k in range(1, n + 1))
    return S(b)
one = mono(0)
IDEN = [one]                                 # IDEN[m] = 1/(r^2;r^2)_m
while len(IDEN)*(len(IDEN) + 1)//2 <= N + 2 or len(IDEN) <= 30: IDEN.append(IDEN[-1]*inv(one - mono(2*len(IDEN))))

def G(c, j):                                 # G(c r^j), c a fourth root of unity
    s = S(); m = 0
    while m*(m + 1)//2 + m*j <= N: s = s + mono(m*(m + 1)//2 + m*j, c**m)*IDEN[m]; m += 1
    return s
def U(j):
    s = S(); po = one; k = 0
    while k*k + k + 2*j*k <= N: s = s + mono(k*k + k + 2*j*k, (-1)**k)*po; po = po*(one + mono(2*k + 1)); k += 1
    return s
def TT(c):
    s = S(); T = S(); n = 0
    while n*(n + 1)//2 <= N: T = T + mono(n, (-1)**n)*IDEN[n]; s = s + mono(n*(n + 1)//2, c**n)*T; n += 1
    return s
def real(s): return S(s.re[:])
def nahm(eps, shift):
    s = S(); m = 0
    while m*(m + shift)//2 <= N: s = s + mono(m*(m + shift)//2, eps[m % 4])*IDEN[m]; m += 1
    return s

if __name__ == "__main__":
    i = 1j; u, v = U(0), U(1)
    print(f"exact power series with Gaussian-integer coefficients up to r^{N}")
    print("(1) U_j + r^(2j+2) U_(j+1) + r^(2j+3) U_(j+2) = 1, j = 0..5:", all(U(j) + mono(2*j + 2)*U(j + 1) + mono(2*j + 3)*U(j + 2) == one for j in range(6)))
    print("    G(i r^j) = G(i r^(j+2)) + i r^(j+1) G(i r^(j+1)), j = 0..5:", all(G(i, j) == G(i, j + 2) + mono(j + 1, i)*G(i, j + 1) for j in range(6)))
    lhs = G(i, 1)*u - mono(1, i)*G(i, 0)*v
    rhs = S(); j = 0
    while j*(j + 1)//2 <= N: rhs = rhs + mono(j*(j + 1)//2, (-i)**j)*G(i, j + 1); j += 1
    print("(2) G(ir) u - i r G(i) v = sum_j (-i)^j r^(j(j+1)/2) G(i r^(j+1)):", lhs == rhs, ";  = TT(-i):", lhs == TT(-i))
    print("(3) G(i) G(-ir) + G(ir) G(-i) = 2:", G(i, 0)*G(-i, 1) + G(i, 1)*G(-i, 0) == mono(0, 2))
    PP = (1, 1, -1, -1); PM = (1, -1, -1, 1)
    A1, A3, B1, A2 = nahm(PP, 1), nahm(PP, 3), nahm(PM, 1), nahm(PM, 3)
    print("    A1 = Re (1-i) G(i), B1 = Re (1+i) G(i), A3 = Re (1-i) G(ir), A2 = Re (1+i) G(ir):",
          A1 == real(mono(0, 1 - i)*G(i, 0)) and B1 == real(mono(0, 1 + i)*G(i, 0)) and A3 == real(mono(0, 1 - i)*G(i, 1)) and A2 == real(mono(0, 1 + i)*G(i, 1)))
    mp_ = A3*u - mono(1)*B1*v; mm = A2*u + mono(1)*A1*v
    def single(eps):
        s = S(); T = S(); n = 0
        while n*(n + 1)//2 <= N: T = T + mono(n, (-1)**n)*IDEN[n]; s = s + mono(n*(n + 1)//2, eps[n % 4])*T; n += 1
        return s
    print("(4) mu_+ = A3 u - r B1 v = sum e'_n r^(n(n+1)/2) T_n:", mp_ == single(PM), ";  mu_- = A2 u + r A1 v = sum e_n r^(n(n+1)/2) T_n:", mm == single(PP))
    print("    (1 - i) TT(-i) = mu_+ - i mu_-:", mono(0, 1 - i)*TT(-i) == mp_ - mono(0, i)*mm, ";  A1 A3 + A2 B1 = 2:", A1*A3 + A2*B1 == mono(0, 2))
    print("(5) 2 u = mu_+ A1 + mu_- B1:", mono(0, 2)*u == mp_*A1 + mm*B1, ";  2 r v = mu_- A3 - mu_+ A2:", mono(1, 2)*v == mm*A3 - mp_*A2)
    print("    mu_+:", mp_.re[:40]); print("    mu_-:", mm.re[:40])
    sym = lambda eps: [eps[n % 4]*eps[(-1 - n) % 4] for n in range(4)]
    print("(6) e'_(-1-n) e'_n:", sym(PM), "(symmetric: a theta series);  e_(-1-n) e_n:", sym(PP), "(antisymmetric: a false theta series)")
    def prod(base, step, sign):
        a = one; e = base
        while e <= N: a = a*(one + mono(e, sign)); e += step
        return a
    K = min(N, 200) + 1
    print(f"(7) largest |coefficient| up to r^{N}: mu_+ {max(abs(x) for x in mp_.re)}, mu_- {max(abs(x) for x in mm.re)}")
    print(f"    mu_- times or divided by simple products: zero coefficients and largest |coefficient| among the first {K}")
    P = {"(r;r)": prod(1, 1, -1), "(r;r^2)": prod(1, 2, -1), "(-r;r^2)": prod(1, 2, 1), "(r^2;r^2)": prod(2, 2, -1), "(-r^2;r^2)": prod(2, 2, 1),
         "(r^4;r^4)": prod(4, 4, -1), "(-r;r)": prod(1, 1, 1)}
    for k, p in P.items():
        for name, t in (("*", mm*p), ("/", mm*inv(p))):
            print(f"    mu_- {name} {k:11s} zeros {sum(1 for x in t.re[:K] if x == 0):3d}   max {max(abs(x) for x in t.re[:K])}")
