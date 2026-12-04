"""Addendum v44: the coefficients OE(n) of O(q) = sum q^(m(m+1)/2)/(q^2;q^2)_m (odd-even partitions): main term and oscillating secondary term.
   From the two singular points of v43:
     q -> 1:    O(e^(-eps))  = lam e^(A0/eps) (1 - c1 eps + ...),            lam = sqrt(2/sqrt 5), A0 = pi^2/20, c1 = sqrt(5)/40
     q -> -1:   O(-e^(-eps)) = Re[(1+i) amp e^(A/eps) (1 - i kap eps + ...)],  amp = sqrt(2/sqrt 3), A = i Cl2(pi/3)/2, kap = 17 sqrt(3)/216 (closed form of v45)
   and  (1/(2 pi i)) int eps^j e^(A/eps + n eps) d eps = (A/n)^((j+1)/2) I_(j+1)(2 sqrt(A n)):
     M(n) = lam [ (A0/n)^(1/2) I_1(2 sqrt(A0 n)) - c1 (A0/n) I_2(2 sqrt(A0 n)) ]
     W(n) = Re{ (1+i) amp [ (A/n)^(1/2) I_1(2 sqrt(A n)) - i kap (A/n) I_2(2 sqrt(A n)) ] }
   prediction:  OE(n) = M(n) (1 + O(1/n)),  and the alternating part of OE(n) is (-1)^n W(n).
   a: exact OE(n) (integers) up to n = 6100;  OE(n)/M(n) - 1 with one and two terms of M, and against Jang's leading term
   b: differences of order K = 24:  T(n) = sum_j (-1)^j C(K,j) OE(n+j)  against  (-1)^n sum_j C(K,j) W(n+j);  the same differences of M (negligible)
Usage: python3 o1_coeffs.py"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, besseli, clsin, binomial
mp.dps = 50
N = 6100

def oe(N):
    OE = [0]*(N + 1); cur = [0]*(N + 1); cur[0] = 1; m = 0          # cur = q^(m(m+1)/2)/(q^2;q^2)_m
    while True:
        for i, x in enumerate(cur):
            if x: OE[i] += x
        m += 1
        if m*(m + 1)//2 > N: return OE
        new = [0]*(N + 1)
        for i in range(N + 1 - m): new[i + m] = cur[i]              # times q^m
        for i in range(2*m, N + 1): new[i] += new[i - 2*m]          # divide by 1 - q^(2m)
        cur = new

I = mpc(0, 1); Cl = clsin(2, pi/3); amp = sqrt(2/sqrt(3)); kap = 17*sqrt(3)/216
A0 = pi**2/20; lam = sqrt(2/sqrt(5)); c1 = sqrt(5)/40; A = I*Cl/2
def Bes(A, n, j): return (A/n)**(mpf(j + 1)/2)*besseli(j + 1, 2*sqrt(A*n))
def M(n, order=1): return lam*(Bes(A0, n, 0) - (c1*Bes(A0, n, 1) if order >= 1 else 0))
def W(n, order=1): return ((1 + I)*amp*(Bes(A, n, 0) - (I*kap*Bes(A, n, 1) if order >= 1 else 0))).real
def jang(n): return exp(pi*sqrt(mpf(n)/5))/(2*sqrt(5)*mpf(n)**(mpf(3)/4))

if __name__ == "__main__":
    OE = oe(N)
    print("OE(0..19):", OE[:20], f";  OE(6000) has {len(str(OE[6000]))} digits")
    print("(a) the main term: OE(n)/X - 1 for X = Jang's leading term, M with one term, M with two terms;  and W(n)/M(n)")
    for n in (100, 101, 400, 401, 1600, 1601, 6000, 6001):
        print(f"   n = {n:4d}: {nstr(OE[n]/jang(n) - 1, 5):>12s} {nstr(OE[n]/M(n, 0) - 1, 5):>12s} {nstr(OE[n]/M(n, 1) - 1, 5):>12s}    W/M = {nstr(W(n)/M(n), 3)}")
    K = 24
    print(f"(b) the alternating part: T(n) = sum_j (-1)^j C({K},j) OE(n+j)  against  P(n) = (-1)^n sum_j C({K},j) W(n+j)")
    for n in (200, 400, 800, 1200, 1600, 2400, 3200, 4000, 5000, 6000):
        T = sum((-1)**j*int(binomial(K, j))*OE[n + j] for j in range(K + 1))
        P0 = (-1)**n*sum(binomial(K, j)*W(n + j, 0) for j in range(K + 1))
        P1 = (-1)**n*sum(binomial(K, j)*W(n + j, 1) for j in range(K + 1))
        Ms = sum((-1)**j*binomial(K, j)*M(n + j) for j in range(K + 1))
        print(f"   n = {n:4d}: T = {nstr(mpf(T), 9):>16s};  P one term {nstr(P0, 9):>16s};  P two terms {nstr(P1, 9):>16s};  T/P - 1 = {nstr(mpf(T)/P1 - 1, 3):>9s};  the same differences of M: {nstr(Ms, 3)}")
