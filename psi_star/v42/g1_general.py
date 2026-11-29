"""Addendum v42: Theorem 32 for general (zeta, y, q).
   F(z, y; q) = sum z^n q^(n(n+1)/2) (y;q)_n,   H(zeta) = sum zeta^m q^(m^2/4)/(q;q)_m,   T_n(y) = sum_(m <= n) (q/y)^m/(q;q)_m,
   TT(zeta) = sum_n (zeta y)^n q^(n(n-2)/4) T_n(y),   z = -zeta^2 y/q.
   (a) exact rational arithmetic: the finite identity
         sum_(k=0)^(2n) (-1)^k y^k q^(n^2 - nk + k(k-1)/2) T_k(y)/(q;q)_(2n-k) = (-1)^n y^n q^(n(n-1)/2) (y;q)_n,   n = 0..7, three (q, y)
   (b) numerics, 30 digits, random points with |q| < 1 (including |q/y| > 1):
         F(z) = [H(-zeta) TT(zeta) + H(zeta) TT(-zeta)]/2
         H(zeta q^(1/2)) F(z) + zeta y q^(-1/4) H(zeta) F(zq) = TT(zeta)
         H(zeta) H(-zeta q^(1/2)) + H(zeta q^(1/2)) H(-zeta) = 2
         TT(zeta) - (zeta y/q^(1/4)) TT(zeta q^(1/2)) = H(zeta q^(1/2))        (the first-order equation of TT)
       the last point is the sign twist of v41 (r = 0.6: q = r^2, y = -r, zeta = i r^(1/2))
Usage: python3 g1_general.py [a b]"""
import sys
from fractions import Fraction
parts = sys.argv[1:] or ["a", "b"]

if "a" in parts:
    print("(a) the finite identity in exact rational arithmetic, n = 0..7")
    def poch(a, q, n):
        p = Fraction(1)
        for i in range(n): p *= 1 - a*q**i
        return p
    for q, y in ((Fraction(1, 3), Fraction(2, 5)), (Fraction(-2, 7), Fraction(-5, 3)), (Fraction(3, 4), Fraction(-3, 4))):
        ok = True
        for n in range(8):
            T = []; s = Fraction(0)
            for m in range(2*n + 1): s += (q/y)**m/poch(q, q, m); T.append(s)
            lhs = sum((-1)**k*y**k*q**(n*n - n*k + k*(k - 1)//2)*T[k]/poch(q, q, 2*n - k) for k in range(2*n + 1))
            ok = ok and lhs == (-1)**n*y**n*q**(n*(n - 1)//2)*poch(y, q, n)
        print(f"   q = {q}, y = {y}: {ok}")

if "b" in parts:
    from mpmath import mp, mpf, mpc, qp, nstr, exp, log
    mp.dps = 30
    print("(b) numerics, 30 digits")
    def run(q, y, zeta):
        lq = log(q); qpow = lambda e: exp(e*lq)                # one branch of the fractional powers of q
        tol = mpf(10)**(-mp.dps - 10)
        def F(z):
            s = mpc(0); n = 0; po = mpc(1)
            while True:
                t = z**n*qpow(mpf(n*(n + 1))/2)*po
                s += t
                if n > 8 and abs(t) < tol: return s
                po *= 1 - y*q**n; n += 1
        def H(ze):
            s = mpc(0); m = 0
            while True:
                t = ze**m*qpow(mpf(m*m)/4)/qp(q, q, m)
                s += t
                if m > 8 and abs(t) < tol: return s
                m += 1
        def TT(ze):
            s = T = mpc(0); n = 0
            while True:
                T += (q/y)**n/qp(q, q, n); t = (ze*y)**n*qpow(mpf(n*(n - 2))/4)*T
                s += t
                if n > 8 and abs(t) < tol: return s
                n += 1
        z = -zeta**2*y/q; c = zeta*y/qpow(mpf(1)/4); zh = zeta*qpow(mpf(1)/2)
        e1 = abs(F(z) - (H(-zeta)*TT(zeta) + H(zeta)*TT(-zeta))/2)
        e2 = abs(H(zh)*F(z) + c*H(zeta)*F(z*q) - TT(zeta))
        e3 = abs(H(zeta)*H(-zh) + H(zh)*H(-zeta) - 2)
        e4 = abs(TT(zeta) - c*TT(zh) - H(zh))
        print(f"   q = {nstr(q, 4)}, y = {nstr(y, 4)}, zeta = {nstr(zeta, 4)}, |q/y| = {nstr(abs(q/y), 3)}: |F| = {nstr(abs(F(z)), 4)};  even-part formula {nstr(e1, 3)};  half identity {nstr(e2, 3)};  Casoratian {nstr(e3, 3)};  equation of TT {nstr(e4, 3)}")
    run(mpc("0.3", "0.2"), mpc("-0.7", "0.4"), mpc("1.1", "-0.3"))
    run(mpc("-0.4", "0.35"), mpc("0.05", "0.1"), mpc("0.6", "0.9"))
    run(mpc("0.2", "-0.5"), mpc("2.5", "1.0"), mpc("-0.8", "0.5"))
    run(mpc("0.55", "0.3"), mpc("0.1", "-0.2"), mpc("0.3", "0.4"))
    run(mpf("0.36"), mpf("-0.6"), mpc(0, 1)*mpf("0.6")**0.5)   # the sign twist of v41: r = 0.6, q = r^2, y = -r, zeta = i r^(1/2)
