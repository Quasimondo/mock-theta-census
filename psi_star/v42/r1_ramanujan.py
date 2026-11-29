"""Addendum v42: Theorem 32 and Ramanujan's identity of page 27 of the Lost Notebook
   (as stated in A. Dixit, G. Kumar, The Rogers-Ramanujan dissection of a theta function, arXiv:2411.06412, eq. (1.1)).
   A(a, b)  = sum_m a^(-2m) q^(m^2)/(bq;q)_m,   A1(a, b) = sum_m a^(-2m) q^(m^2+m)/(bq;q)_m,   H(zeta) = sum zeta^n q^(n^2/4)/(q;q)_n,
   R_n = sum_(l < n) b^l/(q;q)_l,   Theta(a) = sum over all integers n of a^n q^(n^2/4).
   (R)  Ramanujan:   A H(ab) + (q^(1/4)/a) A1 H(ab q^(1/2)) = Theta(a)/(bq;q)_inf - (1 - b) sum_(n >= 1) a^n q^(n^2/4) R_n
   (T)  Theorem 32 at y = 1/b, zeta = ab q^(1/2), z = -b a^2, rewritten with R_n:
                     H(abq) F(z) + a q^(1/4) H(ab q^(1/2)) F(zq) = H(ab) + (1 - b) sum_(n >= 1) a^n q^(n^2/4) R_n
   (B)  their sum, a statement about the bilateral series  Bil(a) = A + F(z) - 1 = sum over all integers m of a^(-2m) q^(m^2)/(bq;q)_m:
                     H(ab) Bil(a) + (q^(1/4)/a) H(ab q^(1/2)) Bil(a q^(-1/2)) = Theta(a)/(bq;q)_inf
        (the second bilateral series is A1 + F(z/q) - 1)
   30 digits, random points.
Usage: python3 r1_ramanujan.py"""
from mpmath import mp, mpf, mpc, qp, nstr, exp, log
mp.dps = 30
tol = mpf(10)**(-mp.dps - 10)

def run(q, a, b):
    lq = log(q); qpow = lambda e: exp(e*lq)
    def ser(term):
        s = mpc(0); n = 0
        while True:
            t = term(n); s += t
            if n > 10 and abs(t) < tol: return s
            n += 1
    H = lambda ze: ser(lambda n: ze**n*qpow(mpf(n*n)/4)/qp(q, q, n))
    A = lambda sh: ser(lambda m: a**(-2*m)*q**(m*m + sh*m)/qp(b*q, q, m))
    F = lambda z: ser(lambda n: z**n*q**(n*(n + 1)//2)*qp(1/b, q, n))
    theta = ser(lambda n: (a**n + (a**(-n) if n else 0))*qpow(mpf(n*n)/4))
    Rn = []; s = mpc(0)
    for l in range(400): Rn.append(s); s += b**l/qp(q, q, l)
    tails = ser(lambda n: a**n*qpow(mpf(n*n)/4)*Rn[n] if n else mpc(0))
    z = -b*a*a; h0, h1, h2 = H(a*b), H(a*b*qpow(mpf(1)/2)), H(a*b*q); q4 = qpow(mpf(1)/4)
    eR = abs(A(0)*h0 + q4/a*A(1)*h1 - theta/qp(b*q, q) + (1 - b)*tails)
    eT = abs(h2*F(z) + a*q4*h1*F(z*q) - h0 - (1 - b)*tails)
    eB = abs(h0*(A(0) + F(z) - 1) + q4/a*h1*(A(1) + F(z/q) - 1) - theta/qp(b*q, q))
    print(f"   q = {nstr(q, 4)}, a = {nstr(a, 4)}, b = {nstr(b, 4)}:  (R) {nstr(eR, 3)};  (T) {nstr(eT, 3)};  (B) {nstr(eB, 3)}   (|Theta/(bq)_inf| = {nstr(abs(theta/qp(b*q, q)), 4)})")

print("30 digits")
run(mpc("0.3", "0.2"), mpc("1.1", "-0.3"), mpc("-0.7", "0.4"))
run(mpc("-0.25", "0.3"), mpc("0.6", "0.9"), mpc("0.4", "0.5"))
run(mpc("0.2", "-0.45"), mpc("-0.8", "0.5"), mpc("1.5", "1.0"))
run(mpf("0.2"), mpf(1), mpf(-1))             # a = 1, b = -1: A = f0, A1 = f1 in (R); F(1, -1; q) = 1 + 2 psi0 in (T)
