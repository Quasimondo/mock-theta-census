"""Addendum v117: the two-variable function F(T, Y) = sum_n (-T)^n p^n (p;p^2)_n omega_0(Y p^n) behind G'(+-1), after notes by another
model: every identity of the notes checked as an exact power series in p (python-flint, rational coefficients, to p^120).

   omega_0(Y) = sum_s p^(s(s+1)/2) Y^s/(q;q)_s,  q = p^2.   T = t0 p^a, Y = y0 p^m with rational t0, y0 and integers a, m >= 0.
 1. (A) F(T,Y) = F(T,qY) + pY F(pT,pY);   (B) F(T,Y) = omega_0(Y) - pT F(T,pY) + p^2 T F(p^2 T,pY);   G'(eps) = -eps (1-p) F(eps, p)
 2. F_m(T) = F(T,p^m):  (C) F_m(T) = F_(m+2)(T) + p^(m+1) F_(m+1)(pT);  (D), (E) the system for F_0, F_1;  (F) the scalar equation for F_1
 3. (G) the double sum with the denominators 1 + T p^(s+2j+1);  (H) F = sum_r C_r(Y)/(1 + T p^r);  (I) sum_r C_r u^(r-1) = (p;q)_inf omega_0(Yu)/(p u^2;q)_inf
 4. H = (-Tp;p)_inf F:  (J), (K);  the Taylor coefficients h_N(Y), N = 0..5, by the terminating formula (1); h_1 as printed in the note, h_2 with one correction
 5. parity: F = F_e + F_o, H_e = (-pT;q)_inf F_e, H_o = (-qT;q)_inf F_o:  (2) H = (-qT;q)_inf H_e + (-pT;q)_inf H_o;  (3), (4) the coefficients e_N, o_N;
    (5), (6) the coupled system, and its form on the coefficients
 6. the decomposition F_1 = Omega_1 U + Omega_0 V into two series with polynomial coefficients

python3 family.py        (about a minute)
"""
import os, sys
from fractions import Fraction as Fr
from flint import fmpq_series, fmpq, ctx
N = 120; ctx.cap = N
p = fmpq_series([0, 1]); one = fmpq_series([1]); zero = fmpq_series([0])
def P(e): return p**e if 0 <= e < N else zero
def Q(c): return fmpq(c.numerator, c.denominator)
invq = [one]                                    # 1/(q;q)_s
for s in range(1, 2*N + 2): invq.append(invq[-1]/(one - p**(2*s)) if 2*s < N else invq[-1])
oddp = [one]
for n in range(N + 2): oddp.append(oddp[-1]*(one - p**(2*n + 1)) if 2*n + 1 < N else oddp[-1])
pinf = oddp[-1]
def omega0(y0, m, par=None):                    # omega_0(y0 p^m); par = 0, 1: even or odd part in Y
    tot = zero; s = 0
    while s*(s + 1)//2 + s*m < N:
        if par is None or s % 2 == par: tot += Q(Fr(y0)**s)*P(s*(s + 1)//2 + s*m)*invq[s]
        s += 1
    return tot
def F(t0, a, y0, m, par=None):                  # F(t0 p^a, y0 p^m)
    tot = zero; n = 0
    while n*(a + 1) < N:
        tot += Q((-Fr(t0))**n)*P(n*(a + 1))*oddp[n]*omega0(y0, m + n, par); n += 1
    return tot
def eq(x, y): return all(x[i] == y[i] for i in range(N))
def poch(t0, a, step, n=None):                  # (-t0 p^a; p^step)_n as a series in p  (a >= 1)
    r = one; i = 0
    while a + step*i < N and (n is None or i < n): r = r*(one + Q(Fr(t0))*p**(a + step*i)); i += 1
    return r
samples = [(Fr(1), 0, Fr(1), 1), (Fr(-1), 0, Fr(1), 1), (Fr(2, 3), 0, Fr(-5, 7), 0), (Fr(-3, 2), 1, Fr(4, 3), 2), (Fr(1), 0, Fr(1), 0)]
ok = True
def report(name, good):
    global ok
    ok = ok and good; print("   %-60s %s" % (name, "holds" if good else "FAILS"))
print("1. the two equations and the specialisation")
report("(A)", all(eq(F(t, a, y, m), F(t, a, y, m + 2) + Q(y)*P(m + 1)*F(t, a + 1, y, m + 1)) for t, a, y, m in samples))
report("(B)", all(eq(F(t, a, y, m), omega0(y, m) - Q(t)*P(a + 1)*F(t, a, y, m + 1) + Q(t)*P(a + 2)*F(t, a + 2, y, m + 1)) for t, a, y, m in samples))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v115"))
from common import Gprime_series
Gs = Gprime_series(N); ctx.cap = N
report("G'(eps) = -eps (1-p) F(eps, p)", all(all(int(Gs[e][i]) == ((-e)*(one - p)*F(Fr(e), 0, Fr(1), 1))[i] for i in range(N)) for e in (1, -1)))
print("2. the orbit Y = p^m")
Fm = lambda m, t, a: F(t, a, Fr(1), m)
Om = lambda m: omega0(Fr(1), m)
Ts = [(Fr(1), 0), (Fr(-1), 0), (Fr(2, 3), 0), (Fr(-3, 2), 1)]
report("(C), m = 0..3", all(eq(Fm(m, t, a), Fm(m + 2, t, a) + P(m + 1)*Fm(m + 1, t, a + 1)) for t, a in Ts for m in range(4)))
report("(D)", all(eq(Fm(0, t, a), Om(0) - Q(t)*P(a + 1)*Fm(1, t, a) + Q(t)*P(a + 2)*Fm(1, t, a + 2)) for t, a in Ts))
report("(E)", all(eq(Fm(1, t, a), Om(1) - Q(t)*P(a + 1)*Fm(0, t, a) + Q(t)*P(a + 2)*Fm(1, t, a + 1) + Q(t)*P(a + 2)*Fm(0, t, a + 2) - Q(t)*P(a + 3)*Fm(1, t, a + 3)) for t, a in Ts))
def lhsF(t, a):
    T = Q(t)*P(a) if a > 0 else Q(t)*one
    return ((one - p**2*T*T)*Fm(1, t, a) - p**2*T*Fm(1, t, a + 1) + p**3*(one + p**2)*T*T*Fm(1, t, a + 2) + p**3*T*Fm(1, t, a + 3) - p**6*T*T*Fm(1, t, a + 4), T)
report("(F)", all(eq(lhsF(t, a)[0], Om(1) + (p**2 - p)*lhsF(t, a)[1]*Om(0)) for t, a in Ts))
print("3. the partial fractions")
def Cr(r, y0, m):
    tot = zero
    for j in range(0, (r - 1)//2 + 1):
        s = r - 2*j - 1
        tot += Q(Fr(y0)**s)*P(s*(s + 1)//2 + j + s*m)*invq[s]*invq[j]
    return pinf*tot
def lam(t0, a, r): return one/(one + Q(Fr(t0))*p**(a + r)) if a + r < N else one
goodG = True; goodH = True
for t, a, y, m in samples:
    g = zero
    for s in range(0, 40):
        for j in range(0, N):
            e = s*(s + 1)//2 + j + s*m
            if e >= N: break
            g += Q(Fr(y)**s)*P(e)*invq[s]*invq[j]*lam(t, a, s + 2*j + 1)
    goodG = goodG and eq(F(t, a, y, m), pinf*g)
    h = sum((Cr(r, y, m)*lam(t, a, r) for r in range(1, 2*N)), zero)
    goodH = goodH and eq(F(t, a, y, m), h)
report("(G)", goodG); report("(H)", goodH)
goodI = True
for y, m, u0, b in ((Fr(1), 1, Fr(1), 1), (Fr(-5, 7), 0, Fr(3, 2), 2)):            # u = u0 p^b
    lhs = sum((Cr(r, y, m)*Q(u0**(r - 1))*P(b*(r - 1)) for r in range(1, N + 2)), zero)
    den = one; i = 0
    while 1 + 2*b + 2*i < N: den = den*(one - Q(u0*u0)*p**(1 + 2*b + 2*i)); i += 1
    goodI = goodI and eq(lhs, pinf*omega0(y*u0, m + b)/den)
report("(I)", goodI)
print("4. H = (-Tp;p)_inf F")
Hf = lambda t, a, y, m: poch(t, a + 1, 1)*F(t, a, y, m)
report("(J)", all(eq(Hf(t, a, y, m), Hf(t, a, y, m + 2) + Q(y)*P(m + 1)*(one + Q(t)*P(a + 1))*Hf(t, a + 1, y, m + 1)) for t, a, y, m in samples))
report("(K)", all(eq(Hf(t, a, y, m), poch(t, a + 1, 1)*omega0(y, m) - Q(t)*P(a + 1)*Hf(t, a, y, m + 1) + Q(t)*P(a + 2)*(one + Q(t)*P(a + 1))*(one + Q(t)*P(a + 2))*Hf(t, a + 2, y, m + 1)) for t, a, y, m in samples))
def cn(n, y, m, par=None): return Q(Fr(-1)**n)*P(n)*oddp[n]*omega0(y, m + n, par)            # [T^n] F
def ppoch(n):                                    # (p;p)_n
    r = one
    for i in range(1, n + 1): r = r*(one - p**i)
    return r
def qpoch(n): return one/invq[n]
def neg_poch(Nn, n, base):                       # (x^(-N); x)_n for x = p^base, times p^(base N n) to stay a power series; returns (series, shift)
    r = one
    for i in range(n): r = r*(p**(base*(Nn - i)) - one)
    return r                                     # = (x^-N;x)_n * x^(N n - n(n-1)/2) ; the missing power is put in by the caller
goodh = True
for y, m in ((Fr(1), 1), (Fr(-5, 7), 0)):
    for Nn in range(0, 6):
        direct = sum((cn(n, y, m)*P((Nn - n)*(Nn - n + 1)//2)/ppoch(Nn - n) for n in range(Nn + 1)), zero)
        # formula (1): p^(N(N+1)/2)/(p;p)_N sum_n (p^-N;p)_n (p;q)_n p^n omega_0(Y p^n); (p^-N;p)_n = neg_poch * p^(-(N n - n(n-1)/2))
        form = sum((neg_poch(Nn, n, 1)*oddp[n]*P(Nn*(Nn + 1)//2 + n - (Nn*n - n*(n - 1)//2))*omega0(y, m + n) for n in range(Nn + 1)), zero)/ppoch(Nn)
        goodh = goodh and eq(direct, form)
report("(1) h_N, N = 0..5", goodh)
y, m = Fr(-5, 7), 0
h1 = cn(0, y, m)*p/(one - p) + cn(1, y, m); h2 = cn(0, y, m)*p**3/((one - p)*(one - p**2)) + cn(1, y, m)*p/(one - p) + cn(2, y, m)
report("h_1 as printed", eq(h1, p/(one - p)*omega0(y, m) - p*(one - p)*omega0(y, m + 1)))
report("h_2, corrected: middle term -p^2 omega_0(pY)", eq(h2, p**3/((one - p)*(one - p**2))*omega0(y, m) - p**2*omega0(y, m + 1) + p**2*(one - p)*(one - p**3)*omega0(y, m + 2)))
misprint = not eq(h2, p**3/((one - p)*(one - p**2))*omega0(y, m) - p**2*(one - p)*omega0(y, m + 1) + p**2*(one - p)*(one - p**3)*omega0(y, m + 2))
print("   h_2 as printed in the note (middle term -p^2 (1-p) omega_0(pY)):".ljust(64), "does not hold, as expected" if misprint else "HOLDS, UNEXPECTED"); ok = ok and misprint
print("5. the parity split")
He = lambda t, a, y, m: poch(t, a + 1, 2)*F(t, a, y, m, 0)
Ho = lambda t, a, y, m: poch(t, a + 2, 2)*F(t, a, y, m, 1)
report("(2)", all(eq(Hf(t, a, y, m), poch(t, a + 2, 2)*He(t, a, y, m) + poch(t, a + 1, 2)*Ho(t, a, y, m)) for t, a, y, m in samples))
report("(5)", all(eq(He(t, a, y, m), He(t, a, y, m + 2) + Q(y)*P(m + 1)*(one + Q(t)*P(a + 1))*Ho(t, a + 1, y, m + 1)) for t, a, y, m in samples))
report("(6)", all(eq(Ho(t, a, y, m), Ho(t, a, y, m + 2) + Q(y)*P(m + 1)*He(t, a + 1, y, m + 1)) for t, a, y, m in samples))
def eN(Nn, y, m): return sum((cn(n, y, m, 0)*P((Nn - n)**2)*invq[Nn - n] for n in range(Nn + 1)), zero)
def oN(Nn, y, m): return sum((cn(n, y, m, 1)*P((Nn - n)*(Nn - n + 1))*invq[Nn - n] for n in range(Nn + 1)), zero) if Nn >= 0 else zero
good3 = True; good4 = True; goodc = True
for y, m in ((Fr(1), 1), (Fr(-5, 7), 0)):
    for Nn in range(0, 6):
        f3 = sum((neg_poch(Nn, n, 2)*oddp[n]*P(Nn*Nn + 2*n - 2*(Nn*n - n*(n - 1)//2))*omega0(y, m + n, 0) for n in range(Nn + 1)), zero)*invq[Nn]
        f4 = sum((neg_poch(Nn, n, 2)*oddp[n]*P(Nn*(Nn + 1) + n - 2*(Nn*n - n*(n - 1)//2))*omega0(y, m + n, 1) for n in range(Nn + 1)), zero)*invq[Nn]
        good3 = good3 and eq(eN(Nn, y, m), f3); good4 = good4 and eq(oN(Nn, y, m), f4)
        goodc = goodc and eq(eN(Nn, y, m) - eN(Nn, y, m + 2), Q(y)*P(Nn + 1 + m)*(oN(Nn, y, m + 1) + oN(Nn - 1, y, m + 1)))
        goodc = goodc and eq(oN(Nn, y, m) - oN(Nn, y, m + 2), Q(y)*P(Nn + 1 + m)*eN(Nn, y, m + 1))
report("(3) e_N, N = 0..5", good3); report("(4) o_N, N = 0..5", good4); report("the system on the coefficients", goodc)
print("6. F_1(T) = Omega_1 U(T) + Omega_0 V(T) with U, V in Z[p][[T]]:  a_n = X_n a_0 + Y_n a_(-1),  L U = 1,  L V = (p^2 - p) T")
X = {-1: zero, 0: one}; Yv = {-1: one, 0: zero}
for n in range(-1, N):
    X[n + 2] = X[n] - P(n + 2)*X[n + 1]; Yv[n + 2] = Yv[n] - P(n + 2)*Yv[n + 1]
def UV(t0, a, C):
    tot = zero; n = 0
    while n*(a + 1) < N:
        tot += Q((-Fr(t0))**n)*P(n*(a + 1))*oddp[n]*C[n]; n += 1
    return tot
def Lop(fun, t, a):
    T = Q(t)*P(a) if a > 0 else Q(t)*one
    return (one - p**2*T*T)*fun(t, a) - p**2*T*fun(t, a + 1) + p**3*(one + p**2)*T*T*fun(t, a + 2) + p**3*T*fun(t, a + 3) - p**6*T*T*fun(t, a + 4), T
report("F_1 = Omega_1 U + Omega_0 V", all(eq(Fm(1, t, a), Om(1)*UV(t, a, X) + Om(0)*UV(t, a, Yv)) for t, a in Ts))
report("L U = 1", all(eq(Lop(lambda t, a: UV(t, a, X), t, a)[0], one) for t, a in Ts))
report("L V = (p^2 - p) T", all(eq(Lop(lambda t, a: UV(t, a, Yv), t, a)[0], (p**2 - p)*Lop(lambda t, a: UV(t, a, Yv), t, a)[1]) for t, a in Ts))
print("   U(T) = %s" % " + ".join("(%s) T^%d" % (str(Q(Fr(-1)**n)*P(n)*oddp[n]*X[n]).split(' + O')[0][:60], n) for n in range(4)))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
