# AJO (Duke 2001) Theorems 6, 7 vs Cohen's sigma.
# M1(q) = q*sigma(q^24), M2(q) = q^-1*sigma*(q^24)/2 (compare AJO (1.5), (1.8) with Zagier (6)).
# Thm 6 LHS: -2 e^{t/24} sum_n (e^-t; e^-2t)_n ; expected = e^{t/24} sigma*(e^-t) = -e^{t/24} sigma(e^t) (Cohen exercise (1.14) at q=1, Zagier's formal identity)
# Thm 7 LHS: -2 e^{-t/24} sum_n prod_{k<=n}(1+(-1)^k e^{-kt}) = -2 e^{-t/24} sum_n (Q;Q)_n with Q=-e^-t;
#   expected = e^{-t/24} sigma(-e^-t)  by Cohen's exercise (1.13) at the even root -1 (formal version).
import sympy as sp
t=sp.symbols('t'); K=8
def ser(e): return sp.series(e,t,0,K).removeO()
def poch_ser(terms):  # product of series truncated
    p=sp.Integer(1)
    for f in terms: p=sp.expand(ser(p*f))
    return p
# sigma(q) formally at q = xi e^{-t}: 2 sum (-1)^n (q;q)_n  (Zagier (8)); terms O(t^n) only for xi=1
def sigma_at_1(sign):  # sigma(e^{sign*t})
    s=0
    for n in range(K+1):
        s+= (-1)**n*poch_ser([1-sp.exp(sign*k*t) for k in range(1,n+1)])
    return sp.expand(ser(2*s))
lhs6=0
for n in range(K+1):
    lhs6+=poch_ser([1-sp.exp(-(2*k-1)*t) for k in range(1,n+1)])
lhs6=sp.expand(ser(-2*sp.exp(t/24)*lhs6))
exp6=sp.expand(ser(-sp.exp(t/24)*sigma_at_1(+1)))
print("Thm 6 LHS:", lhs6)
print("Thm 6 LHS - (-e^{t/24} sigma(e^t)):", sp.simplify(lhs6-exp6))
print("sigma(e^-t):", sigma_at_1(-1))
