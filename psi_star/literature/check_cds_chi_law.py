"""L9 question 4: arXiv:2604.20034v1 (Costin-Dunne-Saraeb), (4), (5), (6a), (6b) on p. 5, read from the page image,
the law of chi_0, chi_1 quoted there from Gordon-McIntosh [2, p. 118]. Conventions of (7): q = e^{-alpha}, q_1 = e^{-pi^2/alpha}.
Tested as printed, at real and complex alpha."""
from mpmath import mp, mpf, mpc, exp, sqrt, pi, cosh, quad, inf
mp.dps = 30
def qp_shift(q, n, m):  # (q^{n+1}; q)_m
    r = mpf(1)
    for j in range(m): r *= 1 - q**(n+1+j)
    return r
def chi0(q, N=250): return sum(q**n/qp_shift(q, n, n) for n in range(N))
def chi1(q, N=250): return sum(q**n/qp_shift(q, n, n+1) for n in range(N))
def L(r, a):
    f = lambda x: exp(-mpf(3)/2*a*x*x)*(cosh((3*r-2)*a*x)+cosh((3*r-1)*a*x))/cosh(mpf(3)/2*a*x)
    return quad(f, [0, 1, 3, 10, inf])  # over real x >= 0, as printed (converges for Re alpha > 0)
ok = True
for a in [mpf('0.7'), mpf('1.3'), mpf('2.1'), mpc('1.0', '0.4')]:
    q, q1 = exp(-a), exp(-pi**2/a)
    s5 = sqrt(5); cm = sqrt(pi*(5-s5)/(5*a)); cp = sqrt(pi*(5+s5)/(5*a)); k = sqrt(135*a/(2*pi))
    X0, X1 = chi0(q1**4)-2, chi1(q1**4)
    qs = lambda e: exp(-a*e); q1s = lambda e: exp(-pi**2/a*e)  # q^e, q_1^e through alpha (no branch of a complex power)
    lhs_a = qs(-mpf(1)/120)*(chi0(q)-2)
    rhs_a = -cm*q1s(-mpf(1)/30)*X0 - cp*q1s(mpf(71)/30)*X1 - k*L(mpf(1)/5, 5*a)
    lhs_b = qs(mpf(71)/120)*chi1(q)
    rhs_b = -cp*q1s(-mpf(1)/30)*X0 + cm*q1s(mpf(71)/30)*X1 - k*L(mpf(2)/5, 5*a)
    da, db = abs(lhs_a-rhs_a), abs(lhs_b-rhs_b)
    print(f"alpha={a}: (6a) |diff| {float(da):.1e}, (6b) |diff| {float(db):.1e}")
    ok &= da < 1e-20 and db < 1e-20
print("PASS: (6a), (6b) hold as printed" if ok else "FAIL")
