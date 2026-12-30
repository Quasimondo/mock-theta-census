# Partial-fraction form of the little mu-function (Shibukawa-Tsuchimi 2603.03693 Def. 1) as an infinite
# combination of Appell-Lerch sums at x q^i; checks against the definition. mpmath, 30 digits.
from mpmath import mp, mpf, mpc, qp, nsum, inf, exp, pi
mp.dps = 30
q = mpf('0.35')*exp(0.3j)
th = lambda x: qp(x, q)*qp(q/x, q)
def lmu_def(x, y):  # i q^{-1/8} 1psi2(x;0,0;q;1/y)/((x,q)_inf theta(qy)), (x)_n = (x)_inf/(x q^n)_inf
    s = nsum(lambda n: (-1)**n*q**(n*(n-1)/2)*y**(-n)/qp(x*q**n, q), [-inf, inf])
    return 1j*q**(-mpf(1)/8)*s/(qp(q, q)*th(q*y))
def AL(x, y):  # sum_n (-1)^n q^{n(n-1)/2} y^{-n}/(1 - x q^n)
    return nsum(lambda n: (-1)**n*q**(n*(n-1)/2)*y**(-n)/(1 - x*q**n), [-inf, inf])
def lmu_pf(x, y):
    s = nsum(lambda i: (-1)**i*q**(i*(i+1)/2)/qp(q, q, i)*AL(x*q**i, y), [0, inf])
    return 1j*q**(-mpf(1)/8)*s/(qp(q, q)**2*th(q*y))
for x, y in ((mpc('0.37', '0.21'), mpc('-0.6', '0.45')), (mpc('1.3', '-0.4'), mpc('0.25', '0.8'))):
    a, b = lmu_def(x, y), lmu_pf(x, y)
    print('x =', x, 'y =', y, ' def =', mp.nstr(a, 20), ' pf =', mp.nstr(b, 20), ' |diff| =', mp.nstr(abs(a-b), 3))
