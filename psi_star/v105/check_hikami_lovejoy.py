# Claude Opus, 6 Dec 2026. Hikami-Lovejoy, Torus knots and quantum modular forms (accepted version, uploaded by Mario Klingemann), Proposition 5.3 / (5.10).
# H_n(k, l; 1; q) of Bringmann-Lovejoy-Rolen (1.1) against Hikami-Lovejoy: C^{(t,m)}_{n-1}(q) from their (5.10)
# (the inverse Bailey transform of the colored-Jones-type sum (5.6)), with t = k, m = l.
import sympy as sp
q = sp.symbols('q')
def qp(n): return sp.prod([1 - q**j for j in range(1, n + 1)])
def gb(A, B):
    if B < 0 or B > A: return 0
    return sp.cancel(qp(A)/(qp(B)*qp(A - B)))
def H(n, k, l, b):
    chi = [1 if l > r else 0 for r in range(1, k)]
    tot = 0
    def rec(i, prev, ns):
        nonlocal tot
        if i == k - 1:
            ns2 = ns + [n]; term = 1; c = 0
            for j in range(1, k):
                c += 2*ns2[j-1] + chi[j-1]
                term *= q**(ns2[j-1]**2 + (1 - b)*ns2[j-1])*gb(ns2[j] - ns2[j-1] + c - b*j, ns2[j] - ns2[j-1])
            tot += term; return
        for v in range(prev, n + 1): rec(i + 1, v, ns + [v])
    rec(0, 0, [])
    return sp.expand(sp.cancel(tot))
def C(nm1, t, m):          # (5.10): C_{n-1} = -q^{n-t} sum_l q^{(t+1)l^2-l}(1-q^{2l})/((q)_{n-l}(q)_{n+l}) sum_{k=-l}^{l-1} (-1)^k q^{-(2t+1)k(k+1)/2+mk}
    n = nm1 + 1
    s = sum(q**((t+1)*L*L - L)*(1 - q**(2*L))/(qp(n - L)*qp(n + L))*sum((-1)**kk*q**sp.Rational(-(2*t+1)*kk*(kk+1), 2)*q**(m*kk) for kk in range(-L, L)) for L in range(0, n + 1))
    return sp.expand(sp.cancel(-q**(n - t)*s))
ok = True; cnt = 0
for k in range(1, 5):
    for l in range(1, k + 1):
        for n in range(1, 6 if k < 4 else 4):
            lhs = H(n, k, l, 1); rhs = sp.expand(q**(k - n)*C(n - 1, k, l))
            ok &= sp.expand(lhs - rhs) == 0; cnt += 1
print('H_n(k, l; 1; q) = q^{k-n} C^{(k,l)}_{n-1}(q):', ok, cnt, 'cases')

