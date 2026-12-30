# ST1 (2206.15137v4) Cor. 3.6: F_{n+1}(cos pi w|q) = e^{-pi i n w} 1phi1(q^{-n};0;q,e^{2pi i w}q) (-1)^n q^{n(n+1)/2}/(q)_n.
# Claim: with e^{2 pi i w} = W q^{n+1}, the 1phi1 factor tends to N(Wq) = sum q^{j^2}(Wq)^j/(q)_j as n -> infinity.
# 1phi1(a;b;q,z) = sum (a)_j/(b,q)_j (-1)^j q^{j(j-1)/2} z^j (Gasper-Rahman).
from mpmath import mp, mpf, mpc, qp, exp
mp.dps = 30
q = mpf('0.4')*exp(0.25j); W = mpc('0.7', '-0.5')
def phi11(a, z, J=400):
    return sum(qp(a, q, j)/qp(q, q, j)*(-1)**j*q**(j*(j-1)/2)*z**j for j in range(J))
N = lambda u: sum(q**(j*j)*u**j/qp(q, q, j) for j in range(200))
for n in (5, 10, 20, 40, 80):
    v = phi11(q**(-n), W*q**(n+1)*q)
    print(n, mp.nstr(abs(v - N(W*q)), 3))
