# Shibukawa-Tsuchimi, SIGMA 19 (2023) 014 (arXiv:2206.15137v4). Read on page images 30 Dec 2026:
# Definition 1.1 (p. 5): mu(u,v;alpha) = e^{pi i alpha(u-v)}/theta11(v) * sum_n (-1)^n e^{2 pi i (n+1/2) v} q^{n(n+1)/2} (e^{2pi i u} q^{n+1})_inf/(e^{2pi i u} q^{n-alpha+1})_inf
# (1.33) statement (p. 7): mu(u,v;k) = e^{-pi i (k-1)(u-v-tau)} sum_{j<k} (-1)^{k-1-j} q^{(k-1-j)^2/2}/((q)_j (q)_{k-1-j}) mu(u - j tau, v)
# end of the proof (p. 14): the same with e^{+pi i (k-1)(u-v+tau)}.  mu(u,v) = mu(u,v;1) (Zwegers).
from mpmath import mp, mpc, exp, pi, qp
mp.dps = 30
tau = mpc(0.13, 0.25); q = exp(2j*pi*tau)
def th11(z):  # Zwegers' theta = sum_{nu in 1/2+Z} e^{pi i nu^2 tau + 2 pi i nu (z+1/2)}
    return sum(exp(pi*1j*(n+0.5)**2*tau + 2j*pi*(n+0.5)*(z+0.5)) for n in range(-40, 40))
def mu(u, v, k):  # Definition 1.1 at alpha = k (positive integer): ratio of q-products = 1/prod_{l<k}(1 - x q^{n-l})
    x = exp(2j*pi*u); s = 0
    for n in range(-40, 40):
        p = 1
        for l in range(k): p *= 1 - x*q**(n-l)
        s += (-1)**n*exp(2j*pi*(n+0.5)*v)*q**(n*(n+1)/mpc(2))/p
    return exp(pi*1j*k*(u-v))/th11(v)*s
u, v = mpc(0.31, 0.07), mpc(-0.22, 0.11)
for k in (2, 3, 4):
    S = sum((-1)**(k-1-j)*q**((k-1-j)**2/mpc(2))/(qp(q, q, j)*qp(q, q, k-1-j))*mu(u-j*tau, v, 1) for j in range(k))
    lhs = mu(u, v, k)
    print("k=%d |lhs - printed (1.33)| = %.2e   |lhs - end of proof| = %.2e" % (k, abs(lhs - exp(-pi*1j*(k-1)*(u-v-tau))*S), abs(lhs - exp(pi*1j*(k-1)*(u-v+tau))*S)))
