"""Saddle-point prediction of the growth exponent of F(z) at q -> 1 (Claude Opus, 16 Dec 2026):
kappa1(a) = Re V / (4 pi^2), V = 2 pi i a x - x^2/2 + Li2(-e^(-x)) + pi^2/12, w = e^(-x), w^2 + w = e^(-2 pi i a)
(census3/README, heuristic). At a root of order m the prediction is kappa1(m a mod 1) in the census normalisation."""
from mpmath import mp, mpf, mpc, exp, log, polylog, pi, sqrt, findroot
mp.dps = 30
def kappa1(a):
    a = mpf(a) % 1
    if a > 0.5: a = 1 - a                      # conjugate symmetry
    c = exp(-2j * pi * a)
    w = (-1 + sqrt(1 + 4 * c)) / 2             # branch continuous from the golden ratio at a = 0
    x = -log(w)
    V = 2j * pi * a * x - x**2 / 2 + polylog(2, -w) + pi**2 / 12
    return float(V.real / (4 * pi**2))
def edge():
    return float(findroot(lambda a: kappa1(a), 0.107))
if __name__ == '__main__':
    print('kappa1(0) =', kappa1(0), '(1/240 =', 1/240, ')')
    for a in [1/12, 1/11, 1/10, 1/9, 1/7]: print(a, kappa1(a))
    print('a0 =', edge())
