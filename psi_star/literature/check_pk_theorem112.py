"""Punia-Kumar Theorem 1.12: sigma(1/q) against the printed right-hand side at primitive odd roots of unity; the ratio is 2. Opus, 6 Dec 2026."""
from mpmath import mp, mpc, expj, nstr, pi
mp.dps = 30
def sig(q, L):  # Cohen (1.8) of BLR: sigma = 1 + sum (-1)^n q^{n+1}(q)_n
    s = mpc(1); p = mpc(1)
    for n in range(L): s += (-1)**n*q**(n+1)*p; p *= 1-q**(n+1)
    return s
def sstarC_odd(q, L):  # Cohen sigma*(q) = -2 sum q^{n+1}(q^2;q^2)_n (BLR (1.11))
    s = mpc(0); p = mpc(1)
    for n in range(L): s += q**(n+1)*p; p *= 1-q**(2*n+2)
    return -2*s
for Nn, a in ((5, 1), (7, 3), (9, 2)):
    q = expj(2*pi*a/Nn); L = 4*Nn
    A = mpc(0); p = mpc(1)
    for n in range(1, L): A += p*q**(3*n); p *= 1-q**(2*n)
    R = q/(1-q)*(1-A)
    # PK (1.17) second: sigma*_PK(q) = -sum (q;q^2)_n at odd roots
    B = mpc(0); p = mpc(1)
    for n in range(L): B += p; p *= 1-q**(2*n+1)
    print(Nn, a, "sigma(1/q)=", nstr(sig(1/q, L), 8), " R=", nstr(R, 8), " ratio", nstr(sig(1/q, L)/R, 8),
          " | -sigma*_C(q)=", nstr(-sstarC_odd(q, L), 8), " | 2*sum(q;q^2)_n=", nstr(2*B, 8), " | sigma*_PK via (1.15) at q:", nstr(-q/(1-q)*(1-A), 8))
