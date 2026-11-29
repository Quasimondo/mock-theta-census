"""Addendum v41: the two scalar laws of the sign twist, 20 digits, three tau above the axis.
   mu_+ = A3 u - r B1 v,  mu_- = A2 u + r A1 v   (single sums: t1_series.py);   rows m_+ = (A3, -r B1), m_- = (A2, r A1);   n_± = m_± N
   lambda_+ = e^(pi i/4) tau^(-1/2) (rt/r)^(1/6),   lambda_- = e^(3 pi i/4) tau^(-1/2) (rt/r)^(1/6)     (r = e^(pi i tau), rt = e^(-pi i/tau))
   checks:  m_± M = lambda_± m_±(-1/tau);   mu_± = n_± + lambda_± mu_±(rt);   lambda_± lambda_±' = ±1;   mu_- = (n_- + lambda_- n_-')/2;
            the single sums against m_± w, numerically.
Usage: python3 t2_laws.py [digits]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v39"))
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, qp
from twist import uv, NM, nahm, PP, PM, I
mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 20
res = lambda v: max(abs(x) for x in v)

def rows(tau):
    r = exp(pi*I*tau)
    return matrix([[nahm(r, PP, 3), -r*nahm(r, PM, 1)]]), matrix([[nahm(r, PM, 3), r*nahm(r, PP, 1)]])
def lam(tau):
    c = exp(-pi*I/(6*tau))*exp(-pi*I*tau/6)/sqrt(tau)
    return exp(pi*I/4)*c, exp(3*pi*I/4)*c
def single(r, eps):
    s = T = mpc(0); n = 0
    while abs(r)**(n*(n + 1)//2) > mpf(10)**(-mp.dps - 8):
        T += (-r)**n/qp(r*r, r*r, n); s += eps[n % 4]*r**(n*(n + 1)//2)*T; n += 1
    return s

print(f"{mp.dps} digits")
for tau in (mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc("0.9", "0.5")):
    N, M = NM(tau); N2, M2 = NM(-1/tau); r = exp(pi*I*tau); rt = exp(-pi*I/tau)
    w = uv(r); wt = uv(rt); mrow = rows(tau); mrow2 = rows(-1/tau); L = lam(tau); L2 = lam(-1/tau)
    print(f"   tau = {nstr(tau, 3)}:")
    for k, name, eps, sg in ((0, "+", PM, 1), (1, "-", PP, -1)):
        mu = (mrow[k]*w)[0]; mut = (mrow2[k]*wt)[0]; n = (mrow[k]*N)[0]; n2 = (mrow2[k]*N2)[0]
        line = (f"      mu_{name} = {nstr(mu, 15)};  |single sum - mu| {nstr(abs(single(r, eps) - mu), 3)};  |m M - lambda m'| {nstr(res(mrow[k]*M - L[k]*mrow2[k]), 3)};"
                f"  |mu - n - lambda mu'| {nstr(abs(mu - n - L[k]*mut), 3)};  |lambda lambda' - ({sg})| {nstr(abs(L[k]*L2[k] - sg), 3)}")
        if k == 1: line += f";  |mu_- - (n_- + lambda_- n_-')/2| {nstr(abs(mu - (n + L[k]*n2)/2), 3)}"
        print(line)
