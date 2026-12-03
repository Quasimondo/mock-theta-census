"""Addendum v111, Observation M20: the regularised sums U_mu of v89 at the lattice points.

    U_mu = K_1 - (z d_z + lam(-mu z) - lam(mu) + 1/2) R_mu        (v89; R_mu, K_1 from the class Reg of ../v90/connection.py)
 0. sanity: U_mu at mu = Q^(1/2), -1 against the solutions Ghat^(2), Ghat^(3) of v86 at a general z;  U_(mu Q) = U_mu
 1. at z = -1, -1/Q: U_mu misses the lattice values u_0, u_(-1) for a general direction; the average of U_mu and U_(Q/mu) takes them

python3 average.py        (mpmath, 30 digits; the derivative z d_z is a five-point difference quotient, so about 24 digits; 3 minutes)
"""
import os, mpmath as mp
from mpmath import mpc, exp
here = os.path.dirname(os.path.abspath(__file__))
ns = {}; exec(open(os.path.join(here, "..", "v110", "family.py")).read().split("\nok = True\n")[0], ns)
Setup, I, H = ns["Setup"], ns["I"], ns["H"]
n2 = {}; exec(open(os.path.join(here, "..", "v90", "connection.py")).read().split("\nclass Side:")[0], n2)
Reg, lamq = n2["Reg"], n2["lamq"]
mp.mp.dps = 30
ok = True
for x in (mpc(0.9, 0.5), mpc(0.3, 0.8)):
    S = Setup(x); Q = S.Q; us = S.lattice_values(6); Rg = Reg(Q); r = exp(S.lq/2)
    def U(z, mu):
        R = lambda w: Rg.R(w, mu)
        return Rg.K1(z, mu) - (Rg.zd(R, z) + (lamq(-mu*z, Q) - lamq(mu, Q) + H)*R(z))
    zg = mpc(0.7, -0.4); mu0 = mpc(0.4, 0.9)**2*r
    e0 = max(abs(U(zg, r) - S.G_direct(zg, 2)), abs(U(zg, mpc(-1)) - S.G_direct(zg, 3))); e0b = abs(U(zg, mu0*Q) - U(zg, mu0))
    ok = ok and max(e0, e0b) < mp.mpf(10)**(-20)
    print("x = %s:  0. U at mu = Q^(1/2), -1 against Ghat^(2), Ghat^(3): %s;  U_(mu Q) - U_mu: %s" % (mp.nstr(x, 3), mp.nstr(e0, 3), mp.nstr(e0b, 3)))
    for d in (mpc(0.4, 0.9), mpc(-0.8, 0.3)):
        mu = d*d*r; mup = Q/mu
        for m in (0, 1):
            z = -Q**(-m); a = U(z, mu); c = U(z, mup); e = abs((a + c)/2 - us[m])
            ok = ok and abs(a - us[m]) > mp.mpf(10)**(-6) and e < mp.mpf(10)**(-20)
            print("   1. mu = d^2 Q^(1/2), d = %s, z = -Q^(-%d): |U_mu - u| = %s, |U_(Q/mu) - u| = %s, |average - u| = %s" % (mp.nstr(d, 3), m, mp.nstr(abs(a - us[m]), 4), mp.nstr(abs(c - us[m]), 4), mp.nstr(e, 3)), flush=True)
print("as stated" if ok else "FAILURE")
