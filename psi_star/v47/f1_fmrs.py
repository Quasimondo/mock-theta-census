"""Addendum v47: the formal expansion of gen.py against published constants.
   (1) v45: A = 1/2, B = 1/4, one factor, s = i: a_1 = -17 sqrt(3) i/432, a_2 = -4321/124416 (after removing the factor e^(h/24) of the prefactor)
   (2) Folsom-Males-Rolen-Storzer, arXiv:2305.16654v5, Theorem 1.2 (3): for q = i e^(-z) the even part of v1 is
         sum_k (-i)^k QQ^(k^2/2 + k/4)/((QQ^(1/2);QQ)_k (-QQ;QQ)_k),  QQ = e^(-4z),
       with prefactor 1/((QQ^(1/2);QQ)_inf (-QQ;QQ)_inf) = e^(pi^2/(12h) - h/48) (h = 4z, up to exponentially small terms).
       Its two saddles x0 = e^(pi i/6), e^(5 pi i/6) give the exponents -+ V/z, V = i Cl2(pi/3)/8, and the series
         gamma^-(z) = gamma^- (1 + (1/3 + 77 sqrt3/216) i z + (-89449/31104 - 647 sqrt3/648) z^2 + ...),  gamma^- = 1/(2 (3(2 + sqrt3))^(1/4)),
         gamma^+(z) = gamma^+ (1 + (1/3 - 77 sqrt3/216) i z + (-89449/31104 + 647 sqrt3/648) z^2 + ...),  gamma^+ = 1/(2 (3(2 - sqrt3))^(1/4)).
Usage: python3 f1_fmrs.py"""
from mpmath import mp, mpf, mpc, pi, sqrt, exp, log, clsin, nstr
from gen import series
mp.dps = 40
I = mpc(0, 1); Cl = clsin(2, pi/3); s3 = sqrt(3)
r = series(mpf(1)/2, mpf(1)/4, pi*I/2, [(1, 1)], exp(-pi*I/3), 2)
a1 = r["a"][0] - mpf(1)/24; a2 = r["a"][1] - r["a"][0]/24 + mpf(1)/1152
print("(1) v45:  |a_1 + 17 sqrt3 i/432| =", nstr(abs(a1 + 17*s3*I/432), 3), ";  |a_2 + 4321/124416| =", nstr(abs(a2 + mpf(4321)/124416), 3))
print("(2) Folsom-Males-Rolen-Storzer, Theorem 1.2 (3)")
A = mpf(1); B = mpf(1)/4; lam = log(-I); factors = [(1, mpf(1)/2), (-1, mpf(1))]; e1 = -mpf(1)/48
for name, x0, sgn in (("gamma^-", (I + s3)/2, +1), ("gamma^+", (I - s3)/2, -1)):
    r = series(A, B, lam, factors, x0, 2)
    tot = r["Phi0"] + pi**2/12                                  # times 1/h = 1/(4z): the exponent
    lead = r["g0"]/(2*sqrt(r["D"]))*sqrt(I)                    # divided by sqrt(2 pi i/(-z)), see the addendum
    a = r["a"]; c1 = 4*(a[0] + e1); c2 = 16*(a[1] + a[0]*e1 + e1**2/2)
    g = 1/(2*(3*(2 + sgn*s3))**mpf("0.25")); t1 = (mpf(1)/3 + sgn*77*s3/216)*I; t2 = -mpf(89449)/31104 - sgn*647*s3/648
    print(f"   {name}: saddle condition {nstr(abs(r['dPhi']), 3)};  exponent x 4z/V = {nstr((tot/4/(I*Cl/8)).real, 12)};  | |leading constant| - published | = {nstr(abs(abs(lead) - g), 3)}"
          f";  |c_1 - published| = {nstr(abs(c1 - t1), 3)};  |c_2 - published| = {nstr(abs(c2 - t2), 3)}")
