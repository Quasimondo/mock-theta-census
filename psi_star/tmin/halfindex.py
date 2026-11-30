# T4 of docs/related-tmin.md: the half-index of T_min as a function of its fugacity is R(w) = sum w^n q^{n^2}/(q;q)_n, and
#   h(z) = [j(-qz; q)/j(z; q)] R(q/z),   j(x; q) = (x;q)_inf (q/x;q)_inf (q;q)_inf,
# solves the homogeneous q-difference equation of the family, h(z) = z q h(zq) + z q^2 h(z q^2).
# Special points: z = 1: R(q) = H(q);  z = q: R(1) = G(q)  (the two Lee-Yang characters; nu = -1, +1);
# z = -q^{1/2}: R(-q^{1/2}) (the superconformal point nu = 0);  z = -1, -q: R(-q), R(-1) (the sign twist).
from mpmath import *
mp.dps = 30
def R(w, q):
    s = mpc(0); n = 0; den = mpc(1)
    while True:
        t = w**n*q**(n*n)/den; s += t; n += 1; den *= 1 - q**n
        if abs(t) < mpf(10)**(-40) and n > 5: return s
def j(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
def h(z, q): return j(-q*z, q)/j(z, q)*R(q/z, q)
print("1. h(z) - z q h(zq) - z q^2 h(z q^2)")
for z, q in ((mpc(0.7, 0.4), mpc(0.2, 0.3)), (mpc(-1.3, 0.2), mpc(-0.35, 0.1)), (mpc(0.3, -1.1), mpf("0.4"))):
    print(f"  z = {nstr(z, 3)}, q = {nstr(q, 3)}:  {nstr(abs(h(z, q) - z*q*h(z*q, q) - z*q*q*h(z*q*q, q)), 3)}   (|h| = {nstr(abs(h(z, q)), 5)})")
q = mpf("0.3")
G = 1/(qp(q, q**5)*qp(q**4, q**5)); H = 1/(qp(q**2, q**5)*qp(q**3, q**5))
print(f"2. q = 0.3:  |R(q) - H(q)| = {nstr(abs(R(q, q) - H), 3)},  |R(1) - G(q)| = {nstr(abs(R(1, q) - G), 3)}")
print(f"   R(-q^(1/2)) = {nstr(R(-sqrt(q), q), 15)},  R(-q) = {nstr(R(-q, q), 15)},  R(-1) = {nstr(R(-1, q), 15)}")
