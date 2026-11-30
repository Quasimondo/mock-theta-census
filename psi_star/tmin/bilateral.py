# The family F(z, y; q) = sum_{n>=0} z^n q^{n(n+1)/2} (y;q)_n as one half of a bilateral sum of Nahm type with K = 2:
#   B(z, y) := sum_{n in Z} z^n q^{n(n+1)/2} (y;q)_n = sum_{k in Z} w^k q^{k^2}/(b;q)_k,   w = -1/(z y), b = q/y,
# with (a;q)_{-k} = 1/(a q^{-k};q)_k.  Checks at 30 digits: the two forms; the homogeneous q-difference equation of B
# (for y = -q: B(z) = z q B(zq) + z q^2 B(z q^2), while F has the inhomogeneous term 1); Ramanujan's case
# y = -q, z = 1: B = psi1 + f1/2; the case y = 1: F = 1 and B is the sum of Rogers-Ramanujan type.
from mpmath import *
mp.dps = 30
EPS = mpf(10)**(-40)
def poch(a, q, n):                       # (a;q)_n for n in Z
    if n >= 0:
        r = mpc(1)
        for j in range(n): r *= 1 - a*q**j
        return r
    return 1/poch(a*q**n, q, -n)
def F(z, y, q):
    s = mpc(0); n = 0
    while True:
        t = z**n*q**(n*(n + 1)//2)*poch(y, q, n); s += t; n += 1
        if abs(t) < EPS and n > 8: return s
def Bz(z, y, q):                         # first form
    s = F(z, y, q); k = 1
    while True:
        t = z**(-k)*q**(k*(k - 1)//2)*poch(y, q, -k); s += t; k += 1
        if abs(t) < EPS and k > 8: return s
def Bw(z, y, q):                         # second form
    w = -1/(z*y); b = q/y; s = mpc(0)
    for k in range(-80, 81):
        s += w**k*q**(k*k)/poch(b, q, k)
    return s
print("1. the two forms of B(z, y)")
for z, y, q in ((mpc(0.7, 0.4), mpc(-0.3, 0.5), mpc(0.2, 0.3)), (mpc(-1.3, 0.2), mpc(0.4, -0.7), mpc(-0.35, 0.1)), (mpf(1), -mpf("0.3"), mpf("0.3"))):
    print(f"  z = {nstr(z, 3)}, y = {nstr(y, 3)}, q = {nstr(q, 3)}:  |B_z - B_w| = {nstr(abs(Bz(z, y, q) - Bw(z, y, q)), 3)}")
print("2. y = -q: F(z) - z q F(zq) - z q^2 F(z q^2) = 1,  B(z) - z q B(zq) - z q^2 B(z q^2) = 0")
for z, q in ((mpc(0.7, 0.4), mpc(0.2, 0.3)), (mpc(-1, 0), mpc(-0.35, 0.1))):
    y = -q
    a = F(z, y, q) - z*q*F(z*q, y, q) - z*q*q*F(z*q*q, y, q)
    b = Bz(z, y, q) - z*q*Bz(z*q, y, q) - z*q*q*Bz(z*q*q, y, q)
    print(f"  z = {nstr(z, 3)}, q = {nstr(q, 3)}:  |F-part - 1| = {nstr(abs(a - 1), 3)},  |B-part| = {nstr(abs(b), 3)}")
print("3. Ramanujan's case y = -q, z = 1:  B = psi1 + f1/2")
for q in (mpf("0.3"), mpc(-0.2, 0.4)):
    psi1 = sum(q**(n*(n + 1)//2)*poch(-q, q, n) for n in range(60)); f1 = sum(q**(n*n + n)/poch(-q, q, n) for n in range(60))
    print(f"  q = {nstr(q, 3)}:  |B - psi1 - f1/2| = {nstr(abs(Bz(1, -q, q) - psi1 - f1/2), 3)}")
print("4. y = 1:  F = 1 and B(z, 1) = sum_{k>=0} (-1/z)^k q^{k^2}/(q;q)_k;  at z = -1 this is G(q) = 1/((q;q^5)(q^4;q^5))")
q = mpf("0.3"); G = 1/(qp(q, q**5)*qp(q**4, q**5))
yy = mpf(1) + mpf(10)**(-20)                # y -> 1 (the terms with n < 0 have the limit 1/(q;q)_k)
print(f"  |F - 1| = {nstr(abs(F(-1, 1, q) - 1), 3)},  |B(-1, y -> 1) - G(q)| = {nstr(abs(Bz(-1, yy, q) - G), 3)}  (y = 1 + 1e-20)")
