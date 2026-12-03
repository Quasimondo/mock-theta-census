"""Addendum v109: the kernel function omega has a modular double.

b^2 = x with Im x > 0, q = e(x), qd = e(-1/x) (both of modulus < 1), c_b = i(b + 1/b)/2,
    Phi_b(y) = (-q^{1/2} e^{2 pi b y}; q)_inf / (-qd^{1/2} e^{2 pi y/b}; qd)_inf      (Faddeev's quantum dilogarithm),
    omega(Y; q) = sum_{s >= 0} q^{s^2/4} Y^s/(q)_s,   E, O its even and odd parts.
Observation M17:
    Z(u) := int_C Phi_b(y) e^{-pi i y^2/2 + 2 pi i u y} dy
          = -i b e^{-pi i c_b^2/2 + 2 pi i u c_b} ((q)_inf/(qd)_inf) * [E E~ + E O~ + O E~ - O O~],
    the first factors at Y = i q^{1/4} e^{-2 pi u b} and nome q, the second at Y~ = -i qd^{1/4} e^{-2 pi u/b} and nome qd;
    C runs from infinity e^{i(pi - phi)} through a point below c_b to infinity e^{i phi}.
 1. the integral against the sum of the residues at the poles y = c_b + i(m b + n/b), m, n >= 0;
 2. the sum of residues against the closed form with the four products of even and odd parts;
 3. the identity behind the kernels of k = 2 on the positive side (order 200, n <= 12):
        H_n(2,1;0;q) = E(r) E(-q^{n+1}) + O(r) O(-q^{n+1}),   r = q^{1/2};      q^{1/4} H_n(2,2;0;q) = O(1) E(-q^{n+1}) + E(1) O(-q^{n+1}).

python3 double.py      (a minute; needs mpmath, python-flint)
"""
import mpmath as mp
mp.mp.dps = 30
I = mp.mpc(0, 1)
def setup(x):
    b = mp.sqrt(x); q = mp.exp(2*mp.pi*I*x); qd = mp.exp(-2*mp.pi*I/x)
    return b, q, qd, I*(b + 1/b)/2
def Phi(y, b, q, qd):
    sq = mp.exp(mp.pi*I*b*b); sqd = mp.exp(-mp.pi*I/(b*b))          # q^{1/2}, qd^{1/2}
    return mp.qp(-sq*mp.exp(2*mp.pi*b*y), q)/mp.qp(-sqd*mp.exp(2*mp.pi*y/b), qd)
def Zint(u, x, phi=mp.pi/7, L=9):
    b, q, qd, cb = setup(x)
    f = lambda y: Phi(y, b, q, qd)*mp.exp(-mp.pi*I*y*y/2 + 2*mp.pi*I*u*y)
    left = lambda s: f(-s*mp.exp(-I*phi))*(-mp.exp(-I*phi))         # y = -s e^{-i phi}, s from L to 0
    right = lambda s: f(s*mp.exp(I*phi))*mp.exp(I*phi)
    return -mp.quad(left, mp.linspace(0, L, 19)) + mp.quad(right, mp.linspace(0, L, 19))
def Zres(u, x, M=40):
    b, q, qd, cb = setup(x)
    qi, qdi = mp.qp(q), mp.qp(qd)
    tot = mp.mpc(0)
    for m in range(M):
        pm = mp.qp(q, q, m)
        for n in range(M):
            y = cb + I*(m*b + n/b)
            res = -(b/(2*mp.pi))*qi/(pm*qdi)*(-1)**n*qd**(mp.mpf(n*(n + 1))/2)/mp.qp(qd, qd, n)
            tot += res*mp.exp(-mp.pi*I*y*y/2 + 2*mp.pi*I*u*y)
    return 2*mp.pi*I*tot
def parts(Y, q, quarter):
    """E, O of omega(Y; q) = sum q^{s^2/4} Y^s/(q)_s; quarter = a fixed fourth root of q"""
    E = O = mp.mpc(0)
    for s in range(0, 60):
        t = quarter**(s*s)*Y**s/mp.qp(q, q, s)
        if s % 2 == 0: E += t
        else: O += t
    return E, O
def Zclosed(u, x):
    b, q, qd, cb = setup(x)
    q4 = mp.exp(mp.pi*I*b*b/2); qd4 = mp.exp(-mp.pi*I/(2*b*b))
    E, O = parts(I*q4*mp.exp(-2*mp.pi*u*b), q, q4); Ed, Od = parts(-I*qd4*mp.exp(-2*mp.pi*u/b), qd, qd4)
    pref = -I*b*mp.exp(-mp.pi*I*cb*cb/2 + 2*mp.pi*I*u*cb)*mp.qp(q)/mp.qp(qd)
    return pref*(E*Ed + E*Od + O*Ed - O*Od)
print("1., 2. Observation M17")
ok = True
for x, u in ((mp.mpc(0.9, 0.5), mp.mpc(0.2, 0.1)), (mp.mpc(1.3, 0.8), mp.mpc(-0.15, 0.25)), (mp.mpc(0.6, 0.4), mp.mpc(0.0, 0.0))):
    zi, zr, zc = Zint(u, x), Zres(u, x), Zclosed(u, x)
    e1, e2 = abs(zi - zr), abs(zr - zc)
    ok = ok and e1 < mp.mpf(10)**(-15) and e2 < mp.mpf(10)**(-22)
    print("   x = %s, u = %s: |Z| = %s; integral - residues: %s; residues - closed form: %s" % (mp.nstr(x, 3), mp.nstr(u, 3), mp.nstr(abs(zi), 5), mp.nstr(e1, 3), mp.nstr(e2, 3)))

print("3. H_n(2, l; 0; q) as bilinear forms in omega (power series in q^{1/4}, to q^200)")
from flint import fmpz_series, ctx
ORD = 200; W4 = 4*ORD + 8            # series in t = q^{1/4}
ctx.cap = W4 + 1
def ser(d):
    co = [0]*(W4 + 1)
    for e, c in d.items():
        if 0 <= e <= W4: co[e] += c
    return fmpz_series(co)
one = ser({0: 1})
po = [one]
for n in range(1, 80): po.append(po[-1]*(one - ser({4*n: 1})))
ipo = [one/p_ for p_ in po]
def gauss(A, B):
    if B < 0 or B > A: return ser({})
    return po[A]*ipo[B]*ipo[A - B]
def om_parts(e4, sign):
    """E, O of omega(sign * q^{e4/4}): sum q^{s^2/4} (sign q^{e4/4})^s/(q)_s"""
    E = ser({}); O = ser({})
    for s in range(0, 80):
        ex = s*s + e4*s
        if ex > W4: break
        t = ser({ex: sign**s})*ipo[s]
        if s % 2 == 0: E = E + t
        else: O = O + t
    return E, O
E1, O1 = om_parts(0, 1); Er, Or = om_parts(2, 1)
ok3 = True
for n in range(0, 13):
    En, On = om_parts(4*(n + 1), -1)
    H1 = sum((ser({4*(m*m + m): 1})*gauss(n + m, 2*m) for m in range(0, n + 1)), ser({}))
    H2 = sum((ser({4*(m*m + m): 1})*gauss(n + m + 1, 2*m + 1) for m in range(0, n + 1)), ser({}))
    c = lambda s_: list(s_.coeffs()) + [0]*(W4 + 1 - len(s_.coeffs()))
    ok3 = ok3 and c(H1)[:4*ORD] == c(Er*En + Or*On)[:4*ORD] and c(ser({1: 1})*H2)[:4*ORD] == c(O1*En + E1*On)[:4*ORD]
print("   n <= 12, both l: %s" % ("hold" if ok3 else "FAIL"))
print("as stated" if ok and ok3 else "FAILURE")
