"""Addendum v122: a check of the certificate prove_v121_inequalities.py (written by another model) with other code.

  python3 check_certificate.py        (about five minutes)

 1. The enclosures of g1, g2 at grid nodes against two other evaluations: the closed forms with mpmath's polylog
    (30 digits) at 400 random nodes of the grids used, and quadrature of the defining integrals at 12 nodes.
 2. The elementary inequalities of the argument on samples: D(u) <= -log(su) + su/2; log|1 -+ e^{-uz}| <= D(u);
    the bound for the first cell of (I'), 3G(h) >= h log 2 + G(2h).
 3. The cell bounds against the function inside the cells: 3000 random cells of the grids for (I) and (I'), 25 random
    points in each; the value at every point must be below the bound of its cell.
 4. The certified bounds against the largest values found on fine grids.
"""
import math, random
import mpmath as mp
import numpy as np
import prove_v121_inequalities as C

mp.mp.dps = 30
random.seed(7)
s = 1/mp.sqrt(5); z = s*(1 - 2j)
ok = True


def check(c):
    global ok
    ok = ok and bool(c)
    return "" if c else "   <-- FAILS"


def g1(b):
    return mp.mpf(0) if b == 0 else -mp.re((mp.polylog(2, mp.exp(-b*z)) - mp.pi**2/6)/z)


def g2(a):
    return -mp.re((mp.polylog(2, -mp.exp(-a*z)) + mp.pi**2/12)/z)


def Lam(a, b):
    return -(s/2)*(a*a - a*b + b*b/2) + g2(a) + g1(b)


print("1. the enclosures at nodes")
worst = 0; width = 0
for _ in range(400):
    den = random.choice([100, 500, 200, 1000])
    num = random.randint(1, 13*den if den <= 200 else 2*den)
    x = mp.mpf(num)/den
    for (f, enc) in ((g1, C.g1_bounds(num, den)), (g2, C.g2_bounds(num, den))):
        v = f(x)
        inside = enc[0] <= v <= enc[1]
        worst = max(worst, 0 if inside else 1); width = max(width, enc[1] - enc[0])
print(f"   400 random nodes, g1 and g2: values outside their enclosure: {worst}; widest enclosure {width:.1e}" + check(worst == 0 and width < 1e-13))
bad = 0
for num in (50, 400, 990, 1000, 1010, 1490, 1500, 1510, 3000, 6000, 9000, 12500):
    den = 1000; x = mp.mpf(num)/den                     # the node as an exact rational, not as a float
    pts = [0] + [x*k/40 for k in range(1, 41)]
    q1 = -mp.quad(lambda u: mp.log(abs(1 - mp.exp(-u*z))), pts)
    q2 = -mp.quad(lambda u: mp.log(abs(1 + mp.exp(-u*z))), pts)
    e1, e2 = C.g1_bounds(num, den), C.g2_bounds(num, den)
    if not (e1[0] <= q1 <= e1[1] and e2[0] <= q2 <= e2[1]): bad += 1
print(f"   quadrature of the defining integrals at 12 nodes (both sides of the switches at 1 and 3/2): outside: {bad}" + check(bad == 0))

print("2. the elementary inequalities")
D = lambda u: -mp.log(1 - mp.exp(-s*u))
m1 = min((-mp.log(s*u) + s*u/2) - D(u) for u in [mp.mpf(k)/200 for k in range(1, 2600)])
m2 = min(D(u) - max(mp.log(abs(1 - mp.exp(-u*z))), -mp.log(abs(1 - mp.exp(-u*z))), mp.log(abs(1 + mp.exp(-u*z))), -mp.log(abs(1 + mp.exp(-u*z))))
         for u in [mp.mpf(k)/200 for k in range(1, 2600)])
G = lambda h: h*(1 - mp.log(s*h)) + s*h*h/4
m3 = min(3*G(h) - h*mp.log(2) - G(2*h) for h in (mp.mpf(1)/200, mp.mpf(1)/1000))
print(f"   smallest margins on 0 < u <= 13: Dbar - D: {mp.nstr(m1, 3)}; D - |log|1 -+ e^(-uz)||: {mp.nstr(m2, 3)}; first cell of (I'): {mp.nstr(m3, 3)}" + check(m1 >= 0 and m2 >= 0 and m3 > 0))

print("3. the cell bounds against the function inside the cells")
def cell_bound_I(i, j, den):
    h = mp.mpf(1)/den; a = i*h; b = j*h
    L = -(s/2)*(a*a - a*b + b*b/2) + C.g2_bounds(i, den)[1] + C.g1_bounds(j, den)[1]
    ua = -(s/2)*(2*a - b - h) + C.Dbar_upper(i, den)
    if j == 0:
        return L + h*max(ua, 0) + s/2*(a + h)*h + C.first_g1_upper(1, den)
    ub = -(s/2)*(b - a - h) + C.Dbar_upper(j, den)
    return L + h*max(ua, 0) + h*max(ub, 0)
viol = 0; closest = 9.0
for _ in range(1500):
    den = 100; i = random.randint(40, 1250); j = random.randint(0, 1250)
    if random.random() < 0.3: i = random.randint(40, 60); j = random.randint(0, 200)
    U = cell_bound_I(i, j, den)
    for _ in range(25):
        a = (i + random.random())/mp.mpf(den); b = (j + random.random())/mp.mpf(den)
        d = U - Lam(a, b); closest = min(closest, d)
        if d < 0: viol += 1
print(f"   (I): 1500 cells, 25 points each: points above the bound of their cell: {viol}; smallest distance {mp.nstr(closest, 3)}" + check(viol == 0))
J1 = lambda a: -(s/2)*a*a - g1(a) + g1(2*a)
J2 = lambda a: -(s/2)*a*a - g2(a) + g1(2*a)
viol = 0; closest = 9.0
for _ in range(1500):
    den = 200; k = random.randint(0, 1200)
    h = mp.mpf(1)/den; a0 = k*h
    if k == 0:
        U1 = U2 = 3*C.first_g1_upper(1, den)
    else:
        dv = max(-s*a0 + 3*C.Dbar_upper(k, den), 0)
        U1 = -(s/2)*a0*a0 - C.g1_bounds(k, den)[0] + C.g1_bounds(2*k, den)[1] + h*dv
        U2 = -(s/2)*a0*a0 - C.g2_bounds(k, den)[0] + C.g1_bounds(2*k, den)[1] + h*dv
    for _ in range(25):
        a = (k + random.random())/mp.mpf(den)
        d = min(U1 - J1(a), U2 - J2(a)); closest = min(closest, d)
        if d < 0: viol += 1
print(f"   (I'): 1500 cells, 25 points each: points above the bound of their cell: {viol}; smallest distance {mp.nstr(closest, 3)}" + check(viol == 0))

print("4. the certified bounds against the largest values found")
I = C.prove_I(); Ip = C.prove_Iprime()
from scipy.special import spence
zz = complex(z); Li2 = lambda w: spence(1 - w)
a = 0.4 + 0.001*np.arange(12200); b = 0.001*np.arange(1, 12600)
G2 = -np.real((Li2(-np.exp(-a*zz)) + np.pi**2/12)/zz); G1 = -np.real((Li2(np.exp(-b*zz)) - np.pi**2/6)/zz)
ss = float(s); best = -9
for i0 in range(0, len(a), 500):
    aa = a[i0:i0 + 500][:, None]
    best = max(best, float((-(ss/2)*(aa*aa - aa*b[None, :] + b[None, :]**2/2) + G2[i0:i0 + 500][:, None] + G1[None, :]).max()))
x = 0.0005*np.arange(1, 24000)
g1x = -np.real((Li2(np.exp(-x*zz)) - np.pi**2/6)/zz); g12x = -np.real((Li2(np.exp(-2*x*zz)) - np.pi**2/6)/zz); g2x = -np.real((Li2(-np.exp(-x*zz)) + np.pi**2/12)/zz)
b1 = float((-(ss/2)*x*x - g1x + g12x).max()); b2 = float((-(ss/2)*x*x - g2x + g12x).max())
print(f"   (I): certified {I[1][0]:.6f} (cells), {I[2]:.4f} (outside); largest value on a grid of step 0.001: {best:.6f}; required 0.82" + check(best <= I[1][0] < 0.82 and I[2] < 0.82))
print(f"   (I') first: certified {Ip[1][0]:.6f}, tail {Ip[2][0]:.3f}; largest value found {b1:.6f}; required 0.27" + check(b1 <= Ip[1][0] < 0.27))
print(f"   (I') second: certified {Ip[0][2]:.6f}, tail {Ip[2][1]:.3f}; largest value found {b2:.6f}; required 1.6" + check(b2 <= Ip[0][2] < 1.6))
print(f"   long double: eps = {np.finfo(np.longdouble).eps:.2e} (the script requires < 2e-18)")
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
