#!/usr/bin/env python3
"""Outward-rounded certificate for inequalities (I) and (I') in addendum v121.

Requires: Python 3, mpmath, NumPy.

The values g1 and g2 at grid nodes are enclosed by mpmath.iv (40 decimal
places).  Their defining dilogarithms are evaluated by convergent series:
Bernoulli expansions near zero, and Li_2 power series away from zero.  The
omitted tails are bounded analytically.  The grid-cell estimates use the
monotone majorant Dbar(u) = -log(s*u) + s*u/2 for
D(u) = -log(1-exp(-s*u)).  The final scan is carried out in IEEE extended
precision; a 1e-8 upward guard is added to every cell bound.

The grid is adaptive: the 0.01 grid for (I) leaves 117 exceptional cells,
all in [0.40,0.44] x [0.92,1.34]; those are covered by a 0.002 grid.
For (I'), the 0.005 grid leaves 45 exceptional cells for the first bound,
all in [0.15,0.375]; those are covered by a 0.001 grid.  The second bound
needs no refinement.
"""

import math
from fractions import Fraction
import mpmath as mp
import numpy as np

iv = mp.iv
iv.dps = 40
S = 1 / iv.sqrt(5)
Z = S * (1 - 2 * iv.j)             # z = sin(eps) - i*cos(eps), |z| = 1
INVZ = 1 / Z
PI = iv.pi

# Bernoulli numbers, exactly as rational numbers (B_1 convention is irrelevant).
def bernoulli(n):
    A = [Fraction(0) for _ in range(n + 1)]
    for m in range(n + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
    return A[0]


def as_interval(q):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

N1S, N1L, N2S, N2L = 14, 85, 30, 70
BERN = [as_interval(bernoulli(2*n))
        for n in range(1, max(N1S, N2S) + 1)]
FACT = [iv.mpf(math.factorial(2*n))
        for n in range(1, max(N1S, N2S) + 1)]


def outward_bounds(lo, hi):
    """Return binary64 endpoints rounded one extra ulp outwards."""
    return (math.nextafter(float(lo.a), -math.inf),
            math.nextafter(float(hi.b), math.inf))


_g1_cache = {}
_g2_cache = {}


def g1_bounds(num, den):
    """Rigorous enclosure of g1(num/den)."""
    key = (num, den)
    if key in _g1_cache:
        return _g1_cache[key]
    x = iv.mpf(num) / den
    if num == 0:
        ans = (0.0, 0.0)
    elif num <= den:              # b <= 1: log(sinh(zb/2)/(zb/2)) expansion
        val = x*(1-iv.log(x)) + S*x*x/4
        zz = Z*x
        powz = zz*zz
        for n in range(1, N1S+1):
            val -= iv.re(x*BERN[n-1]*powz /
                         (2*n*FACT[n-1]*(2*n+1)))
            powz *= zz*zz
        r = x/(2*PI)
        err = ((PI**2/6)*x*r**(2*N1S+2) /
               ((N1S+1)*(2*N1S+3)*(1-r*r)))
        ans = outward_bounds(val-err, val+err)
    else:                         # b > 1: Li_2(e^{-zb}) power series
        w = iv.exp(-Z*x)
        pw = w
        total = iv.mpc(0)
        for n in range(1, N1L+1):
            total += pw/(n*n)
            pw *= w
        val = PI**2*S/6 - iv.re(INVZ*total)
        r = iv.exp(-S*x)
        err = r**(N1L+1)/((N1L+1)**2*(1-r))
        ans = outward_bounds(val-err, val+err)
    _g1_cache[key] = ans
    return ans


def g2_bounds(num, den):
    """Rigorous enclosure of g2(num/den)."""
    key = (num, den)
    if key in _g2_cache:
        return _g2_cache[key]
    x = iv.mpf(num) / den
    if num == 0:
        ans = (0.0, 0.0)
    elif 2*num <= 3*den:          # a <= 3/2: log cosh(za/2) expansion
        val = -x*iv.log(2) + S*x*x/4
        zz = Z*x
        powz = zz*zz
        for n in range(1, N2S+1):
            val -= iv.re(x*(iv.mpf(4)**n-1)*BERN[n-1]*powz /
                         (2*n*FACT[n-1]*(2*n+1)))
            powz *= zz*zz
        r = x/PI
        err = ((PI**2/6)*x*r**(2*N2S+2) /
               ((N2S+1)*(2*N2S+3)*(1-r*r)))
        ans = outward_bounds(val-err, val+err)
    else:                         # a > 3/2: Li_2(-e^{-za}) power series
        w = -iv.exp(-Z*x)
        pw = w
        total = iv.mpc(0)
        for n in range(1, N2L+1):
            total += pw/(n*n)
            pw *= w
        val = -PI**2*S/12 - iv.re(INVZ*total)
        r = iv.exp(-S*x)
        err = r**(N2L+1)/((N2L+1)**2*(1-r))
        ans = outward_bounds(val-err, val+err)
    _g2_cache[key] = ans
    return ans


def Dbar_upper(num, den):
    """Upper bound for D(x)=-log(1-exp(-s*x)); x=num/den > 0."""
    x = iv.mpf(num) / den
    # 1-exp(-y) >= y*exp(-y/2), hence D(x) <= -log(s*x)+s*x/2.
    val = -iv.log(S*x) + S*x/2
    return math.nextafter(float(val.b), math.inf)


def first_g1_upper(h_num, h_den):
    """Upper bound for g1(b), 0<=b<=h, from the same elementary inequality."""
    h = iv.mpf(h_num) / h_den
    val = h*(1-iv.log(S*h)) + S*h*h/4
    return math.nextafter(float(val.b), math.inf)


# The subsequent mesh arithmetic is in IEEE 80-bit extended precision.
assert np.finfo(np.longdouble).eps < 2e-18
ROUND_GUARD = 1e-8


def scan_I(h_num, h_den, a_lo_num, a_hi_num, b_lo_num, b_hi_num):
    """Scan cells [a,a+h]x[b,b+h], returning max upper and exceptional cells.

    a_lo_num etc. are integer numerators in units 1/h_den.
    """
    ai = np.arange(a_lo_num, a_hi_num+1, dtype=int)
    bj = np.arange(b_lo_num, b_hi_num+1, dtype=int)
    h = np.longdouble(h_num) / np.longdouble(h_den)
    ss = np.longdouble(1 / math.sqrt(5))
    avec = ai.astype(np.longdouble)*h
    bvec = bj.astype(np.longdouble)*h
    ga2 = np.array([g2_bounds(int(i), h_den)[1] for i in ai])
    Da = np.array([Dbar_upper(int(i), h_den) for i in ai])
    gb1 = np.array([g1_bounds(int(j), h_den)[1] for j in bj])
    Db = np.zeros(len(bj))
    for k, j in enumerate(bj):
        if j:
            Db[k] = Dbar_upper(int(j), h_den)

    first = first_g1_upper(h_num, h_den)
    max_upper = -1e100
    max_at = None
    exceptional = []
    for i, a in enumerate(avec):
        q = a*a - a*bvec + bvec*bvec/2
        L = -(ss/2)*q + np.longdouble(ga2[i]) + gb1.astype(np.longdouble)
        ua = -(ss/2)*(2*a-bvec-h) + np.longdouble(Da[i])
        ub = -(ss/2)*(bvec-a-h) + Db.astype(np.longdouble)
        U = L + h*np.maximum(ua, 0) + h*np.maximum(ub, 0)
        if bj[0] == 0:
            U[0] = (L[0] + h*max(float(ua[0]), 0)
                    + ss/2*(a+h)*h + np.longdouble(first))
        k = int(np.argmax(U))
        upper = float(U[k]) + ROUND_GUARD
        if upper > max_upper:
            max_upper, max_at = upper, (float(a), float(bvec[k]))
        for j in np.where(U + ROUND_GUARD > 0.82)[0]:
            exceptional.append((int(ai[i]), int(bj[j]),
                                float(U[j]) + ROUND_GUARD))
    return max_upper, max_at, exceptional


def prove_I():
    # Coarse mesh h=1/100 on [0.4,12.5]x[0,12.5].
    coarse = scan_I(1, 100, 40, 1250, 0, 1250)
    # Every coarse cell whose upper estimate exceeds .82 lies in this box.
    assert len(coarse[2]) == 117
    assert all(40 <= i <= 43 and 92 <= j <= 133
               for i, j, _ in coarse[2])
    # Refine the union of those cells: h=1/500 on [0.4,0.44]x[0.90,1.35].
    fine = scan_I(1, 500, 200, 220, 450, 675)
    assert fine[0] < 0.82
    # Outside the square, use the least eigenvalue (3-sqrt(5))/4 of the
    # quadratic form a^2-a*b+b^2/2 and g1,g2 <= pi^2/(6s).
    lam = (3-iv.sqrt(5))/4
    far = PI**2/(3*S) - S*lam*iv.mpf(25)**2/8
    far_hi = math.nextafter(float(far.b), math.inf)
    assert far_hi < 0.82
    return coarse, fine, far_hi


def scan_Iprime(h_num, h_den, amin_num, amax_num):
    idx = np.arange(amin_num, amax_num+1, dtype=int)
    h = np.longdouble(h_num)/np.longdouble(h_den)
    ss = np.longdouble(1/math.sqrt(5))
    a = idx.astype(np.longdouble)*h
    g1a_lo = np.array([g1_bounds(int(i),h_den)[0] for i in idx])
    g1_2a_hi = np.array([g1_bounds(2*int(i),h_den)[1] for i in idx])
    g2a_lo = np.array([g2_bounds(int(i),h_den)[0] for i in idx])
    D = np.array([0.0 if i == 0 else Dbar_upper(int(i),h_den)
                  for i in idx])
    deriv = -ss*a + 3*D.astype(np.longdouble)
    J1 = -ss*a*a/2 - g1a_lo.astype(np.longdouble) + g1_2a_hi.astype(np.longdouble)
    J2 = -ss*a*a/2 - g2a_lo.astype(np.longdouble) + g1_2a_hi.astype(np.longdouble)
    U1 = J1 + h*np.maximum(deriv,0)
    U2 = J2 + h*np.maximum(deriv,0)
    first = 3*first_g1_upper(h_num,h_den)
    if amin_num == 0:
        U1[0] = np.longdouble(first)
        U2[0] = np.longdouble(first)
    bad = [(int(idx[k]), float(U1[k])+ROUND_GUARD)
           for k in np.where(U1+ROUND_GUARD > 0.27)[0]]
    k1=int(np.argmax(U1)); k2=int(np.argmax(U2))
    return (float(U1[k1])+ROUND_GUARD, float(a[k1]),
            float(U2[k2])+ROUND_GUARD, float(a[k2]), bad)


def prove_Iprime():
    # Coarse mesh h=1/200 on [0,6].
    coarse = scan_Iprime(1,200,0,1200)
    # Only J1 has exceptional cells, all covered by [0.15,0.375].
    assert len(coarse[4]) == 45
    assert all(30 <= i <= 74 for i,_ in coarse[4])
    # Refine these to h=1/1000.  J2 already passes on the coarse grid.
    fine = scan_Iprime(1,1000,150,375)
    assert fine[0] < 0.27
    assert coarse[2] < 1.6
    # For a>=6, |g_i(a)-g_i(infty)| <= Li_2(e^{-s*a})/s
    # <= exp(-s*a)/(s*(1-exp(-s*a))).
    r = iv.exp(-6*S)
    T = r/(S*(1-r))
    tail1 = -18*S + 2*T
    tail2 = -18*S + PI**2*S/4 + 2*T
    tail1_hi = math.nextafter(float(tail1.b), math.inf)
    tail2_hi = math.nextafter(float(tail2.b), math.inf)
    assert tail1_hi < 0.27 and tail2_hi < 1.6
    return coarse, fine, (tail1_hi,tail2_hi)


if __name__ == '__main__':
    I = prove_I()
    Ip = prove_Iprime()
    print('I: coarse exceptional cells:',len(I[0][2]),
          '; refined upper:',format(I[1][0],'.12f'),
          'at',I[1][1],'; exterior upper:',format(I[2],'.12f'))
    print("I': coarse J1 exceptions:",len(Ip[0][4]),
          '; refined J1 upper:',format(Ip[1][0],'.12f'),
          'at',Ip[1][1],'; coarse J2 upper:',format(Ip[0][2],'.12f'),
          'at',Ip[0][3])
    print("I' tails:",format(Ip[2][0],'.12f'),format(Ip[2][1],'.12f'))
    print('PASS: (I) <= 0.82; (I\') first <= 0.27; (I\') second <= 1.6')
