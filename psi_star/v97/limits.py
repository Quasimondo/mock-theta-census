"""Addendum v97: the limits at rational points (Observations M1 and M3 of v85).

F(x) = (q^{11/60} G(-1; q), q^{59/60} G(-q; q)) above the axis (q = e^{2 pi i x}),
F(x) = -(Q^{-11/60} P1(Q), Q^{1/60} P3(Q)) below (Q = e^{-2 pi i x}), both from the cone sums of v95 (Lemma P74).
Psi(x) = F(x) - N F(-1/x)/x.

A. Lemma P75: Psi(x) -> (1, 1) as x -> 0 in sectors |arg x| <= pi - delta, also in the left half-plane (double precision).
B. Theorem 104: at rational x0 = h/k the limits of F from above and from below agree and equal the finite sums
   e(11 x0/60) G(-1; xi), e(59 x0/60) G(-xi; xi), xi = e^{2 pi i x0}.  Vertical approach at the heights
   eps = eps0/2^i, eps0 = 0.004/k^2, and Richardson extrapolation in eps (double precision).
C. Theorem 105 (M3), without Theorem 103: the lattice values u_k = Ghat(-Q^k), k = -1, ..., 2, from the double sums of
   Theorem 94 of v92 (k = 0, -1) and the three-term relation, at Q = e^{-2 pi i (x0 - i eps)}, Richardson in eps,
   against the finite sums of the member at q = xi, z = -xi^{-k}  (mpmath, 150 digits).

python3 limits.py      (about ten minutes; part C takes most of it)
"""
import numpy as np
from fractions import Fraction as Fr

E = (11/60, 59/60)
s1, s2 = np.sin(np.pi/5), np.sin(2*np.pi/5)
N = 2/np.sqrt(5)*np.array([[-s2, s1], [s1, s2]])


def lattice(cut):
    """for the cosets X = 10 n + 3 and X = 10 n - 1, Y = 6 nu + 1: (coefficients, |Q(r)|) of the positive cone
    3|X| > 5|Y| and of the negative cone |X| <= |Y| (weight 1/2 on the boundary), Q(r) = (3 X^2 - 5 Y^2)/120"""
    out = []
    for x0 in (3, -1):
        Rn = int(np.sqrt(cut)) + 3; Rv = int(np.sqrt(cut*60)/6) + 3      # |X| <= 10 sqrt(cut), |Y| <= sqrt(60 cut) on the cones
        n = np.arange(-Rn, Rn + 1)[:, None]; v = np.arange(-Rv, Rv + 1)[None, :]
        X = 10*n + x0; Y = 6*v + 1
        Qr = (3*X.astype(float)**2 - 5*Y.astype(float)**2)/120
        sg = np.where((n + v) % 2 == 0, 1.0, -1.0)
        pos = (3*np.abs(X) > 5*np.abs(Y)) & (Qr <= cut)
        ins = (np.abs(X) < np.abs(Y)) & (-Qr <= cut); bd = (np.abs(X) == np.abs(Y)) & (-Qr <= cut)
        out.append(((sg[pos], Qr[pos]), (np.concatenate((sg[ins], sg[bd]/2)), np.concatenate((-Qr[ins], -Qr[bd])))))
    return out


def Fvec(LAT, x):
    if x.imag > 0:
        return np.array([np.sum(LAT[j][0][0]*np.exp(2j*np.pi*LAT[j][0][1]*x)) for j in (0, 1)])
    return -np.array([np.sum(LAT[j][1][0]*np.exp(-2j*np.pi*LAT[j][1][1]*x)) for j in (0, 1)])


def finite(x0):
    x0 = Fr(x0); k = x0.denominator; xi = np.exp(2j*np.pi*float(x0))
    out = []
    for j, z in enumerate((-1, -xi)):
        s = 0; po = 1
        for n in range(k):
            s += z**n*xi**(n*(n + 1)//2)*po
            po *= 1 - xi**(n + 1)
        out.append(np.exp(2j*np.pi*float(x0)*E[j])*s)
    return np.array(out)


def rich(T):
    T = list(T)
    for m in range(1, len(T)):
        T = [(2**m*T[i + 1] - T[i])/(2**m - 1) for i in range(len(T) - 1)]
    return T[0]


print("A. max |Psi(x) - (1, 1)| for x = t e^{i theta}, t = 0.02, 0.01, 0.005, 0.0025, 0.00125")
ts = (0.02, 0.01, 0.005, 0.0025, 0.00125)
LAT = lattice(37/(2*np.pi*ts[-1]*np.sin(0.1*np.pi)))
for th in (0.25, 0.5, 0.75, 0.9, -0.25, -0.5, -0.75, -0.9):
    row = []
    for t in ts:
        x = t*np.exp(1j*np.pi*th)
        row.append(np.max(np.abs(Fvec(LAT, x) - N @ Fvec(LAT, -1/x)/x - 1)))
    print("   theta = %5.2f pi:  " % th + ", ".join("%.2e" % r for r in row))

print("B. at x0 = h/k: |limit from above - finite sum|, |limit from below - finite sum| (Richardson, 6 heights from 0.004/k^2 down);")
print("   raw: |F(x0 + i eps) - F(x0 - i eps)| at the largest and the smallest height")
for x0 in (Fr(0), Fr(1, 2), Fr(1, 3), Fr(2, 5), Fr(-3, 7)):
    k = x0.denominator; xf = float(x0); fin = finite(x0)
    eps = [0.004/k**2/2**i for i in range(6)]
    LAT = lattice(37/(2*np.pi*eps[-1]))
    up = [Fvec(LAT, complex(xf, e)) for e in eps]; dn = [Fvec(LAT, complex(xf, -e)) for e in eps]
    print("   x0 = %5s: %.1e, %.1e;   raw %.1e, %.1e   (|finite sums| = %.3f, %.3f)"
          % (x0, np.max(np.abs(rich(up) - fin)), np.max(np.abs(rich(dn) - fin)), np.max(np.abs(up[0] - dn[0])), np.max(np.abs(up[-1] - dn[-1])), abs(fin[0]), abs(fin[1])), flush=True)
del LAT

from mpmath import mp, mpf, mpc, exp, pi, nstr
mp.dps = 150


def lattice_values(Q, L):
    """u_0, u_{-1} from Theorem 94 of v92 (double sums over a b <= L), then u_1, u_2 from the three-term relation"""
    nmax = int(L) + 4
    po = [mpf(1)]
    for i in range(1, nmax + 2): po.append(po[-1]*(1 - Q**i))
    Qi = po[-1]
    for i in range(nmax + 2, 40*nmax):
        Qi *= (1 - Q**i)
        if abs(Q**i) < mpf(10)**(-mp.dps - 5): break
    u0 = mpc(0); um = mpc(0)
    a = 1
    while a*a <= L:
        b = a
        while a*b <= L:
            t = Q**(a*b)/po[a + b - 1]
            u0 += t if b > a else t/2
            um += Q**(1 - a)*t*(mpf(1)/2 if b <= a + 2 else 1)
            b += 1
        a += 1
    # the part a > b of the first sum is its mirror image (hence the weight 1/2 on the diagonal only)
    u0 *= Qi; um = Qi*(um - Q/2 - Q/(2*(1 - Q)))
    u = {0: u0, -1: um}
    for k in (1, 2): u[k] = 1 - Q**(k - 1)*u[k - 1] + Q**(k - 2)*u[k - 2]
    return u


def member(k, xi, order):
    z = -xi**(-k); s = mpc(0); po = mpc(1)
    for n in range(order):
        s += z**n*xi**(n*(n + 1)//2)*po
        po *= 1 - xi**(n + 1)
    return s


print("C. u_k at Q -> e^{-2 pi i x0}, Richardson in eps (5 heights from 0.016/k^2 down), minus the member at q = e^{2 pi i x0}, z = -q^{-k}:")
for x0 in (Fr(0), Fr(1, 2)):
    k0 = x0.denominator; xf = mpf(x0.numerator)/x0.denominator; xi = exp(2j*pi*xf)
    eps = [mpf('0.016')/k0**2/2**i for i in range(5)]
    vals = []
    for e in eps:
        Q = exp(-2j*pi*mpc(xf, -e))
        vals.append(lattice_values(Q, 60*2.303/(2*np.pi*float(e))))
    print("   x0 = %s: " % x0 + ", ".join("k = %d: %s" % (k, nstr(abs(rich([v[k] for v in vals]) - member(k, xi, k0)), 2)) for k in (-1, 0, 1, 2)), flush=True)
