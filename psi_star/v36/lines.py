"""Addendum v35: lines that do not pass through 0.
   L = y0 + e^(-i delta) R,  y0 = i e^(-i delta) h0.  The height of a point s over the direction delta is h(s) = Im(s e^(i delta)).
   Kernel poles of J(v; wt):  s_k = i (kappa + k x)/b.  Poles of 1/Phi_b:  -c_b - i m b - i n/b,  c_b = i (b + 1/b)/2,  all at height <= h(-c_b).
   The line is admissible for the strip k if   max(h(s_(k-1)), h(-c_b)) < h0 < h(s_k);  then the integral is 2 pi i (sum of the residues at s_n, n >= k) - G."""
from mpmath import mp, mpf, mpc, exp, pi, quad, arg, im, re, matrix
from common import I
from geny import Pt, Jw


def height(s, delta):
    return im(s*exp(I*delta))


def window(P, k, delta):
    """(lo, hi): the admissible heights for the strip k and the direction delta (empty if lo >= hi)"""
    b = P.b; kap = P.c0 + P.x/2
    sk = I*(kap + k*P.x)/b; cb = I*(b + 1/b)/2
    return max(height(sk - I*b, delta), height(-cb, delta)), height(sk, delta)


def choose(P, k=0, minhalf=None):
    """the largest of the angles 0.4, 0.35, ..., 0.1 (below 90 degrees - |arg b|) whose window is wide enough; returns (delta, h0, half width).
       The line is put in the middle of the window, but not farther than 0.6 below the pole s_k (a line far from all poles is fine too; this keeps the integrand moderate)."""
    top = pi/2 - abs(arg(P.b))
    cands = [mpf(j)/20 for j in range(8, 1, -1) if mpf(j)/20 < top - mpf(1)/20]
    best = None
    for d in cands:
        lo, hi = window(P, k, d)
        half = (hi - lo)/2
        if best is None or half > best[2]: best = (d, (lo + hi)/2, half, lo, hi)
        if half > (minhalf or mpf("0.12")): best = (d, (lo + hi)/2, half, lo, hi); break
    d, h0, half, lo, hi = best
    assert half > 0, "no admissible line for this point and this strip"
    if half > mpf("0.6"): h0 = hi - mpf("0.6"); half = mpf("0.6")
    return d, h0, half


def gline(P, f, delta, h0, k=0, Lmax=None):
    """integral of f over y0 + e^(-i delta) R; break points every 0.5 in [-4, 4] (the poles next to the line project into this range), coarser outside"""
    e = exp(-I*delta); y0 = I*e*h0
    Lmax = Lmax or (10 if delta >= mpf(2)/5 else 16)
    pts = [mpf(j)/2 for j in range(-8, 9)]
    pts = [mpf(t) for t in (-Lmax, -13, -10, -7, -5.5) if -Lmax <= t] + pts + [mpf(t) for t in (5.5, 7, 10, 13, Lmax) if t <= Lmax]
    return quad(lambda t: f(y0 + t*e)*e, sorted(set(pts)))


def Jk(P, v, k=0, line=None):
    """the kernel integral over an admissible line of the strip k"""
    S = P.S; b = P.b; w = P.wt
    d, h0, _ = line or choose(P, k)
    return gline(P, lambda s: exp(-pi*I*s*s + 2*pi*v*s)/(S.Phi(s)*(1 + exp(2*pi*s/b)/w)), d, h0, k)


def Ifree(P, u, delta):
    """kernel-free integral, on the line through 0 with the same direction"""
    S = P.S
    return S.Iu(u, delta=delta, Lmax=(10 if delta >= mpf(2)/5 else 16))


def Smat2(P, k=0):
    """S_y(P) with the kernel integral over an admissible line of the strip k (k = 0: the matrix of v34)"""
    b = P.b; line = choose(P, k); d = line[0]
    def col(a):
        a1 = a - P.c0; n = P.nu(a)
        return n*Jk(P, a1/b, k, line), n*Ifree(P, a1/b, d), n*Ifree(P, (a1 - 1)/b, d)
    c0 = col(P.a); c1 = col(P.a + P.x)
    return matrix([[1, c0[0], c1[0]], [0, c0[1], c1[1]], [0, c0[2], c1[2]]])


def in_sector(P, k=0):
    """True if kappa + k x lies in the excluded sector  -(x+1)/2 + cone(i b, -1, -x)  (then no line is admissible for the strip k)"""
    from mpmath import cos
    beta = arg(P.b); w = P.c0 + P.x/2 + k*P.x + (P.x + 1)/2
    if w == 0: return True
    phi = arg(w) % (2*pi)
    return pi/2 + beta <= phi <= pi + 2*max(beta, 0)
