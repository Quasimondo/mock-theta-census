"""Addendum v37: W(P) = R S_y(P) in double precision, for moduli x with Re x > 0 on both sides of the real axis and on it
   (Faddeev's dilogarithm by its integral, fad.py; the kernel integral over a line of the strip k chosen as in lines.py;
   the first row continued by the finite sum of Proposition M of v35)."""
import numpy as np
from mpmath import mpc, mpf, sqrt as msqrt
from fad import logPhi_np
from lines import choose, in_sector


class _Pt:                                     # what lines.choose and lines.in_sector need
    def __init__(self, a, c0, x):
        self.a = mpc(a); self.c0 = mpc(c0); self.x = mpc(x); self.b = msqrt(self.x)


def Wnp(a, c0, x, h=0.02):
    a = complex(a); c0 = complex(c0); x = complex(x)
    P = _Pt(a, c0, x); k = 0
    while in_sector(P, k): k += 1
    d, h0, _ = choose(P, k); d = float(d); h0 = float(h0)
    b = np.sqrt(x); e = np.exp(-1j*d); R = 10.0 if d >= 0.4 else 16.0
    s = 1j*e*h0 + np.arange(-R, R + h/2, h)*e
    lp = np.array([logPhi_np(2*np.pi*b*ss, x) for ss in s])
    wt = np.exp(2j*np.pi*c0/x); p = np.exp(-1j*np.pi/x); T = np.exp(1j*np.pi*(2*a - 1)/x); q = np.exp(2j*np.pi*x); y = -q*np.exp(2j*np.pi*c0)
    free = np.exp(-1j*np.pi*s*s - lp); ker = free/(1.0 + np.exp(2*np.pi*s/b)/wt)
    Jv = lambda v: np.sum(ker*np.exp(2*np.pi*v*s))*h*e
    Iv = lambda v: np.sum(free*np.exp(2*np.pi*v*s))*h*e
    kap = c0 + x/2; Phi0 = np.exp(logPhi_np(2j*np.pi*kap, x))
    nu = lambda aa: 1j*Phi0*np.exp(-1j*np.pi*aa + 1j*np.pi*c0*c0/x - 2j*np.pi*aa*c0/x)/(b*np.exp(2j*np.pi*x/8))
    def poch(n):
        r = 1.0 + 0j
        for j in range(n): r *= 1 - y*q**j
        return r
    def col(aa, z):
        a1 = aa - c0; n = nu(aa)
        t = sum(z**m*q**(m*(m + 1)//2)*poch(m) for m in range(k))
        return [n*Jv(a1/b) + t, n*Iv(a1/b), n*Iv((a1 - 1)/b)]
    c_0 = col(a, np.exp(2j*np.pi*a)); c_1 = col(a + x, np.exp(2j*np.pi*(a + x)))
    Sy = np.array([[1, c_0[0], c_1[0]], [0, c_0[1], c_1[1]], [0, c_0[2], c_1[2]]])
    Rm = np.array([[1, 0, 0], [0, 0, -wt], [0, wt*p*T, 0]])
    return Rm @ Sy


def Omega_np(a, c0, x, ns):
    """Omega = W(P_1)^-1 ... W(P_k)^-1 along the word ns = [n_0, ..., n_k]"""
    a = complex(a); c0 = complex(c0); x = complex(x) + ns[0]
    Om = np.eye(3, dtype=complex)
    for n in ns[1:]:
        Om = Om @ np.linalg.inv(Wnp(a, c0, x))
        a, c0, x = (a - 0.5)/x + 0.5, (c0 + 0.5)/x + 0.5, -1/x + n          # S, then T^n
    return Om
