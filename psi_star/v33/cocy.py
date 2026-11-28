"""Omega_g and Lambda_g along the Euclid word (addendum v33), double precision."""
import numpy as np
from mpmath import mpc
from common import Setup
import frames
from smat import Sany, tonp
from words import euclid, points

CT = np.array([[1, 0, 0], [0, (1 + 1j)/2, (1 - 1j)/2], [0, (1 - 1j)/2, (1 + 1j)/2]])
E = np.diag([1, 1, -1])

def Jq(a, x):
    return tonp(frames.frame_q(Setup(mpc(x)), mpc(a)))

def S_series(a, x):
    """Im x > 0: S = Jt^-1 Delta J by series (Theorem 20)"""
    S = Setup(mpc(x)); am = mpc(a)
    return np.linalg.solve(tonp(frames.frame_dual(S, am)), tonp(frames.Delta(S, am)*frames.frame_q(S, am)))

def Sgen(a, x):
    x = complex(x)
    if x.imag > 1e-3 and x.real < 0.1: return S_series(a, x)
    return Sany(a, x)

def Scgen(a, x):
    return np.conj(Sgen(-np.conj(a), -np.conj(complex(x))))

def delta(a, x):
    x = complex(x)
    return np.exp(1j*np.pi/4 - 5j*np.pi*x/12 - 1j*np.pi/(24*x) - 1j*np.pi*a - 1j*np.pi*a*a/(2*x))/(2*np.sqrt(x))

def Omega_g(g, a, x):
    n0, pts, _ = points(g, a, x)
    O = np.eye(3, dtype=complex)
    for (al, xi), (alp, xip), m, n in pts:
        O = O @ np.linalg.solve(Sgen(al, xi), Scgen(alp, xip))
    return O

def Lambda_g(g, a, x):
    """Im x > 0"""
    n0, pts, _ = points(g, a, x)
    L = np.linalg.matrix_power(CT, n0) if n0 >= 0 else np.linalg.inv(np.linalg.matrix_power(CT, -n0))
    for (al, xi), (alp, xip), m, n in pts:
        d = delta(al, xi)/delta(alp, xip)
        D = np.diag([1, d, d]) @ np.linalg.matrix_power(E, m % 2)
        Cn = np.linalg.matrix_power(CT, n % 4)
        L = Cn @ D @ L
    return L

def Omega_series(g, a, x):
    """Im x > 0: J(a;x)^-1 Lambda_g^-1 J(g(a,x))"""
    A, B, C, D = g
    ag, xg = a/(C*x + D), (A*x + B)/(C*x + D)
    return np.linalg.solve(Lambda_g(g, a, x) @ Jq(a, x), Jq(ag, xg))
