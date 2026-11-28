"""Addendum v37, section on Gamma_0(2) (y = -q): the covariance of Omega_g under the lattice, and the cocycle property.
   Uses the code of addendum v33 (psi_star/v33: cocy.py, words.py, smat.py), double precision.
   Notation of v33: g = (A B; C D) in Gamma_0(2), C > 0;  (a_g, x_g) = (a/(Cx + D), (Ax + B)/(Cx + D));  z_g = e^(2 pi i a_g), q_g = e^(2 pi i x_g).
   M_n(z, q) = A(z) A(zq) ... A(zq^(n-1)) for n >= 0, and M_(-n)(z, q) = M_n(z q^(-n), q)^-1,   A(z) = [1, 0, -1/(zq^2); 0, 0, 1/(zq^2); 0, 1, -1/q].
   (1) the dual shift matrices at P and at P' = Sigma_m P:   C^c(a' - 1, x') C(a, x) = 1,   C^c(alpha, xi) := conj C(-conj alpha - 1, -conj xi)^-1
   (2) Lemma C:  (C1) Omega_g(a + x) = A(z)^-1 Omega_g(a) M_D(z_g, q_g),   (C2) Omega_g(a + 1) = Omega_g(a) M_(-C)(z_g, q_g)
   (3) the cocycle property  Omega_(g1 g2)(P) = Omega_(g2)(P) Omega_(g1)(g2.P)  above, on and below the real axis
Usage: python3 c1_cov.py"""
import sys
sys.path.insert(0, "../v33")
import numpy as np
from cocy import Omega_g
from smat import Cmat

def Amat(z, q): return np.array([[1, 0, -1/(z*q*q)], [0, 0, 1/(z*q*q)], [0, 1, -1/q]])

def Mn(n, z, q):
    M = np.eye(3, dtype=complex)
    if n >= 0:
        for j in range(n): M = M @ Amat(z*q**j, q)
        return M
    return np.linalg.inv(Mn(-n, z*q**n, q))

def act(g, a, x):
    A, B, C, D = g
    return a/(C*x + D), (A*x + B)/(C*x + D)

def mul(g1, g2):
    a, b, c, d = g1; e, f, g, h = g2
    return (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h)

rel = lambda X, Y: np.abs(X - Y).max()/max(np.abs(Y).max(), 1.0)
gam = (1, 0, 2, 1)

print("(1) max|C^c(a' - 1, x') C(a, x) - 1| at P' = Sigma_m P")
rng = np.random.default_rng(7)
worst = 0; big = 0
for _ in range(200):
    m = int(rng.integers(1, 6)); x = complex(rng.uniform(-2, 2), rng.uniform(0.05, 2)); a = complex(rng.uniform(-1, 1), rng.uniform(-0.5, 0.5))
    ap, xp = a/(2*m*x - 1), -x/(2*m*x - 1)
    Cc = np.linalg.inv(np.conj(Cmat(-np.conj(ap - 1) - 1, -np.conj(xp)))); C0 = Cmat(a, x)
    size = np.abs(Cc).max()*np.abs(C0).max(); big = max(big, size)
    worst = max(worst, np.abs(Cc @ C0 - np.eye(3)).max()/size)
print(f"   200 random points, m = 1 .. 5: {worst:.1e} relative to max|C^c| max|C| (which is up to {big:.1e})")

print("(2) Lemma C (relative to the largest entry)")
for g in (gam, (3, 2, 4, 3), (5, 2, 12, 5), (1, 0, 4, 1)):
    for a, x in ((0.3 + 0.05j, 0.3 + 0.25j), (0.2 - 0.1j, 0.5 - 0.2j)):
        ag, xg = act(g, a, x); z = np.exp(2j*np.pi*a); q = np.exp(2j*np.pi*x); zg = np.exp(2j*np.pi*ag); qg = np.exp(2j*np.pi*xg)
        O = Omega_g(g, a, x)
        c1 = rel(Omega_g(g, a + x, x), np.linalg.inv(Amat(z, q)) @ O @ Mn(g[3], zg, qg))
        c2 = rel(Omega_g(g, a + 1, x), O @ Mn(-g[2], zg, qg))
        print(f"   g = {g}, a = {a}, x = {x}: (C1) {c1:.1e}, (C2) {c2:.1e}   (max|Omega| {np.abs(O).max():.3g})")

from words import euclid
print("(3) the cocycle property (relative); pairs for which the word of g1 g2 is not the concatenation of the words of g1 and g2")
print("    (below the real axis the v33 code works only when no modulus of the word comes close to the axis; two pairs are tested there)")
for g1, g2, xs in (((1, -2, 2, -3), (7, 5, 4, 3), (0.3 + 0.25j, 0.4 + 0j, 0.4 - 0.15j)),
                   ((1, -2, 2, -3), (7, -2, 4, -1), (0.8 + 0.2j, 0.9 + 0j, 0.9 - 0.15j)),
                   ((1, -2, 2, -3), (7, 12, 4, 7), (0.3 + 0.25j, 0.4 + 0j)),
                   ((-1, 1, 2, -3), (11, 9, 6, 5), (0.3 + 0.25j, 0.4 + 0j))):
    g12 = mul(g1, g2)
    print(f"   g1 = {g1}, g2 = {g2}, g1 g2 = {g12}: levels of the words {len(euclid(g1)[1])}, {len(euclid(g2)[1])}, {len(euclid(g12)[1])}")
    for x in xs:
        a = 0.3 + (0.05j if x.imag > 0 else 0)
        a2, x2 = act(g2, a, x)
        lhs = Omega_g(g12, a, x); rhs = Omega_g(g2, a, x) @ Omega_g(g1, a2, x2)
        print(f"      a = {a}, x = {x}: {rel(lhs, rhs):.1e}   (max|Omega| {np.abs(lhs).max():.3g})")
