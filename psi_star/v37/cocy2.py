"""Addendum v37: the cocycle of SL_2(Z) on the frame J(P), P = (a, c0, x), with two Jacobi variables.
   T.P = (a, c0, x + 1),   S.P = ((a - 1/2)/x + 1/2, (c0 + 1/2)/x + 1/2, -1/x);   in a0 = a - 1/2, kappa = c0 + x/2:
   T: (a0, kappa, x) -> (a0, kappa + 1/2, x + 1),   S: (a0, kappa, x) -> (a0/x, kappa/x, -1/x).
   Word of g = (A B; C D), C > 0 (ceiling Euclid):  g = T^(n_k) S T^(n_(k-1)) S ... S T^(n_0),  every S applied at a modulus that is positive for real x > -D/C.
   J(g^.P) = Lambda J(P) Omega,   Omega = W(P_1)^-1 ... W(P_k)^-1,   P_j = T^(n_(j-1)) S P_(j-1), P_1 = T^(n_0) P,
   Lambda = C_T^(n_k) Lambda_S(P_k) C_T^(n_(k-1)) ... Lambda_S(P_1) C_T^(n_0),  Lambda_S = K^-1 Delta_y."""
from fractions import Fraction
from mpmath import mp, mpf, mpc, matrix, qp
from common import I
from geny import Pt, frame, Rmat, Kmat, Deltay, mnorm, FF
from lines import choose, Jk, Ifree, in_sector


def word(g):
    """[n_0, n_1, ..., n_k] with g = T^(n_k) S ... S T^(n_0);  g = (A, B, C, D), C > 0"""
    A, B, C, D = g
    assert A*D - B*C == 1 and C > 0
    ns = []
    while True:
        n = -((-A)//C)                                   # ceiling of A/C
        ns.append(n)
        A, B, C, D = C, D, n*C - A, n*D - B              # g = T^n S g',  g' = (C, D; nC - A, nD - B)
        if C == 0:
            assert (A, D) == (1, 1)
            ns.append(B); break
    return ns[::-1]


def partials(ns):
    """the matrices g_j = T^(n_(j-1)) S ... S T^(n_0), j = 1 .. k (S is applied at g_j.x), and g itself"""
    out = []; a, b, c, d = 1, ns[0], 0, 1
    for n in ns[1:]:
        out.append((a, b, c, d))
        a, b, c, d = -c, -d, a, b                        # S
        a, b = a + n*c, b + n*d                          # T^n
    return out, (a, b, c, d)


def Tn(P, n): return Pt(P.a, P.c0, P.x + n)


def points(P, ns):
    """P_1, ..., P_k and the end point g^.P"""
    pts = []; Q = Tn(P, ns[0])
    for n in ns[1:]:
        pts.append(Q); Q = Tn(Q.image(), n)
    return pts, Q


def CT(n):
    c = matrix([[1, 0, 0], [0, (1 + I)/2, (1 - I)/2], [0, (1 - I)/2, (1 + I)/2]])
    return c**n if n >= 0 else (c**(-n))**-1


def strip(P, kmax=12):
    """the smallest k >= 0 for which a line of the strip k is admissible"""
    for k in range(kmax + 1):
        if not in_sector(P, k): return k
    raise ValueError("no admissible strip found")


def Wcont(P):
    """W(P) = R S_y(P), with the first row continued by  nu J_k + sum_{0 <= n < k} t_n  (Proposition M of v35)"""
    k = strip(P); b = P.b; line = choose(P, k); d = line[0]; q = P.q
    def col(a, z):
        a1 = a - P.c0; n = P.nu(a)
        t = sum(z**m*q**(m*(m + 1)//2)*qp(P.y, q, m) for m in range(k))
        return n*Jk(P, a1/b, k, line) + t, n*Ifree(P, a1/b, d), n*Ifree(P, (a1 - 1)/b, d)
    c0 = col(P.a, P.z); c1 = col(P.a + P.x, P.z*q)
    return Rmat(P)*matrix([[1, c0[0], c1[0]], [0, c0[1], c1[1]], [0, c0[2], c1[2]]])


def LamS(P): return Kmat(P)**-1*Deltay(P)


def cocycle(P, g):
    """(Omega, Lambda, end point, points P_j, word)"""
    ns = word(g); pts, Q = points(P, ns)
    Om = matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1]]); Lam = CT(ns[0])
    for Pj, n in zip(pts, ns[1:]):
        Om = Om*Wcont(Pj)**-1
        Lam = CT(n)*LamS(Pj)*Lam
    return Om, Lam, Q, pts, ns
