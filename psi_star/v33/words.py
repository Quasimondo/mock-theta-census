"""Addendum v33: the Euclid word of g = (a b; c d) in Gamma_0(2), c > 0, and the cocycle along it.
   g = T^{n_k} Sigma_{m_k} T^{n_{k-1}} ... Sigma_{m_1} T^{n_0},   Sigma_m = S T^{2m} S = (-1 0; 2m -1),  all m_j >= 1.
   Omega_g(a, x) = prod_{j=1..k} S(P_j)^-1 S^c(P_j'),   P_1 = T^{n_0}(a, x),  P_j' = Sigma_{m_j} P_j,  P_{j+1} = T^{n_j} P_j'.
   Lambda_g = C_T^{n_k} D_k C_T^{n_{k-1}} ... D_1 C_T^{n_0},   D_j = Delta(P_j')^-1 E^{m_j} Delta(P_j)."""
import numpy as np


def euclid(g):
    """returns (n0, [(m1, n1), ..., (mk, nk)])"""
    a, b, c, d = g
    assert a*d - b*c == 1 and c % 2 == 0 and c > 0
    n = a//c + 1; c1 = n*c - a; d1 = n*d - b            # 0 < c1 < c, c1 odd
    m = -(-c//(2*c1)); c2 = 2*m*c1 - c; d2 = 2*m*d1 - d  # 0 <= c2 < min(c, 2 c1), c2 even
    if c2 == 0:
        assert c1 == 1 and d2 == 1
        return d1, [(m, n)]
    n0, steps = euclid((c1, d1, c2, d2))
    return n0, steps + [(m, n)]


def word_matrix(n0, steps):
    M = np.array([[1, n0], [0, 1]], dtype=object)
    for m, n in steps:
        M = np.array([[1, n], [0, 1]], dtype=object) @ np.array([[-1, 0], [2*m, -1]], dtype=object) @ M
    return M


def points(g, a, x):
    """the points P_j = (alpha_j, xi_j), P_j' and the exponents (m_j, n_j)"""
    n0, steps = euclid(g)
    al, xi = a, x + n0; out = []
    for m, n in steps:
        alp, xip = al/(2*m*xi - 1), -xi/(2*m*xi - 1)
        out.append(((al, xi), (alp, xip), m, n))
        al, xi = alp, xip + n
    return n0, out, (al, xi)


def linear_forms(g):
    """the pairs (c_i, d_i) of the remainders; all c_i x + d_i > 0 for real x > -d/c"""
    a, b, c, d = g; out = [(c, d)]
    while c > 0:
        n = a//c + 1; c1 = n*c - a; d1 = n*d - b
        m = -(-c//(2*c1)); c2 = 2*m*c1 - c; d2 = 2*m*d1 - d
        out += [(c1, d1), (c2, d2)]
        a, b, c, d = c1, d1, c2, d2
    return out
