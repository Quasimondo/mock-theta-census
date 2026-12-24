# 26d, Priority 1: v98 Corollary 5. (a) the rationals D_j^+(-k) from the generating functions
#   sum_k D_1^+(-k)(-t)^k/k! = e^{-11t/60} G(-1; e^{-t}),  sum_k D_2^+(-k)(-t)^k/k! = e^{-59t/60} G(-e^{-t}; e^{-t}),
#   G(-1; q) = sum (q)_n (-1)^n q^{n(n+1)/2},  G(-q; q) = -F_3/q = sum_{n>=1} (q)_{n-1} (-1)^{n+1} q^{n(n+1)/2 - 1},
# exactly (truncated power series in t over Q; (q)_n = O(t^n), so n <= k + 1 suffices), against the table of v98 (k <= 5) and to k = 10;
# (b) N L_{k+1}(k+1) = (-1)^{k+1} ((2 pi)^{2k+2}/(2 k!^2)) D^+(-k), k = 1 .. 5, with the lattice sums
#   L_eps(s) = sum_{Q > 0} w (-1)^{n+nu} |Q|^{-s} + (-1)^eps sum_{Q < 0} w (-1)^{n+nu} |Q|^{-s}  (eps = s mod 2 here),
#   r = a + (n, nu), X = 10 n + alpha, Y = 6 nu + 1, Q = X^2/40 - Y^2/24; w = 1 for 3|X| > 5|Y|, and for |X| < |Y|, 1/2 for
#   |X| = |Y| (v99 Lemma P79 at k = 1); component 1: alpha = 3 (a = (3/10, 1/6)), component 2: alpha = -1 (a = (-1/10, 1/6));
#   N = (2/sqrt5) [-s2, s1; s1, s2] (v95 Theorem 98), in the order (u1, u3).
import sys, math, time
import numpy as np
import sympy as sp

def Dplus(K):
    """exact truncated power series in t with Fraction coefficients (q = e^{-t})"""
    from fractions import Fraction as Fr
    from math import factorial
    L = K + 1
    def ex(c):          # e^{c t}, c a Fraction
        return [c**j / factorial(j) for j in range(L)]
    def mul(a, b): return [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(L)]
    def add(a, b): return [x + y for x, y in zip(a, b)]
    def sc(a, c): return [x * c for x in a]
    one = [Fr(1)] + [Fr(0)] * K
    def poch(n):
        r = one
        for i in range(1, n + 1): r = mul(r, add(one, sc(ex(Fr(-i)), -1)))
        return r
    G1 = [Fr(0)] * L; G2 = [Fr(0)] * L
    for n in range(K + 2):
        G1 = add(G1, sc(mul(poch(n), ex(Fr(-(n * (n + 1) // 2)))), (-1)**n))
    for n in range(1, K + 3):
        G2 = add(G2, sc(mul(poch(n - 1), ex(Fr(-(n * (n + 1) // 2 - 1)))), (-1)**(n + 1)))
    out = []
    for G, kap in ((G1, Fr(11, 60)), (G2, Fr(59, 60))):
        ser = mul(ex(-kap), G)
        out.append([sp.Rational(ser[k].numerator, ser[k].denominator) * sp.factorial(k) * (-1)**k for k in range(L)])
    return out

def lattice_sum(alpha, s, T):
    """(positive-cone sum, negative-cone sum) of w (-1)^{n+nu} |Q|^{-s}, |Q| <= T"""
    pos = 0.0; neg = 0.0
    Xmax = int(10 * math.sqrt(T)) + 20
    ns = np.arange(-Xmax // 10 - 2, Xmax // 10 + 3); X = 10 * ns + alpha
    for n, x in zip(ns, X):
        # positive cone: |Y| < 3|x|/5
        ymax = 3 * abs(x) / 5
        nus = np.arange(int((-ymax - 1) // 6) - 1, int((ymax - 1) // 6) + 2); Y = 6 * nus + 1
        m = 3 * abs(x) > 5 * np.abs(Y)
        Qv = x * x / 40.0 - Y[m]**2 / 24.0
        sg = np.where((n + nus[m]) % 2 == 0, 1.0, -1.0)
        keep = Qv <= T
        pos += np.sum(sg[keep] * Qv[keep]**(-s))
    # negative cone: |X| <= |Y|, |Y| <= sqrt(60 T)
    Ymax = int(math.sqrt(60 * T)) + 20
    nus = np.arange(-Ymax // 6 - 2, Ymax // 6 + 3); Y = 6 * nus + 1
    for nu, y in zip(nus, Y):
        xmax = abs(y)
        ns2 = np.arange(int((-xmax - alpha) // 10) - 1, int((xmax - alpha) // 10) + 2); X2 = 10 * ns2 + alpha
        m = np.abs(X2) <= abs(y)
        w = np.where(np.abs(X2[m]) < abs(y), 1.0, 0.5)
        Qv = y * y / 24.0 - X2[m]**2 / 40.0
        sg = np.where((ns2[m] + nu) % 2 == 0, 1.0, -1.0)
        keep = Qv <= T
        neg += np.sum(w[keep] * sg[keep] * Qv[keep]**(-s))
    return pos, neg

if __name__ == "__main__":
    t0 = time.time()
    D = Dplus(10)
    table = {1: ("71/60", "119/60"), 2: ("26641/3600", "42961/3600"), 3: ("21806711/216000", "35294759/216000"),
             4: ("31824197281/12960000", "51491202721/12960000"), 5: ("72548879885351/777600000", "117386849808599/777600000")}
    ok = all(D[0][k] == sp.Rational(table[k][0]) and D[1][k] == sp.Rational(table[k][1]) for k in table)
    print("(a) D_j^+(-k) from the generating functions = the table of v98 for k = 1..5: %s; D^+(0) = (%s, %s)" % (ok, D[0][0], D[1][0]))
    print("    60^k D_j^+(-k) integers for k <= 10: %s" % all((D[j][k] * 60**k).is_integer for j in (0, 1) for k in range(11)))
    for k in (6, 7, 8, 9, 10): print("    k = %d: D1 = %s, D2 = %s" % (k, D[0][k], D[1][k]))
    s1, s2 = math.sin(math.pi / 5), math.sin(2 * math.pi / 5)
    N = (2 / math.sqrt(5)) * np.array([[-s2, s1], [s1, s2]])
    for k in range(1, 6):
        s = k + 1; eps = s % 2
        rhs = np.array([float(D[0][k]), float(D[1][k])]) * (-1)**(k + 1) * (2 * math.pi)**(2 * k + 2) / (2 * math.factorial(k)**2)
        row = []
        for T in (1e4, 1e5, 1e6):
            Ls = []
            for alpha in (3, -1):
                p, n_ = lattice_sum(alpha, s, T)
                Ls.append(p + (-1)**eps * n_)
            lhs = N @ np.array(Ls)
            row.append("T=%.0e: N L = (%.8f, %.8f)" % (T, lhs[0], lhs[1]))
        print("(b) k = %d, s = %d: rhs = (%.8f, %.8f); %s [%.0f s]" % (k, s, rhs[0], rhs[1], "; ".join(row), time.time() - t0), flush=True)
