"""Round 24b: my own implementation of the recipes (R_N') of v216 section 4 and (R_4) of v215 section 4.
Formal series in X (weight 1/2) and tau (weight 1), stored as {(a, k): coeff} for X^a tau^k, truncated at the
doubled weight a + 2k <= 2*JMAX. The Gaussian average <X^{2m}> = (2m-1)!! (tau/Phi'')^m."""
import mpmath as mp

mp.mp.dps = 60


def Li(n, z):
    return mp.polylog(n, z)


class Ser:
    def __init__(self, W, d=None):
        self.W = W
        self.d = dict(d or {})

    def add(self, a, k, c):
        if a + 2 * k <= self.W and c != 0:
            self.d[(a, k)] = self.d.get((a, k), 0) + c

    def __mul__(self, o):
        r = Ser(self.W)
        for (a1, k1), c1 in self.d.items():
            w1 = a1 + 2 * k1
            for (a2, k2), c2 in o.d.items():
                if w1 + a2 + 2 * k2 <= self.W:
                    key = (a1 + a2, k1 + k2)
                    r.d[key] = r.d.get(key, 0) + c1 * c2
        return r


def gauss_exp(S, Phi2, J):
    """coefficients c_0..c_J of tau^j in <exp(S)>; every term of S must have doubled weight >= 1"""
    W = 2 * J
    for (a, k) in S.d:
        assert a + 2 * k >= 1, (a, k)
    E = Ser(W, {(0, 0): mp.mpc(1)})
    P = Ser(W, {(0, 0): mp.mpc(1)})
    for n in range(1, W + 1):
        P = P * S
        for key, c in P.d.items():
            E.d[key] = E.d.get(key, 0) + c / mp.factorial(n)
    out = [mp.mpc(0)] * (J + 1)
    for (a, k), c in E.d.items():
        if a % 2:
            continue
        m = a // 2
        j = m + k
        if 0 <= j <= J:
            out[j] += c * mp.fac2(2 * m - 1) * Phi2 ** (-m) if m > 0 else c
    return out


def binom_terms(m, r):
    """(X - 2 r tau)^m = sum_i binom(m, i) X^{m-i} (-2 r tau)^i -> list of (a, k, coeff)"""
    return [(m - i, i, mp.binomial(m, i) * (-2 * r) ** i) for i in range(m + 1)]


def recipe_RN(xi, Np, w0, u0, J, kmax=None):
    """recipe (R_N') of v216: returns dict with E, cconst, Phi2, coefficients c_0..c_J, and the removed terms"""
    W = 2 * J
    if kmax is None:
        kmax = J + 2
    T = Ser(W + 4)          # keep a little more, then drop
    raw = {}

    def put(a, k, c):
        raw[(a, k)] = raw.get((a, k), 0) + c
    put(0, 1, mp.mpf(1) / 8)        # tau/8
    put(1, 0, mp.mpf(1) / 2)        # X/2
    put(2, -1, mp.mpf(1) / 2)       # X^2/(2 tau)
    put(1, -1, 1j * u0)             # i u0 X / tau
    M = W + 4                       # X^a with a <= W + 2 occurs at most
    for r in range(Np):
        x = w0 * xi ** r
        # Li2(z_r)/(2N' tau)
        for m in range(0, M):
            L = Li(2 - m, x) / mp.factorial(m) / (2 * Np)
            for a, k, b in binom_terms(m, r):
                if a + 2 * (k - 1) <= W:
                    put(a, k - 1, L * b)
        # (1/2) Li1(z_r)
        for m in range(0, M):
            L = Li(1 - m, x) / mp.factorial(m) / 2
            for a, k, b in binom_terms(m, r):
                if a + 2 * k <= W:
                    put(a, k, L * b)
        # Bernoulli terms
        for kk in range(1, kmax + 1):
            pref = mp.bernoulli(2 * kk) * (2 * Np) ** (2 * kk - 1) / mp.factorial(2 * kk)
            if 2 * (2 * kk - 1) > W:
                break
            for m in range(0, M):
                L = Li(2 - 2 * kk - m, x) / mp.factorial(m) * pref
                for a, k, b in binom_terms(m, r):
                    if a + 2 * (k + 2 * kk - 1) <= W:
                        put(a, k + 2 * kk - 1, L * b)
    Phi2 = -1 - sum(Li(0, w0 * xi ** r) for r in range(Np)) / (2 * Np)
    removed = {key: raw.pop(key, 0) for key in ((0, -1), (0, 0), (1, -1), (2, -1))}
    S = Ser(W)
    for (a, k), c in raw.items():
        S.add(a, k, c)
    cs = gauss_exp(S, Phi2, J)
    E = -u0 ** 2 / 2 + Li(2, w0 ** Np) / (2 * Np ** 2)
    cc = (-Phi2) ** (-mp.mpf(1) / 2) * mp.exp(1j * u0 / 2)
    for r in range(Np):
        cc *= (1 - w0 * xi ** r) ** (mp.mpf(r) / Np - mp.mpf(1) / 2)
    return dict(E=E, c=cc, Phi2=Phi2, coef=cs, removed=removed)


def recipe_R4(w0, J, kmax=None):
    """recipe (R_4) of v215 section 4 (base -Q, written with Li(w0^2), Li(+-w0)); returns Phi'' and c_0..c_J"""
    W = 2 * J
    if kmax is None:
        kmax = J + 2
    S = Ser(W)
    M = W + 4
    for m in range(3, M):
        S.add(m, -1, 2 ** (m - 3) * Li(2 - m, w0 ** 2) / mp.factorial(m))
    S.add(1, 0, mp.mpf(1) / 2)
    for m in range(1, M):
        S.add(m, 0, Li(1 - m, w0) / mp.factorial(m) / 2)
    S.add(0, 1, mp.mpf(1) / 8)
    for kk in range(1, kmax + 1):
        if 2 * (2 * kk - 1) > W:
            break
        pref = mp.bernoulli(2 * kk) / mp.factorial(2 * kk)
        for m in range(0, M):
            v = pref * ((4 ** (2 * kk - 1)) * Li(2 - 2 * kk - m, w0) - (4 ** (2 * kk - 1) - 2 ** (2 * kk - 1)) * Li(2 - 2 * kk - m, -w0)) / mp.factorial(m)
            S.add(m, 2 * kk - 1, v)
    Phi2 = -1 - w0 ** 2 / (2 * (1 - w0 ** 2))
    return dict(Phi2=Phi2, coef=gauss_exp(S, Phi2, J))
