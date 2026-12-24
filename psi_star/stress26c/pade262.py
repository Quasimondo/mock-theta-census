# 26c: the diagonal Pade data of v243 Lemma P328 (b) for F_c(z; Q) = sum z^n/(c; Q)_n, over Z[w], from the formulas.
from functools import lru_cache
from flint import fmpz_poly
from zw import ZW, q, ONE

UNITS = {"1": (1, 0), "-1": (-1, 0), "w": (0, 1), "-w": (0, -1), "w2": (-1, -1), "-w2": (1, 1)}
SPECS = {   # name: (delta, epsilon_c, epsilon_z)
    "f":   (1, "-1", "-1"),
    "omega": (2, "1", "1"),
    "chi": (1, "-w", "-w2"),
    "rho": (2, "w", "w2"),
}

def qbinQ(M, j, delta):
    num = fmpz_poly([1]); den = fmpz_poly([1])
    for i in range(1, M + 1): num *= fmpz_poly([1] + [0] * (delta * i - 1) + [-1])
    for i in range(1, j + 1): den *= fmpz_poly([1] + [0] * (delta * i - 1) + [-1])
    for i in range(1, M - j + 1): den *= fmpz_poly([1] + [0] * (delta * i - 1) + [-1])
    qq, r = divmod(num, den); assert r == 0
    return ZW(qq)

def build(name, M, k=None):
    delta, ec, ez = SPECS[name]
    if k is None: k = M
    uc, uz = UNITS[ec], UNITS[ez]
    def cQ(i):            # c Q^i = eps_c q^{2 delta - 1 + delta i}
        return q(2 * delta - 1 + delta * i, uc)
    @lru_cache(None)
    def poch(a, L):       # (c Q^a; Q)_L
        P = ONE
        for i in range(a, a + L): P = P * (ONE - cQ(i))
        return P
    e = []
    for j in range(M + 1):
        e.append(qbinQ(M, j, delta) * q(delta * j * (j - 1) // 2) * poch(0, 2 * M - j) * ((-1)**j))
    p = []
    for m in range(M + 1):
        s = ZW(fmpz_poly([]))
        for j in range(m + 1):
            s = s + qbinQ(M, j, delta) * q(delta * j * (j - 1) // 2) * poch(m - j, 2 * M - m) * ((-1)**j)
        p.append(s)
    zk = q(delta * k + 1, uz)          # Q^k z_0
    QM = ZW(fmpz_poly([])); PM = ZW(fmpz_poly([])); zp = ONE
    for j in range(M + 1):
        QM = QM + e[j] * zp; PM = PM + p[j] * zp; zp = zp * zk
    # W, U, V
    cQ1 = q(delta - 1, uc)             # c/Q
    Wk, Uk, Vk = ONE, ZW(fmpz_poly([])), ONE
    for i in range(k):
        z_i = q(delta * i + 1, uz)     # Q^i z_0
        Wk, Uk, Vk = cQ1 * Wk, (ONE - cQ1) * Wk * (-1) + (ONE - z_i) * Uk, (ONE - z_i) * Vk
    B = QM * Vk; A = Wk * PM - QM * Uk
    return dict(QM=QM, PM=PM, B=B, A=A, W=Wk, delta=delta, e=e, p=p)

def gM(name, M):
    """the divisors of Theorem 262: (g^{(0)}, g^{(1)}) in Z[q]"""
    cyc = fmpz_poly.cyclotomic
    g0 = fmpz_poly([1]); g1 = fmpz_poly([1])
    for d in range(1, M + 1):
        if name == "f" and d % 2 == 0: g0 *= cyc(d)**(M // d)
        if name == "omega" and d % 2 == 1: g0 *= cyc(d)**(M // d)
        if name == "chi" and d % 6 == 0: g0 *= cyc(d)**(M // d)
        if name == "rho" and d % 2 == 1 and d % 3 == 0: g0 *= cyc(d)**(M // d)
        if name == "chi" and d <= M // 2 and d % 2 and d % 3: g1 *= cyc(d)**(M // (2 * d))
        if name == "rho" and d % 2 == 0 and d % 3: g1 *= cyc(d)**(M // d)
    return g0, g1
