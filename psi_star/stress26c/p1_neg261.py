# 26c, Priority 1: v243 Theorem 261 (f), negative base, for (a) Euler's product and (b) Cohen's sigma*, with the linear forms
# computed directly. G_0(z; Q) = sum (Q;Q)_n z^n (v239 Lemma P320 with a = 0), z_0 = q, Q = q (Euler) or q^2 (sigma*):
#   G_0(q; q) = (1 - (q;q)_inf)/q,   G_0(q; q^2) = -sigma*(q)/(2q),   sigma*(q) = -2 sum q^{n+1}(q^2;q^2)_n.
# Pade data of Lemma P320 (b) at a = 0; iteration (1 - z) G(z) = 1 - Qz G(Qz): W_{i+1} = -Q^{i+1} z_0 W_i,
# U_{i+1} = (1 - Q^i z_0) U_i - W_i, V_{i+1} = (1 - Q^i z_0) V_i, so W_k G(Q^k z_0) = U_k + V_k G(z_0);
# B = Q_M(Q^k z_0) V_k, A = W_k P_M(Q^k z_0) - Q_M(Q^k z_0) U_k, k = floor(3M/2); g_M = prod Phi_d^{N_d} with the N_d of
# Theorem 261 (a), (b). At b = -2, -3, -5, -7 (and 2, 3): g_M(b) | b^D B(1/b), b^D A(1/b); log_|b||B(1/b)|; the finite-M
# exponent 1 + alpha_M/beta_M (limits 2.2828..., 2.8420...).
import sys, time, math
import mpmath as mp
from flint import fmpz_poly

def P(c): return fmpz_poly(c)
def qp(e, c=1): return fmpz_poly([0] * e + [c])
def poch(a0, L, step):          # (q^{a0}; q^step)_L with factors 1 - q^{a0 + step i}
    r = P([1])
    for i in range(L): r *= P([1]) - qp(a0 + step * i)
    return r
def qbin(M, j, d):
    num = poch(d, M, d); den = poch(d, j, d) * poch(d, M - j, d)
    qq, r = divmod(num, den); assert r == 0; return qq

def build(M, delta, k):
    # e_j = (-1)^j [M; j]_Q Q^{C(j,2)} (Q^{M+2-j}; Q)_j ;  p_m = sum_j (-1)^j [M; j]_Q Q^{C(j,2)} (Q^{M+2-j}; Q)_j (Q; Q)_{m-j}
    d = delta
    e = [qbin(M, j, d) * qp(d * j * (j - 1) // 2) * poch(d * (M + 2 - j), j, d) * ((-1)**j) for j in range(M + 1)]
    pm = []
    for m in range(M + 1):
        s = P([])
        for j in range(m + 1):
            s += qbin(M, j, d) * qp(d * j * (j - 1) // 2) * poch(d * (M + 2 - j), j, d) * poch(d, m - j, d) * ((-1)**j)
        pm.append(s)
    zk = qp(d * k + 1)
    QM = P([]); PM = P([]); zp = P([1])
    for j in range(M + 1):
        QM += e[j] * zp; PM += pm[j] * zp; zp *= zk
    W, U, V = P([1]), P([]), P([1])
    for i in range(k):
        zi = qp(d * i + 1)
        W, U, V = -qp(d * (i + 1) + 1) * W, (P([1]) - zi) * U - W, (P([1]) - zi) * V
    return QM * V, W * PM - QM * U

def gM(M, k, fam):
    g = P([1])
    for d in range(1, 2 * M + 3):
        if fam == "a": Nd = min((M + 1) // d + M // d, k // d)
        else:
            if d % 2 == 0: continue
            Nd = min((M + 1) // d + M // d, (k + (d - 1) // 2) // d)
        if Nd > 0: g *= fmpz_poly.cyclotomic(d)**Nd
    return g

def rev_int(Pl, b, D):
    c = [int(v) for v in Pl.coeffs()]
    return sum(v * b**(D - i) for i, v in enumerate(c))

def xi(fam, b):
    qq = mp.mpf(1) / b
    if fam == "a": return (1 - mp.qp(qq, qq)) / qq
    s = mp.mpf(0); n = 0; term = qq; pc = mp.mpf(1)
    while True:
        s += qq**(n + 1) * pc
        n += 1; pc *= (1 - qq**(2 * n))
        if abs(qq**(n + 1)) < mp.mpf(10)**(-mp.mp.dps - 5): break
    sig = -2 * s
    return -sig / (2 * qq)

if __name__ == "__main__":
    t0 = time.time()
    for fam, delta, lim in (("a", 1, "2.282804"), ("b", 2, "2.842035")):
        print("== (%s) %s, delta = %d, k = floor(3M/2); limit %s ==" % (fam, "Euler" if fam == "a" else "sigma*", delta, lim))
        for M in (6, 12, 18, 24, 30):
            k = (3 * M) // 2
            B, A = build(M, delta, k); g = gM(M, k, fam)
            divs = divmod(B, g)[1] == 0 and divmod(A, g)[1] == 0
            Dg = max(B.degree(), A.degree())
            row = []
            for b in (2, 3, -2, -3, -5, -7):
                E = (Dg + 10) + 0  # generous precision below
                mp.mp.dps = int((Dg + 4 * M * M) * math.log10(abs(b))) + 100   # E - D = kappa (a), 2 kappa (b) per M^2, plus O(M); the first version (Dg + 2M^2) was too short for sigma*
                Bi, Ai = rev_int(B, b, Dg), rev_int(A, b, Dg)
                gi = int(g(b)); assert Bi % gi == 0 and Ai % gi == 0
                LbD = mp.mpf(Bi) * xi(fam, b) - Ai
                lb = mp.log(abs(b))
                qM = abs(mp.mpf(Bi)) / abs(gi); lM = abs(LbD) / abs(gi)
                al = mp.log(qM) / lb / M**2; be = -mp.log(lM) / lb / M**2
                row.append("b=%d: %.2f %.4f" % (b, float(mp.log(abs(mp.mpf(Bi))) / lb - Dg), float(1 + al / be)))
            print("  M = %2d: g_M | B, A: %s; %s [%.0f s]" % (M, divs, " | ".join(row), time.time() - t0), flush=True)
    print("(columns per b: log_|b| |B(1/b)|, 1 + alpha_M/beta_M)")
