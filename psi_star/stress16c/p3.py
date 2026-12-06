"""Round 16c, block 3 (Priority 3): one new test for each of Theorems 112, 114, 115, 118 and Lemma P88. Exact.

 112  the eight evaluations with a_k, b_k (Schur's polynomials) against N(r, s)/(Q)_inf, to Q^400
 114  the coefficients of u_{-kappa} in rule(A_3(2, l)), l = 1, 2, from my rule (m15b.S_kappa with phi_3) against
      Q^{i^2-2i} z01/(Q)_{2i}, -Q^{i^2-i-1} z00/(Q)_{2i+1} (l = 1) and -Q^{i^2-2i} z10/(Q)_{2i}, Q^{i^2-i} z11/(Q)_{2i+1} (l = 2),
      kappa <= 30, to Q^150
 115  the four sums with Q^{i^2-2i}, Q^{i^2-i} against N(1,2), N(3,2), Q^3 N(4,2), N(2,2) over (Q)_inf, to Q^400
 118  (Q)_inf z00 = T2, (Q)_inf z01 = T3, (Q)_inf z10 = T1, (Q)_inf z11 = T4, to Q^1000
 P88  D_k = X_0(k-1), e_k = X_1(k-1), X_s(L) = sum_n (-1)^n Q^{n(5n+1)/2 - 2sn} [L; floor((L-5n)/2) + s], k <= 120
"""
import sys, os, time, functools
HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("stress15d", "stress13d", "stress14b", "stress13c"):
    sys.path.insert(0, os.path.join(HERE, "..", d))
print = functools.partial(print, flush=True)
from lp import L, gb, ONE, ZERO
from m15 import trunc, mul, invpoch, phi, monomials, two_u_all
from p2 import schur, poch_fin, inv_fin, gbz
import m15b

T0 = time.time()
q = L.mono(1)


def mono(k):
    return L.mono(k)


def Nrs(r, s, N):
    out = ZERO
    for n in range(-80, 81):
        e1 = 35 * n * n + (7 * r - 5 * s) * n; e2 = 35 * n * n + (7 * r + 5 * s) * n + r * s
        if e1 < N:
            out = out + mono(e1)
        if e2 < N:
            out = out - mono(e2)
    return out


def ssum(seq, ex, den, N, start=0):
    """sum_{i >= start} Q^{ex(i)} seq(i)/(Q)_{den(i)} mod Q^N"""
    s = ZERO; i = start
    while True:
        e = ex(i)
        if e - 10 > N and i > 3:
            break
        x = seq(i)
        if not x.iszero():
            s = s + inv_fin(trunc(x * mono(e), N + 10), 1, 1, den(i), 1, N + 10)
        i += 1
    return trunc(s, N)


def main():
    print("== 16c.3 Priority 3: Theorems 112, 114, 115, 118, Lemma P88 ==")
    N = 400
    a, b = schur(70)          # i^2 - i <= N + 10 needs i <= 21, kappa <= 45
    Qinv = inv_fin(ONE, 1, 1, 'inf', 1, N)
    r112 = [ssum(lambda i: a[2 * i], lambda i: i * i - i, lambda i: 2 * i, N) == mul(Nrs(1, 1, N), Qinv, N),
            ssum(lambda i: b[2 * i], lambda i: i * i - i, lambda i: 2 * i, N) == trunc(q * mul(Nrs(3, 1, N), Qinv, N), N),
            ssum(lambda i: a[2 * i + 1], lambda i: i * i, lambda i: 2 * i + 1, N) == trunc(mono(4) * mul(Nrs(4, 1, N), Qinv, N), N),
            ssum(lambda i: b[2 * i + 1], lambda i: i * i, lambda i: 2 * i + 1, N) == mul(Nrs(2, 1, N), Qinv, N),
            ssum(lambda i: a[2 * i], lambda i: (i - 1) * (i - 2), lambda i: 2 * i - 1, N, 1) == trunc(mono(2) * mul(Nrs(1, 3, N), Qinv, N), N),
            ssum(lambda i: a[2 * i + 1], lambda i: (i - 1) ** 2, lambda i: 2 * i, N) == trunc(mono(3) * mul(Nrs(1, 4, N), Qinv, N), N),
            ssum(lambda i: b[2 * i], lambda i: (i - 1) * (i - 2), lambda i: 2 * i - 1, N, 1) == trunc(q * mul(Nrs(2, 4, N), Qinv, N), N),
            ssum(lambda i: b[2 * i + 1], lambda i: (i - 1) ** 2, lambda i: 2 * i, N) == trunc(q * mul(Nrs(2, 3, N), Qinv, N), N)]
    print("Theorem 112: the eight evaluations to Q^%d: %s   [%.0f s]" % (N, r112, time.time() - T0))
    r115 = [ssum(lambda i: a[2 * i], lambda i: i * i - 2 * i, lambda i: 2 * i, N) == mul(Nrs(1, 2, N), Qinv, N),
            ssum(lambda i: b[2 * i], lambda i: i * i - 2 * i, lambda i: 2 * i, N) == mul(Nrs(3, 2, N), Qinv, N),
            ssum(lambda i: a[2 * i + 1], lambda i: i * i - i, lambda i: 2 * i + 1, N) == trunc(mono(3) * mul(Nrs(4, 2, N), Qinv, N), N),
            ssum(lambda i: b[2 * i + 1], lambda i: i * i - i, lambda i: 2 * i + 1, N) == mul(Nrs(2, 2, N), Qinv, N)]
    print("Theorem 115: the four sums to Q^%d: %s   [%.0f s]" % (N, r115, time.time() - T0))
    # 118
    N2 = 1000
    def Tser(c1, c2, c3, c4):
        s = ZERO
        for n in range(-12, 13):
            e1 = 15 * n * n + c1 * n; e2 = 15 * n * n + c2 * n + c3
            if e1 < N2:
                s = s + mono(e1)
            if e2 < N2:
                s = s - mono(e2)
        return s
    T1, T2, T3, T4 = Tser(2, 8, 1, 0), Tser(-1, 11, 2, 0), Tser(-4, 14, 3, 0), Tser(-7, 17, 4, 0)
    Qinf = poch_fin(1, 1, N2, 1, N2)
    def z(ex, den):
        return ssum(lambda i: ONE, ex, den, N2)
    z00 = z(lambda j: j * j, lambda j: 2 * j); z01 = z(lambda j: j * j + j, lambda j: 2 * j + 1)
    z10 = z(lambda j: j * j + j, lambda j: 2 * j); z11 = z(lambda j: j * j + 2 * j, lambda j: 2 * j + 1)
    r118 = [mul(Qinf, z00, N2) == trunc(T2, N2), mul(Qinf, z01, N2) == trunc(T3, N2), mul(Qinf, z10, N2) == trunc(T1, N2),
            mul(Qinf, z11, N2) == trunc(T4, N2)]
    print("Theorem 118: (Q)z = T_a for the four Rogers series to Q^%d: %s   [%.0f s]" % (N2, r118, time.time() - T0))
    # P88
    K = 120
    e = [ONE, ZERO]; D = [ZERO, ONE]
    for k in range(0, K):
        e.append(e[k + 1] + mono(k) * e[k]); D.append(D[k + 1] + mono(k) * D[k])
    def X(s, Lv):
        out = ZERO
        for n in range(-40, 41):
            low = (Lv - 5 * n) // 2 + s
            t = gbz(Lv, low)
            if not t.iszero():
                ex = n * (5 * n + 1) // 2 - 2 * s * n
                out = out + t * mono(ex) * (-1) ** (n % 2)
        return out
    rP88 = (all(D[k] == X(0, k - 1) for k in range(1, K + 1)), all(e[k] == X(1, k - 1) for k in range(1, K + 1)))
    print("Lemma P88: Schur's identities for kappa <= %d: %s   [%.0f s]" % (K, rP88, time.time() - T0))
    # 114: coefficients of u_{-kappa} in rule(A_3(2, l)) from my rule
    N3 = 150
    two_u = two_u_all(N3 + 10, -(N3 + 40), 8)
    vmin = min(u.e for u in two_u.values() if not u.iszero())
    W = N3 + 20 + max(0, -vmin) + 5
    mono3 = monomials(phi(3))
    z00s, z01s, z10s, z11s = [trunc(x, W) for x in (z00, z01, z10, z11)]
    out114 = []
    for l in (1, 2):
        S, nch = m15b.S_kappa(2, l, 1, W, vmin)
        ok = True
        for K_ in range(0, 31):
            coef = ZERO
            for (aa, bb), c in mono3.items():
                ka = K_ - aa
                if ka in S:
                    coef = coef + S[ka].shift(-bb - aa) * c
            i = K_ // 2
            if K_ % 2 == 0:
                tgt = (mono(i * i - 2 * i) * (z01s if l == 1 else -z10s))
                tgt = inv_fin(trunc(tgt, W), 1, 1, 2 * i, 1, W)
            else:
                tgt = (mono(i * i - i - 1) * (-z00s) if l == 1 else mono(i * i - i) * z11s)
                tgt = inv_fin(trunc(tgt, W), 1, 1, 2 * i + 1, 1, W)
            ok &= trunc(coef, N3) == trunc(tgt, N3)
        out114.append(ok)
    print("Theorem 114: the coefficients of u_-kappa in rule(A_3(2, l)), kappa <= 30, l = 1, 2, to Q^%d: %s   [%.0f s]" % (
        N3, out114, time.time() - T0))


if __name__ == "__main__":
    main()
