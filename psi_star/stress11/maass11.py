"""Round 11, Priority 1: Lemma P74 and Theorem 98 of v95 (the two Maass forms of Bringmann-Lovejoy-Rolen as a vector), own code.
 a: exact integer series (Python ints):
    - the positive halves: the lattice sums over Q(r) > 0 with Zwegers' weight rho_A against q^{11/60} G(-1;q), q^{59/60} G(-q;q)
    - the negative halves: the lattice sums over Q(r) < 0 with rho_A^perp (Lemma P74 (i), (ii)) against the cone sums P1, P3 of v85, v93
      (coset convention X = 10n+3 / 10n+1, Y = 6nu+1) and against the double sums (Theorem 103: P1 = -Ghat(-1), P3 = -Q^{-1} Ghat(-1/Q))
 b: U(-1/tau) = N U(tau) and U(tau+1) = diag(e(11/60), e(59/60)) U(tau) from the K_0-series, with the coefficients taken from the
    q-series G(-1;q), G(-q;q) (positive) and the double sums (negative); v >= 0.6 at tau and -1/tau, one point with v = 0.6;
    control: the negative halves with the other sign
 c: u_a = 0 for a_1 or a_2 in 1/2 + Z (Lemma P74, Remark), from the lattice definition with rho weights, at one tau"""
import sys
import time
from fractions import Fraction as Fr
import mpmath as mp

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


# ------------------------------------------------------------ exact series (integer lists, index = exponent)
def mul(a, b, L):
    out = [0] * L
    for i, x in enumerate(a[:L]):
        if x:
            for j, y in enumerate(b[:L - i]):
                if y:
                    out[i + j] += x * y
    return out


def poch_inf(L):
    s = [0] * L
    s[0] = 1
    for k in range(1, L):
        for n in range(L - 1, k - 1, -1):
            s[n] -= s[n - k]
    return s


def inv_poch(m, L):
    s = [0] * L
    s[0] = 1
    for k in range(1, m + 1):
        for n in range(k, L):
            s[n] += s[n - k]
    return s


def poch_fin(m, L):
    s = [0] * L
    s[0] = 1
    for k in range(1, m + 1):
        for n in range(L - 1, k - 1, -1):
            s[n] -= s[n - k]
    return s


def G_series(shift, L):
    """G(-q^shift; q) = sum (-1)^n q^{n(n+1)/2 + shift n} (q;q)_n"""
    out = [0] * L
    n = 0
    while n * (n + 1) // 2 + shift * n < L:
        e = n * (n + 1) // 2 + shift * n
        for i, c in enumerate(poch_fin(n, L - e)):
            out[e + i] += (-1) ** n * c
        n += 1
    return out


def double_P1(L):
    """2 P1 = -(Q;Q)_inf sum_{a,b>=1} Q^{ab}/(Q;Q)_{a+b-1}   (times 2: integers)"""
    s = [0] * L
    for a in range(1, L):
        for b in range(1, L):
            if a * b >= L:
                break
            for i, c in enumerate(inv_poch(a + b - 1, L - a * b)):
                s[a * b + i] += c
    return [-v for v in mul(poch_inf(L), s, L)]


def double_P3(L):
    """2 P3 = -2 Q^{-1} Ghat(-1/Q), Ghat(-1/Q) = (Q)_inf {sum_{a>=1} Q^{1-a}[1/2 sum_{b=a}^{a+2} + sum_{b>=a+3}] Q^{ab}/(Q)_{a+b-1}
    - Q/2 - Q/(2(1-Q))}; computed as 2*Ghat to order L+1, then shifted"""
    L1 = L + 2
    s = [0] * L1
    for a in range(1, L1):
        for b in range(a, L1 + a + 2):
            e = 1 - a + a * b
            if e >= L1:
                break
            w = 1 if b <= a + 2 else 2
            for i, c in enumerate(inv_poch(a + b - 1, L1 - e)):
                s[e + i] += w * c
    # - Q - Q/(1-Q) (times 2 already: 2 * (1/2) = 1)
    s[1] -= 1
    for n in range(1, L1):
        s[n] -= 1
    G2 = mul(poch_inf(L1), s, L1)     # 2 Ghat(-1/Q)
    assert G2[0] == 0
    return [-G2[n + 1] for n in range(L)]


def cone(L, X0):
    """2 * sum w (-1)^{n+nu} Q^{E}, |X| <= |Y|, X = 10n + X0, Y = 6nu + 1, E = (3nu^2+nu)/2 - (5n^2 + (X0) n)/2 ... general:
    E = (Y^2 - 1)/24 - (X^2 - X0^2)/40 with X0 = 3 (P1) or 1 (P3) -> exponents (3nu^2+nu)/2 - (5n^2+3n)/2, resp. - (5n^2+n)/2"""
    out = [0] * L
    numax = int((L * 4) ** 0.5) + 5
    for nu in range(-numax * 3, numax * 3 + 1):
        Y = abs(6 * nu + 1)
        for n in range(-(Y // 10) - 2, Y // 10 + 2):
            X = abs(10 * n + X0)
            if X > Y:
                continue
            E = (3 * nu * nu + nu) // 2 - (5 * n * n + X0 * n) // 2
            if 0 <= E < L:
                out[E] += (2 if X < Y else 1) * (-1) ** ((n + nu) % 2)
            elif E < 0:
                raise ValueError("negative exponent")
    return out


def zwegers_halves(L, a1, a2):
    """the lattice sums of Lemma P74 (ii) with rho_A (Q > 0) and rho_A^perp (Q < 0), r = (n + a1, nu + a2), A = diag(5, -3):
    returns dicts {exponent m (Fraction) : 2 * coefficient} for Q(r) > 0 and Q(r) < 0, |m| < L. The sign (-1)^{n+nu} is
    e(B(r, b)) e(-(a1 - a2)/2) with b = (1/10, 1/6) (Lemma P74 (i))."""
    pos, neg = {}, {}
    R = int((L * 2) ** 0.5) + 6
    for n in range(-6 * R, 6 * R + 1):
        for nu in range(-6 * R, 6 * R + 1):
            r1, r2 = n + a1, nu + a2
            Qr = (5 * r1 * r1 - 3 * r2 * r2) / 2
            if abs(Qr) >= L:
                continue
            sgn = (-1) ** ((n + nu) % 2)
            if Qr > 0:
                # rho_A = 1/2 (1 - sgn(B(r,c1) B(r,c2))), B(r,c1) B(r,c2) = 15 (r2 - r1)(r2 + r1) (up to a positive factor)
                prod = (r2 - r1) * (r2 + r1)
                w2 = 1 - (1 if prod > 0 else (-1 if prod < 0 else 0))
                if w2:
                    pos[Qr] = pos.get(Qr, 0) + w2 * sgn
            elif Qr < 0:
                prod = (5 * r1 + 3 * r2) * (5 * r1 - 3 * r2)      # B(r, c1perp) B(r, c2perp), c1perp = (1,-1), c2perp = (1,1)
                w2 = 1 - (1 if prod > 0 else (-1 if prod < 0 else 0))
                if w2:
                    neg[Qr] = neg.get(Qr, 0) + w2 * sgn
    return pos, neg


def part_a(L=400):
    print("(a) exact series to Q^%d (coefficients of 2x the series, integers)" % L)
    G1 = G_series(0, L)       # G(-1;q)
    G3 = G_series(1, L)       # G(-q;q)
    P1c, P3c = cone(L, 3), cone(L, 1)
    P1d, P3d = double_P1(L), double_P3(L)
    d1 = [k for k in range(L) if P1c[k] != P1d[k]]
    d3 = [k for k in range(L) if P3c[k] != P3d[k]]
    print("   M8: 2 P1 (cone sum) against the double sum -(Q)_inf sum Q^{ab}/(Q)_{a+b-1}: mismatches %s %s" % (d1[:5], el()))
    print("   M9: 2 P3 (cone sum) against -2 Q^{-1} Ghat(-1/Q) (v93 §1): mismatches %s; 2P3 = %s ... %s" % (d3[:5], P3c[:10], el()))
    Lz = 120
    for j, (a1, a2), off_pos, Gs, off_neg, Pc in ((1, (Fr(3, 10), Fr(1, 6)), Fr(11, 60), G1, Fr(-11, 60), P1c),
                                                 (3, (Fr(-1, 10), Fr(1, 6)), Fr(59, 60), G3, Fr(1, 60), P3c)):
        pos, neg = zwegers_halves(Lz, a1, a2)
        bad_p = [m for m in pos if m >= 0 and (m - off_pos).denominator == 1 and int(m - off_pos) < Lz - 2 and pos[m] != 2 * Gs[int(m - off_pos)]]
        stray_p = [m for m in pos if (m - off_pos).denominator != 1]
        miss_p = [k for k in range(Lz - 2) if Gs[k] != 0 and (k + off_pos) not in pos]
        # negative: Q^{|m|} with |m| = k + off_neg  ->  coefficient of Q^k in P
        bad_n = [m for m in neg if ((-m) - off_neg).denominator == 1 and int(-m - off_neg) < Lz - 2 and neg[m] != Pc[int(-m - off_neg)]]
        stray_n = [m for m in neg if ((-m) - off_neg).denominator != 1]
        miss_n = [k for k in range(Lz - 2) if Pc[k] != 0 and -(k + off_neg) not in neg]
        print("   j = %d, a = (%s, %s): positive half against q^%s G(-q^%d; q): %d mismatches, %d off-class, %d missing; "
              "negative half against Q^%s P%d (cone sums): %d mismatches, %d off-class, %d missing (to |m| = %d) %s" %
              (j, a1, a2, off_pos, 0 if j == 1 else 1, len(bad_p), len(stray_p), len(miss_p), off_neg, j, len(bad_n), len(stray_n), len(miss_n), Lz - 2, el()))
    return G1, G3, P1d, P3d


def U_vec(tau, coef1, coef3, sign_neg=1):
    """U = (u1, u3), u_j = sqrt(v) sum_m c(m) K0(2 pi |m| v) e(m u); coef: list of (m, c) with c the coefficient (not doubled)"""
    u, v = mp.re(tau), mp.im(tau)
    out = []
    for coef in (coef1, coef3):
        s = mp.mpc(0)
        for m, c in coef:
            if m < 0:
                c = sign_neg * c
            s += c * mp.besselk(0, 2 * mp.pi * abs(m) * v) * mp.exp(2j * mp.pi * m * u)
        out.append(mp.sqrt(v) * s)
    return mp.matrix(out)


def part_b():
    mp.mp.dps = 40
    L = 70
    G1, G3 = G_series(0, L), G_series(1, L)
    P1d, P3d = double_P1(L), double_P3(L)
    c1 = [(mp.mpf(11) / 60 + k, G1[k]) for k in range(L) if G1[k]] + [(-(mp.mpf(k) - mp.mpf(11) / 60), mp.mpf(P1d[k]) / 2) for k in range(L) if P1d[k]]
    c3 = [(mp.mpf(59) / 60 + k, G3[k]) for k in range(L) if G3[k]] + [(-(mp.mpf(k) + mp.mpf(1) / 60), mp.mpf(P3d[k]) / 2) for k in range(L) if P3d[k]]
    s1, s2 = mp.sin(mp.pi / 5), mp.sin(2 * mp.pi / 5)
    N = (2 / mp.sqrt(5)) * mp.matrix([[-s2, s1], [s1, s2]])
    D = mp.matrix([[mp.exp(2j * mp.pi * mp.mpf(11) / 60), 0], [0, mp.exp(2j * mp.pi * mp.mpf(59) / 60)]])
    print("\n(b) Theorem 98 from the K0-series (40 digits; coefficients from G(-1;q), G(-q;q) and the double sums, to |m| < %d)" % L)
    print("    |U(-1/tau) - N U(tau)|/|U|, |U(tau+1) - D U(tau)|/|U|; control: negative halves with the other sign; N^2 - 1")
    print("    |N^2 - 1| = %s" % mp.nstr(mp.mnorm(N * N - mp.eye(2), 1), 3))
    for tau in (mp.mpc(0, 1), mp.mpc(0.3, 0.8), mp.mpc(-0.45, 1.1), mp.mpc(0.25, 0.6), mp.mpc(-0.6, 0.8), mp.mpc(0.1, 0.62)):
        U, Um, Up = U_vec(tau, c1, c3), U_vec(-1 / tau, c1, c3), U_vec(tau + 1, c1, c3)
        Uc, Umc = U_vec(tau, c1, c3, -1), U_vec(-1 / tau, c1, c3, -1)
        nU = mp.mnorm(U, 1)
        print("   tau = %-12s v = %.3f, v(-1/tau) = %.3f: S %s, T %s; control S %s (|U| %s)" %
              (mp.nstr(tau, 3), float(mp.im(tau)), float(mp.im(-1 / tau)), mp.nstr(mp.mnorm(Um - N * U, 1) / nU, 3),
               mp.nstr(mp.mnorm(Up - D * U, 1) / nU, 3), mp.nstr(mp.mnorm(Umc - N * Uc, 1) / mp.mnorm(Uc, 1), 3), mp.nstr(nU, 3)))


def part_c():
    mp.mp.dps = 30
    tau = mp.mpc(0.21, 0.83)
    print("\n(c) u_a for a1 or a2 in 1/2 + Z, from the lattice definition (rho weights; phase e(B(r, b)) with b = (1/10, 1/6)), tau = %s" % mp.nstr(tau, 3))
    b = (Fr(1, 10), Fr(1, 6))
    u, v = mp.re(tau), mp.im(tau)

    def phi(a1, a2):
        """exact rational r, Q(r), weights; transcendental factors at the working precision"""
        s = mp.mpc(0)
        big = mp.mpf(0)
        R = 40
        for n in range(-R, R + 1):
            for nu in range(-R, R + 1):
                r1, r2 = n + a1, nu + a2
                Qr = (5 * r1 * r1 - 3 * r2 * r2) / 2
                if Qr == 0:
                    continue
                pr = (r2 - r1) * (r2 + r1) if Qr > 0 else (5 * r1 + 3 * r2) * (5 * r1 - 3 * r2)
                w = Fr(1 - (pr > 0) + (pr < 0), 2)
                if w == 0:
                    continue
                fq = lambda f: mp.mpf(f.numerator) / f.denominator
                ph = fq(Qr) * u + fq(5 * r1 * b[0] - 3 * r2 * b[1])
                t = fq(w) * mp.exp(2j * mp.pi * ph) * mp.besselk(0, 2 * mp.pi * abs(fq(Qr)) * v)
                s += t
                big = max(big, abs(t))
        return mp.sqrt(v) * s, big
    for a in ((Fr(1, 2), Fr(1, 6)), (Fr(3, 10), Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(7, 10), Fr(-1, 2)), (Fr(1, 2), Fr(5, 6)),
              (Fr(3, 10), Fr(1, 6)), (Fr(-1, 10), Fr(1, 6))):
        val, big = phi(*a)
        print("   a = (%s, %s): |Phi_{a,b}| = %s (largest term %s)" % (a[0], a[1], mp.nstr(abs(val), 3), mp.nstr(big, 3)))


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c}[sys.argv[1]]()
