"""Round 15c, block 2: Theorem 125 (v125), the collapse for k = 3, coefficient by coefficient in the formal u_{-kappa}.

Own code. Series in r = Q^{1/2} (exponents in half units). Rule side from v101 (1.1) at 1/Q (k = 3, chi_i = [l > i]):
  F_1: sum_{0<=n1<=m} Q^{e0}[m-n1+c1; c1]/(Q)_c sum_j (-1)^j [c; j] Q^{j(j-1)/2+(1-m)j} u_{j-c},
       c1 = 2n1+chi1, c = 2n1+2m+chi, e0 = -(n1^2+n1)-(m^2+m)-(m-n1)c1+mc;
  F_3: -sum Q^{e0'}[m-n1+c1; c1]/(Q)_c sum_j (-1)^j [c; j] Q^{j(j-1)/2+(2-m)j-c-1} u_{j-c-1},
       c1 = 2n1+chi1-1, c = 2n1+2m+chi-2, e0' = -n1^2-m^2-(m-n1)c1+mc.
Formula side: h_kappa, h'_kappa of Theorem 125 with Z_l, zeta_l read off from Step 4 of the proof:
  Z_1 = sum_t Q^{t^2}(-r;Q)_t/(Q)_{2t}, Z_2 = r sum_{t>=1} Q^{t^2-t}(-r;Q)_t/(Q)_{2t-1}, Z_3 = r sum_t Q^{t^2+t}(-r;Q)_t/(Q)_{2t},
  zeta_1 = sum_a Q^{a^2+a}(-Q;Q)_a/(Q)_{2a+1}, zeta_2 = sum_a Q^{a^2}(-Q;Q)_a/(Q)_{2a}, zeta_3 = Q sum_a Q^{a^2+2a}(-Q;Q)_a/(Q)_{2a+1}.
 a  the products of Observation M26 (b) for zeta_l (a check of my reading of the constants), to Q^200
 b  h_kappa (F_1) and h'_kappa (F_3) from the rule against the formulas, to Q^150, l = 1, 2, 3, all kappa that contribute
"""
import sys, os, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress13d"))
import flint
from lp import L, gb, poch, ONE, ZERO   # noqa: E402

P = flint.fmpz_poly
T0 = time.time()


def trunc(x, N):
    if x.iszero():
        return x
    e, c = x.coeffs()
    keep = N - e
    if keep <= 0:
        return ZERO
    return L(e, P(c[:keep]))


def mul(a, b, N):
    if a.iszero() or b.iszero():
        return ZERO
    return trunc(trunc(a, N - b.e) * trunc(b, N - a.e), N)


def Qr(x):
    """substitute Q = r^2 in a Laurent polynomial in Q."""
    if x.iszero():
        return x
    e, c = x.coeffs()
    cc = [0] * (2 * (len(c) - 1) + 1)
    for k, a in enumerate(c):
        cc[2 * k] = a
    return L(2 * e, P(cc))


_inv = {}


def invpoch_r(n, N):
    """1/(Q;Q)_n in r, mod r^N."""
    key = (n, N)
    if key not in _inv:
        if n == 0:
            _inv[key] = ONE
        else:
            geo = L(0, P([1 if k % (2 * n) == 0 else 0 for k in range(N)]))
            _inv[key] = mul(invpoch_r(n - 1, N), geo, N)
    return _inv[key]


def poch_r(a_e, sign, n):
    """(sign * r^{a_e}; Q)_n in r: prod_{i<n} (1 - sign r^{a_e + 2i})."""
    x = ONE
    for i in range(n):
        x = x * (1 - L.mono(a_e + 2 * i) * sign)
    return x


def chis(l):
    return int(l > 1), int(l > 2)


def rule_coeffs(l, three, N):
    """dict kappa -> coefficient series (in r, mod r^N) of u_{-kappa} in rule(F_1(3,l)) or rule(F_3(3,l))."""
    x1, x2 = chis(l)
    chi = x1 + x2
    out = {}
    for m in range(0, 60):
        for n1 in range(0, m + 1):
            if not three:
                c1 = 2 * n1 + x1; c = 2 * n1 + 2 * m + chi
                e0 = -(n1 * n1 + n1) - (m * m + m) - (m - n1) * c1 + m * c
            else:
                c1 = 2 * n1 + x1 - 1; c = 2 * n1 + 2 * m + chi - 2
                e0 = -n1 * n1 - m * m - (m - n1) * c1 + m * c
            if c < 0 or c1 < 0:
                continue
            b1 = gb(m - n1 + c1, c1)
            if b1.iszero():
                continue
            for j in range(0, c + 1):
                if not three:
                    ex = e0 + j * (j - 1) // 2 + (1 - m) * j
                    ka = c - j
                else:
                    ex = e0 + j * (j - 1) // 2 + (2 - m) * j - c - 1
                    ka = c + 1 - j
                # coefficient Q^ex b1 [c;j]/(Q)_c (-1)^j = Q^ex b1 (-1)^j /((Q)_j (Q)_{c-j})
                lowest = ex + b1.e
                if 2 * lowest >= N:
                    continue
                t = Qr((b1).shift(ex))
                t = mul(mul(t, invpoch_r(j, N + 40), N + 40), invpoch_r(c - j, N + 40), N)
                if j % 2:
                    t = -t
                if three:
                    t = -t
                out[ka] = out.get(ka, ZERO) + t
    return {k: trunc(v, N) for k, v in out.items()}


def Zz(l, N):
    Z = ZERO
    for t in range(0, 40):
        if l == 1:
            e = 2 * t * t; den = 2 * t; extra = 0
        elif l == 2:
            if t == 0:
                continue
            e = 2 * (t * t - t); den = 2 * t - 1; extra = 1
        else:
            e = 2 * (t * t + t); den = 2 * t; extra = 1
        if e >= N + 10:
            break
        Z = Z + mul(poch_r(1, -1, t).shift(e + extra), invpoch_r(den, N + 10), N + 10)
    zeta = ZERO
    for a in range(0, 40):
        if l == 1:
            e = 2 * (a * a + a); den = 2 * a + 1
        elif l == 2:
            e = 2 * a * a; den = 2 * a
        else:
            e = 2 * (a * a + 2 * a) + 2; den = 2 * a + 1
        if e >= N + 10:
            break
        zeta = zeta + mul(poch_r(2, -1, a).shift(e), invpoch_r(den, N + 10), N + 10)
    return trunc(Z, N + 10), trunc(zeta, N + 10)


def even_part(x):
    if x.iszero():
        return x
    e, c = x.coeffs()
    cc = [a if (e + k) % 2 == 0 else 0 for k, a in enumerate(c)]
    return L(e, P(cc))


def block_a(NQ=200):
    print(f"== 15c.2a zeta_l against the products of M26 (b), to Q^{NQ} ==")
    N = 2 * NQ
    qinf = trunc(Qr(poch(NQ + 5)), N)
    ok = True
    prods = {1: (4, 10, 14, 0), 2: (6, 8, 14, 0), 3: (2, 12, 14, 1)}
    for l in (1, 2, 3):
        _, zeta = Zz(l, N)
        a1, a2, a3, sh = prods[l]
        pr = ONE
        for a in (a1, a2, a3):
            for k in range(0, NQ // 14 + 2):
                pr = trunc(pr * (1 - L.mono(2 * (a + 14 * k))), N + 2)
        pr = pr.shift(2 * sh)
        good = mul(qinf, zeta, N) == trunc(pr, N)
        ok &= good
        print(f"  l={l}: (Q)_inf zeta_l = product: {good}")
    return ok


def block_b(NQ=300):
    print(f"== 15c.2b Theorem 125: coefficients of u_(-kappa), F_1 and F_3, to Q^{NQ} ==")
    N = 2 * NQ
    ok = True
    for l in (1, 2, 3):
        x1, x2 = chis(l)
        chi = x1 + x2
        Z, zeta = Zz(l, N + 40)
        for three in (False, True):
            t1 = time.time()
            R = rule_coeffs(l, three, N)
            bad = []
            for ka in range(0 if not three else 1, 60):
                if not three:
                    if ka % 2 == 0:
                        i = ka // 2
                        phi = mul(Z, poch_r(1, -1, i).shift(i * i - 2 * i), N + 40)
                        h = mul(even_part(phi), invpoch_r(2 * i, N + 40), N) * ((-1) ** chi)
                    else:
                        i = (ka - 1) // 2
                        h = mul(zeta, poch_r(2, -1, i).shift(i * (i - 1)), N + 40)
                        h = mul(h, invpoch_r(2 * i + 1, N + 40), N) * (-((-1) ** chi))
                else:
                    if ka % 2 == 1:
                        i = (ka - 1) // 2
                        phi = mul(Z, poch_r(1, -1, i).shift(i * i - 4 * i - 3), N + 40)
                        h = mul(even_part(phi), invpoch_r(2 * i, N + 40), N) * ((-1) ** (chi + 1))
                    else:
                        i = ka // 2
                        h = mul(zeta, poch_r(2, -1, i - 1).shift(i * i - 5 * i), N + 40)
                        h = mul(h, invpoch_r(2 * i - 1, N + 40), N) * ((-1) ** chi)
                h = trunc(h, N)
                rv = R.get(ka, ZERO)
                if not (rv == h):
                    bad.append(ka)
            extra = [k for k in R if k >= 60 and not R[k].iszero()]
            ok &= not bad and not extra
            print(f"  l={l} {'F_3' if three else 'F_1'}: kappa < 60 agree to Q^{NQ}: {not bad} {bad[:6]}; nonzero rule coefficients with kappa >= 60: {extra[:3]}  [{time.time() - t1:.0f}s]")
    return ok


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "ab"
    r = {}
    if "a" in which: r["a"] = block_a()
    if "b" in which: r["b"] = block_b()
    print("15c.2 results:", r, f"({time.time() - T0:.0f}s)")
