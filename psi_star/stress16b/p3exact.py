"""Round 16b, block 6 (Priority 3): Lemmas P94, P95, P96, P100 (ii) and Observations M19, M21 as exact series in p
(integer coefficients, flint; ser.py from my round 16a), to p^300.

Notation of v113-v119: q = p^2; F(y) = sum_r y^r p^{r^2+r}/(p^3;p^2)_r; w_s = p^{s(s+1)/2}/(p^2;p^2)_s;
G(e) = sum_s w_s F(e p^{-s}) (the double sum sum_{r,s} e^r p^{r^2+r-rs+s(s+1)/2}/((p^3;p^2)_r (p^2;p^2)_s));
Ft(y) = -(1-p) sum_{k>=1} y^{-k} p^{k(k-1)}/(-p/y;p^2)_k; G'(e) = -(1-p) sum_{s>=0,k>=1} e^k p^{s(s+1)/2+sk+k(k-1)}/((p^2;p^2)_s (-e p^{s+1};p^2)_k);
third order nu(q) = sum q^{n(n+1)}/(-q;q^2)_{n+1}, psi(q) = sum_{n>=1} q^{n^2}/(q;q^2)_n, phi(q) = sum q^{n^2}/(-q^2;q^2)_n;
omega0(Y) = sum_s p^{s(s+1)/2} Y^s/(q;q)_s; f(z) = sum_n (p;q)_n z^n.
"""
import time
import ser
from ser import neg, scal, zero_upto, mono

T0 = time.time()
N = 301


def add(a, b, n=N):
    return ser.add(a, b, n)


def mul(a, b, n=N):
    return ser.mul(a, b, n)


def shift(a, k, n=N):
    return ser.shift(a, k, n)


def eq(a, b, n=N):
    return zero_upto(add(a, neg(b), n), n)


def one():
    return (0, [1])


def div1(s, k, c, n=N):
    """s / (1 - c p^k), c = +-1, k >= 1"""
    e, a = s
    a = list(a) + [0] * max(0, n - e - len(a))
    a = a[:max(0, n - e)]
    for i in range(k, len(a)):
        a[i] += c * a[i - k]
    return (e, a)


def mul1(s, k, c, n=N):
    """s * (1 - c p^k)"""
    return add(s, scal(shift(s, k, n), -c), n)


def poch(a0, step, cnt, sign, n=N):
    """prod_{i<cnt} (1 - sign p^{a0 + step i}) (cnt may be 'inf')"""
    r = one(); i = 0
    while cnt == 'inf' or i < cnt:
        k = a0 + step * i
        if k >= n:
            break
        r = mul1(r, k, sign, n); i += 1
    return r


def ipoch(s, a0, step, cnt, sign, n=N):
    """s / prod_{i<cnt} (1 - sign p^{a0+step i}), all exponents >= 1"""
    i = 0
    while cnt == 'inf' or i < cnt:
        k = a0 + step * i
        if k >= n:
            break
        s = div1(s, k, sign, n); i += 1
    return s


def Fy(eps, shiftp, n=N):
    """F(eps p^{shiftp}) = sum_r eps^r p^{r^2 + r + r shiftp}/(p^3;p^2)_r"""
    tot = (0, []); r = 0
    while True:
        ex = r * r + r + r * shiftp
        if ex >= n and r > 2:
            break
        t = ipoch(mono(ex, eps ** r), 3, 2, r, 1, n)
        tot = add(tot, t, n); r += 1
    return tot


def G(eps, n=N):
    tot = (0, [])
    s = 0
    while s * (s + 1) // 2 - s * s // 4 < n + 5:
        ws = ipoch(mono(s * (s + 1) // 2), 2, 2, s, 1, n + s * s)
        tot = add(tot, mul(ws, Fy(eps, -s, n + s * s), n), n)
        s += 1
    return tot


def main():
    print("== 16b.6 exact series (Priority 3): Lemmas P94-P96, P100 (ii), Observations M19, M21 ==")
    om1 = (0, [1, -1])        # 1 - p
    # third order functions
    def nu(sgn):              # nu(sgn p)
        tot = (0, []); m = 0
        while m * (m + 1) < N:
            t = ipoch(mono(m * (m + 1), sgn ** (m * (m + 1))), 1, 2, m + 1, -sgn, N)
            tot = add(tot, t); m += 1
        return tot
    psi = (0, []); m = 1
    while m * m < N:
        psi = add(psi, ipoch(mono(m * m), 1, 2, m, 1)); m += 1
    phi = (0, []); m = 0
    while m * m < N:
        phi = add(phi, ipoch(mono(m * m), 2, 2, m, -1)); m += 1
    nup, num_ = nu(1), nu(-1)
    F1, Fp, Fmp = Fy(1, 0), Fy(1, -1), Fy(-1, -1)
    p94iv = [eq(F1, mul(om1, num_)), eq(Fp, mul(om1, add(one(), scal(psi, 2)))), eq(Fmp, om1)]
    # P94 (iii)
    res3 = []
    for eps in (1, -1):
        al = (0, []); be = (0, []); l = 0
        while l * l < N:
            al = add(al, ipoch(mul(mono(l * l + 2 * l, eps ** l), poch(1, 2, l, -eps)), 2, 2, 2 * l, 1))
            be = add(be, ipoch(mul(mono(l * l + 3 * l + 1, eps ** l), poch(2, 2, l, -eps)), 2, 2, 2 * l + 1, 1))
            l += 1
        cs = [(0, []), (0, [])]
        gam = (0, []); s = 0
        while True:
            if s >= 2:
                c = add(om1, mul(add(mono(1), mono(-(s - 2), eps), 10 ** 9), cs[s - 2], 10 ** 9), 10 ** 9)
                cs.append(c)
            c = cs[s]
            if s * (s + 1) // 2 - s * s // 4 - 2 > N:
                break
            ws = ipoch(mono(s * (s + 1) // 2), 2, 2, s, 1, N + s * s)
            gam = add(gam, mul(ws, c, N))
            s += 1
        lhs = G(eps)
        rhs = add(add(mul(al, Fy(eps, 0)), mul(be, Fy(eps, -1))), gam)
        res3.append(eq(lhs, rhs))
        if eps == 1:
            al_p, be_p = al, be
        else:
            al_m, be_m = al, be
    print("P94 (iii) G(e) = a_e F(e) + b_e F(e/p) + g_e, e = +1, -1: %s;  (iv) F(1), F(1/p), F(-1/p): %s   [%.0f s]" % (
        res3, p94iv, time.time() - T0))
    # P95 (ii), (iii)
    def Ft(kind):
        """Ft at y = 1, 1/p, p (times 2), -1/p"""
        tot = (0, []); k = 1
        while True:
            if kind == "1":
                ex = k * (k - 1); t = ipoch(mono(ex), 1, 2, k, -1)        # (-p;p^2)_k
            elif kind == "1/p":
                ex = k * (k - 1) + k; t = ipoch(mono(ex), 2, 2, k, -1)   # y^{-k} = p^k, (-p^2;p^2)_k
            elif kind == "p":
                ex = k * (k - 1) - k; t = ipoch(mono(ex), 2, 2, k - 1, -1)  # (-1;p^2)_k = 2(-p^2;p^2)_{k-1}: this is 2 x term
            else:
                ex = k * (k - 1) + k; t = ipoch(mono(ex, (-1) ** k), 2, 2, k, 1)   # y = -1/p: y^{-k} = (-p)^k, (p^2;p^2)_k
            if ex > N + 2:
                break
            tot = add(tot, t); k += 1
        return scal(mul(om1, tot), -1)
    pinf_odd = poch(1, 2, 'inf', 1)      # (p;p^2)
    v95 = [eq(Ft("1"), scal(mul(om1, nup), -1)), eq(Ft("1/p"), scal(mul(om1, add(phi, (0, [-1]))), -1)),
           eq(shift(Ft("p"), 1), scal(mul(om1, phi), -1)), eq(Ft("-1/p"), scal(mul(om1, add(pinf_odd, (0, [-1]))), -1))]
    # (iii) at y = 1: F(1) - Ft(1) = (1-p) j(-p^2;p^2)/((p;p^2)(-p;p^2)), j(-p^2;p^2) = 2 (-p^2;p^2)^2 (p^2;p^2)
    jq = scal(mul(mul(poch(2, 2, 'inf', -1), poch(2, 2, 'inf', -1)), poch(2, 2, 'inf', 1)), 2)
    rhs = ipoch(ipoch(mul(om1, jq), 1, 2, 'inf', 1), 1, 2, 'inf', -1)
    v95iii = eq(add(F1, neg(Ft("1"))), rhs)
    print("P95 (ii) Ft(1), Ft(1/p), Ft(p), Ft(-1/p): %s;  (iii) at y = 1: %s   [%.0f s]" % (v95, v95iii, time.time() - T0))
    # P96: G'(e) by the definition (v114), and forms (iii), (iv), (v)
    out96 = []
    for eps in (1, -1):
        d = (0, []); s = 0
        while s * (s + 1) // 2 < N + 2:
            ws = ipoch(mono(s * (s + 1) // 2), 2, 2, s, 1)
            k = 1
            while s * k + k * (k - 1) < N:
                t = ipoch(mono(s * k + k * (k - 1), eps ** k), s + 1, 2, k, -eps)
                d = add(d, mul(ws, t)); k += 1
            s += 1
        d = scal(mul(om1, d), -1)
        f3 = (0, [])
        for nn in range(0, N):
            for s in range(0, N):
                ex = nn + s * nn + s * (s + 3) // 2
                if ex >= N:
                    break
                t = ipoch(mul(mono(ex, (-eps) ** (nn + 1)), poch(1, 2, nn, 1)), 2, 2, s, 1)
                f3 = add(f3, t)
        f3 = mul(om1, f3)
        # (iv) a_n = omega0(p^{n+1})
        f4 = (0, []); nn = 0
        while nn < N:
            a = (0, []); s = 0
            while s * (s + 1) // 2 + s * (nn + 1) < N:
                a = add(a, ipoch(mono(s * (s + 1) // 2 + s * (nn + 1)), 2, 2, s, 1)); s += 1
            f4 = add(f4, mul(mul(mono(nn, (-eps) ** (nn + 1)), poch(1, 2, nn, 1)), a)); nn += 1
        f4 = mul(om1, f4)
        f5 = (0, [])
        for s in range(0, N):
            if s * (s + 3) // 2 >= N:
                break
            for j in range(0, N):
                ex = s * (s + 3) // 2 + j
                if ex >= N:
                    break
                t = ipoch(ipoch(mono(ex), 2, 2, s, 1), 2, 2, j, 1)
                t = ipoch(t, s + 2 * j + 1, 1, 1, -eps)       # 1/(1 + e p^{s+2j+1})
                f5 = add(f5, t)
        f5 = scal(mul(mul(om1, pinf_odd), f5), -eps)
        out96.append((eq(f3, d), eq(f4, d), eq(f5, d)))
        if eps == 1:
            Gp1 = d
        else:
            Gm1 = d
    # P96 remark: p f(p^2) = 1 - (p;p^2), f(p) = sum (-1)^j p^{j(3j+2)}(1 + p^{2j+1})
    fp2 = (0, []); fp = (0, [])
    for nn in range(0, N):
        if 2 * nn < N:
            fp2 = add(fp2, mul(poch(1, 2, nn, 1), mono(2 * nn)))
        fp = add(fp, mul(poch(1, 2, nn, 1), mono(nn)))
    falsef = (0, []); j = 0
    while j * (3 * j + 2) < N:
        falsef = add(falsef, mono(j * (3 * j + 2), (-1) ** j)); falsef = add(falsef, mono(j * (3 * j + 2) + 2 * j + 1, (-1) ** j)); j += 1
    rem = [eq(shift(fp2, 1), add(one(), neg(pinf_odd))), eq(fp, falsef), eq(Fy(-1, 0), mul(om1, falsef))]
    print("P96 (iii), (iv), (v) against the definition of G'(e), e = +1, -1: %s;  p f(p^2) = 1 - (p;p^2), f(p) false theta,"
          " F(-1) = (1-p) f(p) (M21): %s   [%.0f s]" % (out96, rem, time.time() - T0))
    # P95 (iv) = P94 with G': G(e) = a_e H(e) + b_e H(e/p) + G'(e), H = F - Ft
    Hp1 = add(F1, neg(Ft("1"))); Hpp = add(Fp, neg(Ft("1/p")))
    # Ft(-1) = F(-1) (P95 (iii) at y = -1), Ft(-1/p) from above
    Hm1 = (0, []); Hmp = add(Fmp, neg(Ft("-1/p")))
    v95iv = [eq(G(1), add(add(mul(al_p, Hp1), mul(be_p, Hpp)), Gp1)), eq(G(-1), add(add(mul(al_m, Hm1), mul(be_m, Hmp)), Gm1))]
    print("P95 (iv) G(e) = a_e H(e) + b_e H(e/p) + G'(e): %s   [%.0f s]" % (v95iv, time.time() - T0))
    # M21: alpha+, beta+, beta-, alpha-(p) = alpha+(-p)
    a_prod = poch(14, 28, 'inf', 1)
    for r_ in (3, 4, 5, 7, 8, 9, 11):
        for sgn_r in (r_, 28 - r_):
            a_prod = ipoch(a_prod, sgn_r, 28, 'inf', 1)
    b_prod = mono(1)
    for m_ in range(1, N):
        if 2 * m_ >= N:
            break
        r_ = m_ % 14
        if r_ in (0, 4, 10):
            continue
        b_prod = div1(b_prod, 2 * m_, 1)
        if r_ in (5, 9):
            b_prod = div1(b_prod, 2 * m_, 1)
    bm = (0, []); j = 0
    while 21 * j * j + 11 * j + 1 < N:
        for ex in (21 * j * j + 11 * j + 1, 21 * j * j + 17 * j + 3, 21 * j * j + 25 * j + 7, 21 * j * j + 31 * j + 11):
            if ex < N:
                bm = add(bm, mono(ex, (-1) ** j))
        j += 1
    al_p_neg = (al_p[0], [c * (-1) ** (al_p[0] + i) for i, c in enumerate(al_p[1])])
    m21 = [eq(al_p, a_prod), eq(be_p, b_prod), eq(be_m, bm), eq(al_m, al_p_neg)]
    print("M21 alpha+ product, beta+ product, beta- false theta, alpha-(p) = alpha+(-p): %s   [%.0f s]" % (m21, time.time() - T0))
    # M19 (in q): X1, chi1, psi^b, phi^b of the tenth order functions as false theta functions
    def ipq(s, a0, step, cnt, sign):
        return ipoch(s, a0, step, cnt, sign)
    X1 = (0, []); chi1 = (0, []); psib = (0, []); phib = (0, []); n = 0
    while n * n < N:
        X1 = add(X1, ipq(mono(n * n + n, (-1) ** n), 1, 1, 2 * n, -1))
        chi1 = add(chi1, ipq(mono(n * n + n, (-1) ** n), 1, 1, 2 * n + 1, -1))
        n += 1
    n = 0
    while n * (n + 1) // 2 < N:
        psib = add(psib, ipq(mono((n + 1) * (n + 2) // 2, (-1) ** (n + 1)), 1, 2, n + 1, 1))
        phib = add(phib, ipq(mono(n * (n + 1) // 2, (-1) ** (n + 1)), 1, 2, n + 1, 1))
        n += 1
    def false_(terms):
        s = (0, [])
        for ex, c in terms:
            if 0 <= ex < N:
                s = add(s, mono(ex, c))
        return s
    R = range(0, 40)
    X1f = false_([(n * (5 * n + 1) // 2, 1) for n in R] + [(n * (5 * n - 1) // 2, -1) for n in range(1, 40)])
    chi1f = false_([(n * (5 * n + 3) // 2, 1) for n in R] + [(n * (5 * n - 3) // 2, -1) for n in range(1, 40)])
    psibf = false_([(5 * n * n - 6 * n + 2, (-1) ** n) for n in range(1, 40)] + [(5 * n * n - 4 * n + 1, (-1) ** n) for n in range(1, 40)])
    phibf = false_([(5 * n * n + 2 * n, (-1) ** (n + 1)) for n in R] + [(5 * n * n + 8 * n + 3, (-1) ** (n + 1)) for n in R])
    m19 = [eq(X1, X1f), eq(chi1, chi1f), eq(psib, psibf), eq(phib, phibf)]
    # control: the sign of the second false theta sum flipped
    ctrl = eq(X1, false_([(n * (5 * n + 1) // 2, 1) for n in R] + [(n * (5 * n - 1) // 2, 1) for n in range(1, 40)]))
    print("M19 X1, chi1, psi^b, phi^b: %s (control, X1 with + on the second sum: %s)   [%.0f s]" % (m19, ctrl, time.time() - T0))


if __name__ == "__main__":
    main()
