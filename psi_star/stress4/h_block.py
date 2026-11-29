"""Block H: v39-v41, the sign twist at the fixed point (z = -1, y = -q^{1/2}).

 (a) the law w = N + M w(r~) above the axis; trace E = 0, det E = -1 on both sides, densely, near the axis;
 (b) Proposition H's solvability condition below the axis, (1 + E)(N + M N') = 0, and w_c = 3/4 N + 1/4 E N + 1/2 M N'
     solving the continued law, at many tau (near the axis, near 0, |tau| large);
 (c) D+ = M D+' above; M V(R~) = rho V(R) below; Proposition S (iii) (1 - E) w = N + M N';
 (d) Theorem 31 exactly (Gaussian-integer power series to r^600): (a), (b), (c), and the four real forms;
 (e) Proposition G': mu_+- = n_+- + lambda_+- mu_+-(r~), lambda_+ lambda_+' = 1, lambda_- lambda_-' = -1, mu_- = (n_- + lambda_- n_-')/2;
 (f) below the axis: power-series solutions of the continued law, by least squares; two distinct ones.
"""
import time
import random
import mpmath as mp
import core4 as c

random.seed(39)
T0 = time.time()
I = mp.mpc(0, 1)
PI = mp.pi
eps_ = [1, 1, -1, -1]
epsp = [1, -1, -1, 1]


def NM(tau):
    tau = mp.mpc(tau)
    b = c.sqrtp(tau)
    nu = (I / b) * c.qpow(tau, mp.mpf(1) / 48) * c.ppow(tau, -mp.mpf(1) / 24)
    a1 = (1 + tau) / 2
    p = c.ppow(tau, 1)
    J = lambda v: c.kernel_integral(v, mp.mpf(-1), mp.mpf(0), tau, 0)
    Iv = lambda v: c.kfree_integral(v, tau)
    N = mp.matrix([nu * J(a1 / b), nu * J((a1 + tau) / b)])
    M = nu * mp.matrix([[Iv((a1 - 1) / b), -p * Iv(a1 / b)], [Iv((a1 + tau - 1) / b), -p * Iv((a1 + tau) / b)]])
    return N, M


def uv(r):
    u = v = mp.mpf(0)
    poch = mp.mpf(1)
    n = 0
    while True:
        tu = (-1) ** n * r ** (n * n + n) * poch
        tv = (-1) ** n * r ** (n * n + 3 * n) * poch
        u += tu
        v += tv
        if n > 5 and abs(tu) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return mp.matrix([u, v])
        poch *= 1 + r ** (2 * n + 1)
        n += 1


def nahm(t, sig, off):
    """sum sig_m t^{m(m+1)/2 + off*m} / (t^2; t^2)_m."""
    s = mp.mpf(0)
    den = mp.mpf(1)
    m = 0
    while True:
        e = m * (m + 1) // 2 + off * m
        term = sig[m % 4] * t ** e / den
        s += term
        if m > 5 and abs(term) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        m += 1
        den *= 1 - t ** (2 * m)


def eta2(t):
    """(t^2; t^2)_inf."""
    return c.qpoch(t * t, t * t)


def Dplus(tau):
    r = mp.exp(PI * I * tau)
    A1, A2 = nahm(r, eps_, 0), nahm(r, epsp, 1)
    return mp.exp(-PI * I * tau / 12) * eta2(r) * mp.matrix([A1, -A2 / r])


def Vvec(t):
    return mp.matrix([nahm(t, eps_, 0), t * nahm(t, epsp, -1)])


def part_a():
    print("(a) the law above; trace E and det E + 1 on both sides (20 digits)")
    mp.mp.dps = 20
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 0.9 + 0.5j]:
        tau = mp.mpc(tau)
        N, M = NM(tau)
        w = uv(mp.exp(PI * I * tau))
        wt = uv(mp.exp(-PI * I / tau))
        print("   law at tau = %-12s: %.1e" % (mp.nstr(tau, 3), float(c.mnorm(w - N - M * wt) / c.mnorm(w))))
    pts = [0.3 + 0.8j, -0.4 + 0.6j, 0.7 + 0.15j, -0.8 + 0.12j, 0.05 + 0.06j, 2 + 3j, 0.6 - 0.7j, -0.3 - 0.9j, 0.4 - 0.1j,
           -0.9 - 0.15j, 0.07 - 0.05j, 3 - 2j, 1.5 - 0.3j]
    for tau in pts:
        tau = mp.mpc(tau)
        t = time.time()
        try:
            N, M = NM(tau)
            N2, M2 = NM(-1 / tau)
            E = M * M2
            print("   tau = %-14s: |tr E| = %.1e, |det E + 1| = %.1e (|E| %.1e)  [%.0f s]" %
                  (mp.nstr(tau, 3), float(abs(E[0, 0] + E[1, 1])), float(abs(mp.det(E) + 1)), float(c.mnorm(E)), time.time() - t))
        except Exception as ex:
            print("   tau = %s: %s" % (mp.nstr(tau, 3), ex))


def part_b():
    print("\n(b) Proposition H below the axis: (1 + E)(N + M N') and the solution w_c (20 digits)")
    mp.mp.dps = 20
    pts = [0.6 - 0.7j, -0.3 - 0.9j, 1.1 - 0.5j, 0.2 - 0.3j, -0.5 - 0.2j, 0.4 - 0.1j, -0.8 - 0.12j, 1.6 - 0.15j,
           0.08 - 0.06j, -0.06 - 0.1j, 3 - 4j, -5 - 1j, 0.95 - 0.06j]
    for tau in pts:
        tau = mp.mpc(tau)
        t = time.time()
        try:
            N, M = NM(tau)
            N2, M2 = NM(-1 / tau)
            E = M * M2
            v = N + M * N2
            cond = c.mnorm((mp.eye(2) + E) * v) / max(c.mnorm(v), 1e-30)
            wc = 3 * N / 4 + E * N / 4 + M * N2 / 2
            wc2 = 3 * N2 / 4 + (M2 * M) * N2 / 4 + M2 * N / 2
            law = c.mnorm(wc - N - M * wc2) / c.mnorm(wc)
            print("   tau = %-14s: |(1+E)(N+MN')| / |N+MN'| = %.1e, w_c law %.1e (|N+MN'| %.2e)  [%.0f s]" %
                  (mp.nstr(tau, 3), float(cond), float(law), float(c.mnorm(v)), time.time() - t))
        except Exception as ex:
            print("   tau = %s: %s" % (mp.nstr(tau, 3), ex))


def part_c():
    print("\n(c) D+ = M D+' above; M V(R~) = rho V(R) below; (1 - E) w = N + M N' above (20 digits)")
    mp.mp.dps = 20
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 0.8 + 0.2j]:
        tau = mp.mpc(tau)
        N, M = NM(tau)
        N2, M2 = NM(-1 / tau)
        e1 = c.mnorm(Dplus(tau) - M * Dplus(-1 / tau)) / c.mnorm(Dplus(tau))
        w = uv(mp.exp(PI * I * tau))
        e2 = c.mnorm((mp.eye(2) - M * M2) * w - N - M * N2) / c.mnorm(w)
        print("   above tau = %-12s: D+ %.1e, (1-E)w %.1e" % (mp.nstr(tau, 3), float(e1), float(e2)))
    for tau in [0.6 - 0.7j, -0.3 - 0.9j, 0.3 - 0.15j, 2 - 1j]:
        tau = mp.mpc(tau)
        N, M = NM(tau)
        R, Rt = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
        rho = mp.exp(3 * PI * I / 4) * mp.power(tau, -mp.mpf(1) / 2) * mp.exp(-PI * I * tau / 6) * mp.exp(-PI * I / (6 * tau))
        e = c.mnorm(M * Vvec(Rt) - rho * Vvec(R)) / c.mnorm(Vvec(R))
        detM = -(1 / tau) * mp.exp(-4 * PI * I * tau / 3) * mp.exp(-4 * PI * I / (3 * tau))
        print("   below tau = %-12s: M V(R~) - rho V(R): %.1e; det M against -x R^{4/3} R~^{-4/3}: %.1e" %
              (mp.nstr(tau, 3), float(e), float(abs(mp.det(M) / detM - 1))))


def part_d():
    print("\n(d) Theorem 31 exactly: power series in r with Gaussian-integer coefficients, to r^600")
    K = 600
    def zero():
        return [0j * 0] * K
    # integer arithmetic with Python complex of ints is not exact; use pairs (re, im) of ints
    def gmul(a, b):
        out = [(0, 0)] * K
        for i, (ar, ai) in enumerate(a):
            if ar == 0 and ai == 0:
                continue
            for j in range(K - i):
                br, bi = b[j]
                if br or bi:
                    o = out[i + j]
                    out[i + j] = (o[0] + ar * br - ai * bi, o[1] + ar * bi + ai * br)
        return out
    def gadd(*xs):
        return [(sum(x[k][0] for x in xs), sum(x[k][1] for x in xs)) for k in range(K)]
    def gsc(cf, a):
        cr, ci = cf
        return [(cr * ar - ci * ai, cr * ai + ci * ar) for ar, ai in a]
    def shift(a, e):
        return [(0, 0)] * e + a[:K - e] if e >= 0 else a[-e:] + [(0, 0)] * (-e)
    ipow = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    # 1/(r^2; r^2)_m as integer series, built incrementally
    def inv_poch2(nmax):
        out = []
        v = [(1, 0)] + [(0, 0)] * (K - 1)
        out.append(v)
        for m in range(1, nmax + 1):
            e = 2 * m
            w = list(v)
            for i in range(e, K):
                w[i] = (w[i][0] + w[i - e][0], w[i][1] + w[i - e][1])
            v = w
            out.append(v)
        return out
    nmax = 40
    ip = inv_poch2(nmax)
    def Gser(xpow_unit, xpow_r):
        """G(x) with x = i^{xpow_unit} r^{xpow_r}: sum x^m r^{m(m+1)/2}/(r^2;r^2)_m."""
        s = [(0, 0)] * K
        for m in range(0, nmax + 1):
            e = m * (m + 1) // 2 + xpow_r * m
            if e >= K:
                break
            s = gadd(s, gsc(ipow[(xpow_unit * m) % 4], shift(ip[m], e)))
        return s
    def Useries(j):
        """U_j = sum (-1)^k r^{k^2+k+2jk} (-r; r^2)_k."""
        s = [(0, 0)] * K
        poch = [(1, 0)] + [(0, 0)] * (K - 1)
        for k in range(0, 60):
            e = k * k + k + 2 * j * k
            if e >= K:
                break
            s = gadd(s, gsc(((-1) ** k, 0), shift(poch, e)))
            f = 2 * k + 1
            poch = [(poch[i][0] + (poch[i - f][0] if i >= f else 0), poch[i][1] + (poch[i - f][1] if i >= f else 0)) for i in range(K)]
        return s
    t = time.time()
    u, v = Useries(0), Useries(1)
    Gi, Gmi, Gir, Gmir = Gser(1, 0), Gser(3, 0), Gser(1, 1), Gser(3, 1)
    # T_n = sum_{m <= n} (-r)^m/(r^2;r^2)_m ; calT(x) = sum x^n r^{n(n+1)/2} T_n at x = -i
    Tn = []
    acc = [(0, 0)] * K
    for m in range(0, nmax + 1):
        acc = gadd(acc, gsc(((-1) ** m, 0), shift(ip[m], m)))
        Tn.append(acc)
    calT = [(0, 0)] * K
    for n in range(0, nmax + 1):
        e = n * (n + 1) // 2
        if e >= K:
            break
        calT = gadd(calT, gsc(ipow[(3 * n) % 4], shift(Tn[n], e)))
    lhs = gadd(gmul(Gir, u), gsc((0, -1), shift(gmul(Gi, v), 1)))
    a_ok = all(x == y for x, y in zip(lhs[:K - 2], calT[:K - 2]))
    cas = gadd(gmul(Gi, Gmir), gmul(Gir, Gmi))
    b_ok = cas[0] == (2, 0) and all(x == (0, 0) for x in cas[1:K - 2])
    # real forms
    re = lambda a: [(x[0], 0) for x in a]
    imp = lambda a: [(x[1], 0) for x in a]
    # A1 = a + b, B1 = a - b with G(i) = a + i b; A3 = c + d, A2 = c - d with G(ir) = c + i d (as series)
    A1 = gadd(re(Gi), imp(Gi))
    B1 = gadd(re(Gi), gsc((-1, 0), imp(Gi)))
    A3 = gadd(re(Gir), imp(Gir))
    A2 = gadd(re(Gir), gsc((-1, 0), imp(Gir)))
    cas2 = gadd(gmul(A1, A3), gmul(A2, B1))
    c1 = cas2[0] == (2, 0) and all(x == (0, 0) for x in cas2[1:K - 2])
    mup = gadd(gmul(A3, u), gsc((-1, 0), shift(gmul(B1, v), 1)))
    mum = gadd(gmul(A2, u), shift(gmul(A1, v), 1))
    sp_ = [(0, 0)] * K
    sm_ = [(0, 0)] * K
    for n in range(0, nmax + 1):
        e = n * (n + 1) // 2
        if e >= K:
            break
        sp_ = gadd(sp_, gsc((epsp[n % 4], 0), shift(Tn[n], e)))
        sm_ = gadd(sm_, gsc((eps_[n % 4], 0), shift(Tn[n], e)))
    c2 = all(x == y for x, y in zip(mup[:K - 2], sp_[:K - 2]))
    c3_ = all(x == y for x, y in zip(mum[:K - 2], sm_[:K - 2]))
    u2 = gadd(gmul(mup, A1), gmul(mum, B1))
    c4 = all(x == (2 * y[0], 2 * y[1]) for x, y in zip(u2[:K - 2], u[:K - 2]))
    v2 = gadd(gmul(mum, A3), gsc((-1, 0), gmul(mup, A2)))
    c5 = all(x == (2 * y[0], 2 * y[1]) for x, y in zip(v2[:K - 2], shift(v, 1)[:K - 2]))
    print("   to r^%d: (a) %s; (b) %s; A1 A3 + A2 B1 = 2: %s; mu+ single sum %s; mu- single sum %s; 2u %s; 2rv %s  [%.0f s]" %
          (K - 3, a_ok, b_ok, c1, c2, c3_, c4, c5, time.time() - t))
    print("   mu+ = %s ...; mu- = %s ...; max |coeff| to r^600: mu+ %d, mu- %d" %
          ([x[0] for x in mup[:16]], [x[0] for x in mum[:16]], max(abs(x[0]) for x in mup[:K - 2]), max(abs(x[0]) for x in mum[:K - 2])))
    return dict(A1=A1, A2=A2, A3=A3, B1=B1)


def part_e():
    print("\n(e) Proposition G' (20 digits)")
    mp.mp.dps = 20
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 0.7 + 0.2j]:
        tau = mp.mpc(tau)
        r, rt = mp.exp(PI * I * tau), mp.exp(-PI * I / tau)
        N, M = NM(tau)
        N2, M2 = NM(-1 / tau)
        def ms(t):
            A1, A2, A3, B1 = nahm(t, eps_, 0), nahm(t, epsp, 1), nahm(t, eps_, 1), nahm(t, epsp, 0)
            return mp.matrix([[A3, -t * B1]]), mp.matrix([[A2, t * A1]])
        mp_, mm_ = ms(r)
        mp2, mm2 = ms(rt)
        w, w2 = uv(r), uv(rt)
        lam = mp.exp(PI * I / 4) * mp.power(tau, -mp.mpf(1) / 2) * mp.exp(-PI * I / (6 * tau)) * mp.exp(-PI * I * tau / 6)
        taup = -1 / tau
        lam2 = mp.exp(PI * I / 4) * mp.power(taup, -mp.mpf(1) / 2) * mp.exp(-PI * I / (6 * taup)) * mp.exp(-PI * I * taup / 6)
        lm, lm2 = I * lam, I * lam2
        mup, mum = (mp_ * w)[0], (mm_ * w)[0]
        np_, nm_ = (mp_ * N)[0], (mm_ * N)[0]
        e1 = abs(mup - np_ - lam * (mp2 * w2)[0]) / abs(mup)
        e2 = abs(mum - nm_ - lm * (mm2 * w2)[0]) / abs(mum)
        e3 = max(abs(lam * lam2 - 1), abs(lm * lm2 + 1))
        nm2 = (mm2 * N2)[0]
        e4 = abs(mum - (nm_ + lm * nm2) / 2) / abs(mum)
        e5 = c.mnorm(mp_ * M - lam * mp2) / c.mnorm(mp_)
        print("   tau = %-12s: mu+ law %.1e, mu- law %.1e, lambda products %.1e, mu- rigid %.1e, m+ M = lambda m+' %.1e" %
              (mp.nstr(tau, 3), float(e1), float(e2), float(e3), float(e4), float(e5)))


def part_f():
    print("\n(f) below the axis: power-series solutions G = sum g_k R^k of G = N + M G(-1/tau), least squares (20 digits)")
    mp.mp.dps = 20
    taus = []
    for j in range(40):
        th = -PI * (0.2 + 0.6 * j / 39)
        taus.append(mp.mpc(1.2 * mp.cos(th), 1.2 * mp.sin(th)))
    data = []
    for tau in taus:
        N, M = NM(tau)
        data.append((tau, N, M))
    fresh = []
    for tau in [mp.mpc(0.5, -0.9), mp.mpc(-0.7, -0.8), mp.mpc(0.1, -1.4)]:
        N, M = NM(tau)
        fresh.append((tau, N, M))

    def system(K, rows):
        A = mp.matrix(2 * len(rows), 2 * (K + 1))
        bvec = mp.matrix(2 * len(rows), 1)
        for i, (tau, N, M) in enumerate(rows):
            R, Rt = mp.exp(-PI * I * tau), mp.exp(PI * I / tau)
            for k in range(K + 1):
                for comp in range(2):
                    col = 2 * k + comp
                    for row in range(2):
                        val = (R ** k if row == comp else 0) - M[row, comp] * Rt ** k
                        A[2 * i + row, col] = val
            bvec[2 * i] = N[0]
            bvec[2 * i + 1] = N[1]
        return A, bvec
    for K in (4, 8, 12):
        A, bv = system(K, data)
        U, Sv, V = mp.svd_c(A)
        g = mp.qr_solve(A, bv)[0]
        res = c.mnorm(A * g - bv) / c.mnorm(bv)
        Af, bf = system(K, fresh)
        resf = c.mnorm(Af * g - bf) / c.mnorm(bf)
        # the right singular vector of the smallest singular value
        Vh = V
        vmin = mp.matrix([mp.conj(Vh[Vh.rows - 1, j]) for j in range(Vh.cols)])
        g2 = g + 0.5 * vmin / c.mnorm(vmin) * c.mnorm(g)
        res2f = c.mnorm(Af * g2 - bf) / c.mnorm(bf)
        print("   degree %2d: residual %.1e (fresh points %.1e); singular values smallest %.1e, next %.1e; "
              "g + (|g|/2) v_min at fresh points %.1e, |difference| %.2e" %
              (K, float(res), float(resf), float(Sv[len(Sv) - 1]), float(Sv[len(Sv) - 2]), float(res2f), float(c.mnorm(g2 - g))))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    part_f()
    print("\nrun time %.0f s" % (time.time() - T0))
