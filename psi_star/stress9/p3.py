"""v75 in round 9 (Priority 1, last item). Own code.
 a: Lemma P43 exactly (integer power series in r to r^300): U(-1) = th^ A1, r U(-r^2) = -th^ A2, from the bilateral sums
 b: Theorem 70 above the axis with round 4's N, M of the pair (quadrature): b = M b' and w~ = N + M w~' at round 4's points
 c: Theorem 71 below the axis with round 8's NcalM (Theorem 37 of round 6b, and direct quadrature): the difference of two
    candidates M (1/2 s^h V+)(R) = sigma^h(Q) U+(Q) (no U- component), U+ = (-Q;Q)(R0, -Q R1)"""
import time
from borel9 import *            # noqa: F401,F403  (mp, I, PI, poch, Qp, Pp, NcalM, Vp, frame, resolve, NM, mnorm, ...)
sys.path.insert(0, os.path.join(HERE, "..", "stress7"))
import core7                    # noqa: E402
import lattice9 as L9           # noqa: E402

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def part_a():
    N = 300
    print("\n(a) Lemma P43 exactly to r^%d: the bilateral sum U(z) = sum_{n in Z} z^n r^{n(n+1)} (-r;r^2)_n with" % N)
    print("    (-r;r^2)_{-m} = r^{m^2}/(-r;r^2)_m, against th^ = th/(-r;r^2), th = (r;r^2)(r^4;r^4), A1, A2 from their definitions")

    def inv_mr(m, L):
        """1/(-r;r^2)_m"""
        s = [0] * L
        s[0] = 1
        for k in range(m):
            e = 2 * k + 1
            for n in range(e, L):
                s[n] -= s[n - e]
        return s

    def mr(m, L):
        s = [0] * L
        s[0] = 1
        for k in range(m):
            e = 2 * k + 1
            for n in range(L - 1, e - 1, -1):
                s[n] += s[n - e]
        return s
    out = {}
    for zname, zexp in (("-1", 0), ("-r^2", 2)):
        off = zexp // 2              # store r^off U(z): exponents >= 0
        tot = [0] * N
        n = 0
        while True:          # n >= 0: (-1)^n r^{n(n+1) + zexp n} (-r;r^2)_n
            e = n * (n + 1) + zexp * n + off
            if e >= N:
                break
            for k, c in enumerate(mr(n, N - e)):
                tot[e + k] += (-1) ** n * c
            n += 1
        m = 1
        while True:          # n = -m: (-1)^m r^{m(m-1) - zexp m + m^2}/(-r;r^2)_m
            e = m * (m - 1) - zexp * m + m * m + off
            if e >= N:
                break
            for k, c in enumerate(inv_mr(m, N - e)):
                tot[e + k] += (-1) ** m * c
            m += 1
        out[zname] = tot
    th = L9.ps_mul(L9.ps_poch_inf(1, 2, N), L9.ps_poch_inf(4, 4, N), N)
    # 1/(-r;r^2)_inf = (r;r^2)(-r^2;r^2) (Euler)
    thh = L9.ps_mul(th, L9.ps_mul(L9.ps_poch_inf(1, 2, N), L9.ps_poch_inf(2, 2, N, sign=-1), N), N)

    def nahm(sig, off):
        s = [0] * N
        m = 0
        while m * (m + 1) // 2 + off * m < N:
            e = m * (m + 1) // 2 + off * m
            for k, c in enumerate(L9.ps_inv_poch(m, N - e, step=2)):
                s[e + k] += sig[m % 4] * c
            m += 1
        return s
    A1 = nahm(L9.EPS, 0)
    A2 = nahm(L9.EPSP, 1)
    l1 = L9.ps_mul(thh, A1, N)
    l2 = [-c for c in L9.ps_mul(thh, A2, N)]
    r2 = out["-r^2"]                          # r U(-r^2)
    d1 = [k for k in range(N) if out["-1"][k] != l1[k]]
    d2 = [k for k in range(N) if r2[k] != l2[k]]
    print("   U(-1) - th^ A1: mismatches %s;  r U(-r^2) + th^ A2: mismatches %s (first coefficients of U(-1): %s) %s" %
          (d1[:5], d2[:5], out["-1"][:8], el()))
    # and w~ = w - b from the single sums (term by term)
    u = [0] * N
    v = [0] * N
    n = 0
    while n * (n + 1) < N:
        for k, c in enumerate(mr(n, N - n * (n + 1))):
            u[n * (n + 1) + k] += (-1) ** n * c
        if n * (n + 3) < N:
            for k, c in enumerate(mr(n, N - n * (n + 3))):
                v[n * (n + 3) + k] += (-1) ** n * c
        n += 1
    uc = [0] * N
    vc = [0] * N          # r v~ to keep integer exponents
    k = 0
    while 2 * k * k + k < N:
        e = 2 * k * k + 3 * k + 1
        if e < N:
            for j, c in enumerate(inv_mr(k + 1, N - e)):
                uc[e + j] += (-1) ** k * c
        e = 2 * k * k + k
        for j, c in enumerate(inv_mr(k + 1, N - e)):
            vc[e + j] += (-1) ** k * c
        k += 1
    du = [k for k in range(N) if u[k] - out["-1"][k] != uc[k]]
    rv = [0] + [v[k] for k in range(N - 1)]
    rv = [rv[k] - out["-r^2"][k] for k in range(N)]
    dv = [k for k in range(N) if rv[k] != vc[k]]
    print("   u~ = u - U(-1) and r v~ = r (v - U(-r^2)) against the single sums of v75: mismatches %s, %s %s" % (du[:5], dv[:5], el()))


def wcheck(r):
    """u~, v~ numerically; and the bilateral vector b"""
    uc = vc = mp.mpc(0)
    k = 0
    den = 1 + r            # (-r;r^2)_{k+1}
    while True:
        a = (-1) ** k * r ** (2 * k * k + 3 * k + 1) / den
        b = (-1) ** k * r ** (2 * k * k + k - 1) / den
        uc += a
        vc += b
        if k > 4 and abs(b) < mp.mpf(10) ** (-mp.mp.dps - 5):
            break
        k += 1
        den *= 1 + r ** (2 * k + 1)
    return mp.matrix([uc, vc])


def bilateral(z, r):
    s = mp.mpc(0)
    pn = mp.mpc(1)
    n = 0
    while True:
        a = z ** n * r ** (n * (n + 1)) * pn
        s += a
        if n > 4 and abs(a) < mp.mpf(10) ** (-mp.mp.dps - 5):
            break
        pn *= 1 + r ** (2 * n + 1)
        n += 1
    pm = mp.mpc(1)
    m = 1
    while True:
        pm *= 1 + r ** (2 * m - 1)
        a = z ** (-m) * r ** (m * (m - 1)) * r ** (m * m) / pm
        s += a
        if m > 4 and abs(a) < mp.mpf(10) ** (-mp.mp.dps - 5):
            break
        m += 1
    return s


def part_b():
    mp.mp.dps = 20
    print("\n(b) Theorem 70 above the axis, round 4's N, M of the pair (quadrature), 20 digits: |b - M b'|/|b|, |w~ - N - M w~'|/|w~|,")
    print("    and the sanity check |w - N - M w'|/|w| (round 4); r = e^{pi i tau}, r~ = e^{-pi i/tau}")
    for tau in [0.3 + 0.8j, -0.4 + 0.6j, 0.9 + 0.5j, 0.7 + 0.15j, -0.8 + 0.12j, 2 + 3j, 0.05 + 0.3j]:
        tau = mp.mpc(tau)
        r, rt = mp.exp(PI * I * tau), mp.exp(-PI * I / tau)
        try:
            N, M = NM(tau)
        except Exception as ex:
            print("   tau = %s: %s" % (mp.nstr(tau, 3), ex))
            continue
        b = mp.matrix([bilateral(-1, r), bilateral(-r * r, r)])
        bt = mp.matrix([bilateral(-1, rt), bilateral(-rt * rt, rt)])
        wc, wct = wcheck(r), wcheck(rt)
        import h_block
        w, wt = h_block.uv(r), h_block.uv(rt)
        print("   tau = %-12s |r~| = %.3f: b law %s, w~ law %s, w law %s, |w~ - (w - b)| %s %s" %
              (mp.nstr(tau, 3), float(abs(rt)), mp.nstr(mnorm(b - M * bt) / mnorm(b), 2), mp.nstr(mnorm(wc - N - M * wct) / mnorm(wc), 2),
               mp.nstr(mnorm(w - N - M * wt) / mnorm(w), 2), mp.nstr(mnorm(wc - w + b), 2), el()))


def part_c():
    mp.mp.dps = 24
    print("\n(c) Theorem 71 (a)-(c) below the axis, 24 digits: M (1/2 s^h V+)(R) against sigma^h(Q) U+(Q) (relative), its U- component")
    print("    (relative), and U+ against (-Q;Q)(R0, -Q R1); M from Theorem 37 (round 6b) and, second method, direct quadrature")
    print("    (quadrature only where |P| < 0.8: at 1.7 - 0.1i, |P| = 0.90, it is too slow)")
    for x in [mp.mpc(0.3, -0.6), mp.mpc(-2.3, -0.5), mp.mpc(1.7, -0.1), mp.mpc(-0.4, -2), mp.mpc(-0.4, -0.1), mp.mpc(0.3, -0.1)]:
        Q, R = Qp(x, 1), -Pp(x, 1)
        sq = Qp(x, mp.mpf(1) / 2)
        psi = poch(Q * Q, Q * Q) / poch(Q, Q * Q)
        sig = -psi * (poch(-sq, Q) ** 8 + poch(sq, Q) ** 8) / (4 * poch(-Q, Q) ** 4)
        Up, Um = frame(Q)
        nu0 = sum((-1) ** n * Q ** (n * n) / poch(Q, Q, n) for n in range(0, 60))
        nu1 = sum((-1) ** n * Q ** (n * n + n) / poch(Q, Q, n) for n in range(0, 60))
        Uc = poch(-Q, Q) * mp.matrix([nu0, -Q * nu1])
        shv = core7.sh(1 + 1 / x)
        out = []
        for meth in (("thm37", "quad") if abs(Pp(x, 1)) < 0.8 else ("thm37",)):
            try:
                N, M = NcalM(x, meth)
            except Exception as ex:
                out.append("%s: %s" % (meth, ex))
                continue
            v = M * (shv / 2 * Vp(R))
            cp, cm = resolve(v, Up, Um)
            out.append("%s: %s, U- %s" % (meth, mp.nstr(mnorm(v - sig * Up) / mnorm(v), 2), mp.nstr(abs(cm) / abs(cp), 2)))
        print("   x = %-12s |sigma^h| %.2e: %s; |U+ - (-Q;Q)(R0, -Q R1)| %s %s" %
              (mp.nstr(x, 3), float(abs(sig)), ";  ".join(out), mp.nstr(mnorm(Up - Uc) / mnorm(Up), 2), el()))
        sys.stdout.flush()


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c}[sys.argv[1]]()
