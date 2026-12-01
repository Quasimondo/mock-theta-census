"""Priority 2 of round 9: the q-series statements of v76-v79 at their edges. Own code (lattice9.py for exact series; mpmath).
 a: Theorem 72 (a), (d) and Theorem 73 (a), (c) for all |i|, |I| <= 30, exact Laurent series (150 terms past the lowest
    exponent in q, 200 in t); the recurrences L(nu) = L(Ups) = 0 and L(Psi) = sigma (Lemma P38 (i)) for |i| <= 30, exact
 b: the generating functions (Theorems 72 (a), (c), 73 (a), (b), 74 (a)) numerically near |z| -> |q| and |z| -> 1 and
    beyond the annulus where the closed form allows it; Lemma P45 (a), (b) outside the annulus, near zeros and poles
 c: Theorem 75 (c) term by term (exact, i = -8 .. 8, to q^60) and its corollary against round 8's exact 2Psi1, 2Psi0 (to Q^30)
 d: Theorem 76 (b), (c), (d): the two expansions of the solutions of (R), b != 0, and the decomposition in U+-
 e: v79 Remark 2: the q-Borel sums of the series at z = 0 (base Q^2), b(lambda) = T(-lambda), lambda = -1, -Q"""
import os
import sys
import time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lattice9 import *          # noqa: E402,F401,F403
import mpmath as mp             # noqa: E402
sys.path.insert(0, os.path.join(HERE, "..", "stress8"))
import series8                  # noqa: E402

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


# ---------------------------------------------------------------- a: exact lattices
def L_op(Ys, i, LIMs):
    """L(Y)_i = Y_i - Y_{i+1} + q^{i+1} Y_{i+2} as dict"""
    out = dict(Ys[i])
    for e, c in Ys[i + 1].items():
        out[e] = out.get(e, 0) - c
    for e, c in Ys[i + 2].items():
        out[e + i + 1] = out.get(e + i + 1, 0) + c
    return clean(out)


def part_a():
    print("\n(a) exact Laurent series. Theorem 72 (a) nu_i, (d) Ups_i: definition (j-sum with beta on Z) against the closed form;")
    print("    Theorem 73 (a) N_I, (c) Theta^(I) in t. Compared below LIM = (lowest exponent of either side) + 150 (q) / + 200 (t).")
    bad = []
    nmax = 0
    for i in range(-30, 31):
        for name, f, g, vf in (("nu", nu_def, nu_closed, lambda i: max(v_nu(i), v_def(i, None))),
                               ("Ups", ups_def, ups_closed, lambda i: max(v_ups(i), v_def(i, beta)))):
            L = vf(i) + 150
            A, B = f(i, L), g(i, L)
            nmax = max(nmax, len(A))
            d = diff(A, B, L)
            if d:
                bad.append((name, i, d[:3]))
    print("   integer lattice, i = -30 .. 30: %d coefficient mismatches; %s; e.g. q^(i(i-1)/2) Ups_i starts at i = -30 with %s, at i = 30 with %s %s" %
          (len(bad), bad[:3], [(e + 465, c) for e, c in sorted(ups_def(-30, -209 + 40).items())[:3]],
           [(e + 435, c) for e, c in sorted(ups_def(30, -435 + 6).items())[:4]], el()))
    bad = []
    for I in range(-30, 31):
        for w in (False, True):
            L = max(v_half(I), v_half_def(I, w)) + 200
            A, B = half_sum(I, L, w), half_closed(I, L, w)
            d = diff(A, B, L)
            if d:
                bad.append(("Theta" if w else "N", I, d[:3]))
    print("   half-integer lattice, I = -30 .. 30: %d mismatches %s %s" % (len(bad), bad[:3], el()))
    # recurrences on the whole of Z, exact
    LIMr = 120
    Ys = {"nu": {}, "Ups": {}, "Psi": {}}
    for i in range(-31, 34):
        Ys["nu"][i] = nu_def(i, LIMr)
        Ys["Ups"][i] = ups_def(i, LIMr)
        Ys["Psi"][i] = psi_def(i, LIMr)
    # (-q;q)_inf
    mq = ps_poch_inf(1, 1, 700, sign=-1)
    res = {}
    for k in ("nu", "Ups", "Psi"):
        worst = 0
        for i in range(-30, 31):
            Lv = L_op(Ys[k], i, LIMr)
            if k == "Psi":
                # sigma_i = -2 (-1)^i q^{-i(i+1)/2} (-q;q)_inf
                e0 = -i * (i + 1) // 2
                for n, c in enumerate(mq):
                    if e0 + n >= LIMr - 40:
                        break
                    Lv[e0 + n] = Lv.get(e0 + n, 0) + 2 * (-1) ** (i % 2) * c
            Lv = {e: c for e, c in Lv.items() if c and e < LIMr - 40}
            worst = max(worst, len(Lv))
        res[k] = worst
    print("   L(nu)_i = 0, L(Ups)_i = 0, L(Psi)_i = -2(-1)^i q^{-i(i+1)/2}(-q;q): nonzero coefficients below q^%d over -30 <= i <= 30: %s %s" %
          (LIMr - 40, res, el()))


# ---------------------------------------------------------------- b: generating functions numerically
def poch(a, q, n=None):
    p = mp.mpc(1)
    k = 0
    while True:
        if n is not None and k >= n:
            return p
        t = a * q ** k
        if n is None and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return p
        p *= 1 - t
        k += 1


def jf(z, q):
    return poch(z, q) * poch(q / z, q) * poch(q, q)


def lattice_norm(i, q, kind):
    """q^{i(i-1)/2} X_i for X = nu, Ups (beta weights), Psi (alpha weights), as a numerical double sum with exponents
    E = j^2 + i j + i(i-1)/2 - m(m+1)/2; terms with |q|^E below 10^-(dps+10) dropped (all E are bounded below)."""
    lq = -mp.log10(abs(q))
    Emax = (mp.mp.dps + 10) / lq
    tot = mp.mpc(0)
    pj = mp.mpc(1)
    j = 0
    sh = i * (i - 1) // 2
    while True:
        base = j * j + i * j + sh
        if kind == "nu":
            if base > Emax and j > max(0, -i) + 2:
                break
            tot += (-1) ** j * q ** base / pj
        else:
            n = j + i - 1
            sgn = 1
            if n < -1:
                n = -n - 2
                sgn = -1 if kind == "Ups" else 1
            s = mp.mpc(0)
            emin = None
            if n >= 0:
                # m from n down while the exponent stays below Emax (the exponent increases as m decreases)
                for m in range(n, -1, -1):
                    E = base - m * (m + 1) // 2
                    emin = E if emin is None else min(emin, E)
                    if E > Emax:
                        break
                    s += (1 if kind == "Ups" or m % 2 == 0 else -1) * q ** E
            if emin is not None and emin > Emax and j > max(0, -i) + 2:
                break
            if n < 0 and base > Emax and j > max(0, -i) + 2:
                break
            tot += (-1) ** j * sgn * s / pj
        j += 1
        pj *= 1 - q ** j
        if j > 5000:
            raise RuntimeError("lattice_norm")
    return tot


def B_series(z, q):
    s = mp.mpc(0)
    r = 0
    while True:
        a = z ** r * q ** (r * (r + 1) // 2) / (1 - z * q ** r)
        b = z ** (-r - 1) * q ** ((r + 1) * r // 2) / (1 - q ** (-r - 1) * z) if True else 0
        s += a + b
        if r > 5 and abs(a) + abs(b) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        r += 1


def K_series(z, t):
    q = t * t
    s = mp.mpc(0)
    r = 0
    while True:
        a = z ** r * t ** (r * r) * (1 + z * q ** r) / (1 - z * q ** r)
        b = 0 if r == 0 else z ** (-r) * t ** (r * r) * (1 + z * q ** (-r)) / (1 - z * q ** (-r))
        s += a + b
        if r > 5 and abs(a) + abs(b) < mp.mpf(10) ** (-mp.mp.dps - 5):
            return s
        r += 1


def B_closed(z, q):
    return poch(q, q) * poch(q * q, q * q) * jf(q * z * z, q * q) / jf(z, q)


def K_closed(z, t):
    q = t * t
    cK = poch(q, q) / (poch(-q, q) ** 2 * poch(t, q) ** 2)
    return cK * jf(-z, q) * jf(t * z, q) / jf(z, q)


def gen_sum(z, q, kind, imin, imax):
    s = mp.mpc(0)
    tail = mp.mpf(0)
    vv = {}
    for i in range(imin, imax + 1):
        v = z ** i * lattice_norm(i, q, kind)
        vv[i] = v
        s += v
        if i >= imax - 2 or i <= imin + 2:
            tail = max(tail, abs(v))
    r = vv[imin] / vv[imin + 1]
    return s, tail, vv[imin] * r / (1 - r)


def half_norm(I, t, weighted):
    """t^{I^2} N_I or t^{I^2} Theta^(I)"""
    q = t * t
    lq = -mp.log10(abs(t))
    Emax = (mp.mp.dps + 10) / lq
    tot = mp.mpc(0)
    pj = mp.mpc(1)
    j = 0
    while True:
        base = 2 * j * j + (2 * I + 1) * j + I * I
        if not weighted:
            if base > Emax and j > max(0, -I) + 2:
                break
            tot += (-1) ** j * t ** base / pj
        else:
            k = j + I
            sgn = 1
            if k < 0:
                k = -k - 1
                sgn = -1
            s = mp.mpc(0)
            emin = base - k * k
            for n in range(k, -1, -1):
                E = base - n * n
                if E > Emax:
                    break
                s += (2 if n > 0 else 1) * t ** E
            if emin > Emax and j > max(0, -I) + 2:
                break
            tot += (-1) ** j * sgn * s / pj
        j += 1
        pj *= 1 - q ** j
    return tot


def part_b():
    mp.mp.dps = 30
    print("\n(b) generating functions over the whole lattice, numerically. Columns: |z|/|q|; truncation; |sum - closed form|/|closed|;")
    print("    size of the last terms kept (the truncation error). The closed forms of nu, Ups, Theta are holomorphic in")
    print("    0 < |z| < 1 (their poles are at z in q^{-N}), so the identities should hold below |z| = |q| as well; Psi's has poles at -q^k.")
    t = mp.mpc(0.25, 0.2)
    q = t * t
    print("   t = 0.25 + 0.2i, q = t^2 (|q| = %s)" % mp.nstr(abs(q), 4))
    th = mp.exp(0.7j)
    zs = [("|z| = 0.5|q|", 0.5 * abs(q) * th), ("|z| = 1.02|q|", 1.02 * abs(q) * th), ("|z| = 1.25|q|", 1.25 * abs(q) * th),
          ("|z| = 0.5", 0.5 * th), ("|z| = 0.8", 0.8 * th), ("|z| = 0.9", 0.9 * th)]
    for kind in ("nu", "Ups", "Psi"):
        for lab, z in zs:
            z = mp.mpc(z)
            if kind == "Psi" and abs(z) < abs(q):
                continue
            ratio_neg = abs(q) / abs(z)
            # positive side: |z|^i J1; negative side: nu, Ups like |q|^{i^2/4}/|z|^{|i|}, Psi like (|q|/|z|)^{|i|}
            imax = int(min(600, mp.ceil((mp.mp.dps + 5) / -mp.log10(abs(z))))) if abs(z) > 0.05 else 40
            if kind == "Psi":
                imin = -int(min(160, mp.ceil((mp.mp.dps + 5) / -mp.log10(ratio_neg))))
            else:
                imin = -40
            old = mp.mp.dps
            mp.mp.dps = int(old + (-imin) * float(-mp.log10(abs(q))) + 10)
            s, tail, geo = gen_sum(z, q, kind, imin, imax)
            if kind == "nu":
                cf = poch(q / z, q) * jf(-z, q)
            elif kind == "Ups":
                cf = poch(q * q, q * q) * z * jf(q * z * z, q * q) / poch(z, q)
            else:
                # z (q/z;q) sum_r z^r q^{r(r+1)/2}/(1 + z q^r)
                A = mp.mpc(0)
                r = 0
                while True:
                    a = z ** r * q ** (r * (r + 1) // 2) / (1 + z * q ** r)
                    b = z ** (-r - 1) * q ** ((r + 1) * r // 2) / (1 + q ** (-r - 1) * z)
                    A += a + b
                    if r > 5 and abs(a) + abs(b) < mp.mpf(10) ** (-mp.mp.dps - 5):
                        break
                    r += 1
                cf = z * poch(q / z, q) * A
            extra = ""
            if kind == "Psi" and abs(z) < 2 * abs(q):
                extra = "; with the geometric tail of the i < %d side added (ratio -q/z): %s" % (imin, mp.nstr(abs(s + geo - cf) / abs(cf), 3))
            mp.mp.dps = old
            print("   %-4s %-14s i = %4d .. %4d: %9s  (last terms %s)%s %s" % (kind, lab, imin, imax, mp.nstr(abs(s - cf) / abs(cf), 3),
                                                                       mp.nstr(tail, 2), extra, el()))
    # half-integer lattice: Theorem 73 (a), (b)
    for w in (False, True):
        for lab, z in zs:
            z = mp.mpc(z)
            imax = int(min(600, mp.ceil((mp.mp.dps + 5) / -mp.log10(abs(z))))) if abs(z) > 0.05 else 40
            imin = -30
            old = mp.mp.dps
            mp.mp.dps = int(old + 30 * 30 * float(-mp.log10(abs(t))) / 2 + 10)
            s = mp.mpc(0)
            tail = 0
            for I in range(imin, imax + 1):
                v = z ** I * half_norm(I, t, w)
                s += v
                if I >= imax - 2 or I <= imin + 2:
                    tail = max(tail, abs(v))
            cf = poch(q / z, q) * (K_series(z, t) if w else jf(-t * z, q))
            cf2 = poch(q / z, q) * K_closed(z, t) if w else cf
            mp.mp.dps = old
            print("   %-5s %-14s I = %4d .. %4d: %9s  (last terms %s); closed form of Lemma P45 (b): %s %s" %
                  ("Theta" if w else "N", lab, imin, imax, mp.nstr(abs(s - cf) / abs(cf), 3), mp.nstr(tail, 2),
                   mp.nstr(abs(s - cf2) / abs(cf2), 3), el()))
    # Lemma P45 off the annulus, near zeros and poles
    print("   Lemma P45 (a) B(z) and (b) K(z): bilateral series against the theta quotients (30 digits; rel. error B / K)")
    for t in (mp.mpc(0.55, 0), mp.mpc(0.3, 0.5), mp.mpc(-0.2, 0.6), mp.mpc(0.05, -0.93)):
        q = t * t
        sq = mp.sqrt(q)
        pts = [mp.mpc(2.3, 0.4), mp.mpc(-0.03, 0.02), q * mp.mpc(0.4, 0.3), sq * (1 + mp.mpf("1e-9")), -sq * (1 + mp.mpf("1e-9")),
               -1 + mp.mpf("1e-9"), t * (1 + mp.mpc("1e-9", "1e-9")), 1 + mp.mpf("1e-8"), q ** -2 * (1 + mp.mpf("1e-8")), mp.mpc(0.6, 0.2)]
        out = []
        for z in pts:
            b1, b2 = B_series(z, q), B_closed(z, q)
            k1, k2 = K_series(z, t), K_closed(z, t)
            out.append("%s/%s" % (mp.nstr(abs(b1 - b2) / max(abs(b2), mp.mpf(10) ** -40), 2), mp.nstr(abs(k1 - k2) / max(abs(k2), mp.mpf(10) ** -40), 2)))
        print("     t = %s (|t| = %s): %s" % (mp.nstr(t, 3), mp.nstr(abs(t), 3), "  ".join(out)))
    print("     points: 2.3+0.4i, -0.03+0.02i, q(0.4+0.3i), next to the zeros +-q^1/2 of B and -1, t of K, next to the poles 1, q^-2, 0.6+0.2i")
    mp.mp.dps = 50
    t = mp.mpc(0.05, -0.93)
    q = t * t
    sq = mp.sqrt(q)
    out = []
    for z in (sq * (1 + mp.mpf("1e-9")), -sq * (1 + mp.mpf("1e-9")), -1 + mp.mpf("1e-9"), t * (1 + mp.mpc("1e-9", "1e-9"))):
        out.append("%s/%s" % (mp.nstr(abs(B_series(z, q) - B_closed(z, q)) / abs(B_closed(z, q)), 2),
                              mp.nstr(abs(K_series(z, t) - K_closed(z, t)) / abs(K_closed(z, t)), 2)))
    print("     the four points next to zeros again at 50 digits, t = 0.05 - 0.93i: %s (the 30-digit losses were cancellation) %s" % ("  ".join(out), el()))


# ---------------------------------------------------------------- c: Theorem 75 (c) exactly
def fr_list(L):
    return [Fr(0)] * L


def part_c():
    L = 60
    print("\n(c) Theorem 75 (c) as exact power series to q^%d (rational coefficients), for i = -8 .. 8:" % L)
    print("    q^{i(i-1)/2} Psi^_i = chat q^{i(i-1)/2} nu_i - ((-1)^i/(2 psi)) Lambda_i, Psi^ = Psi - (m - chat) nu, from the definitions")
    LL = L + 10
    psi = [0] * LL
    n = 0
    while n * (n + 1) // 2 < LL:
        psi[n * (n + 1) // 2] += 1
        n += 1
    lam = [Fr(0)] * LL      # 1 + 4 sum q^{n(n+1)/2}/(1+q^n)
    lam[0] = Fr(1)
    n = 1
    while n * (n + 1) // 2 < LL:
        e = n * (n + 1) // 2
        k = 0
        while e + n * k < LL:
            lam[e + n * k] += 4 * (-1) ** k
            k += 1
        n += 1
    ipsi = ps_inv([Fr(v) for v in psi], LL)
    frm = [v / 4 for v in ps_mul(lam, ipsi, LL)]          # m(q)
    J1 = ps_poch_inf(1, 1, LL)
    # phi_ev: even part of phi(s)^4 in s, s^2 -> q
    LS = 2 * LL
    ph = [0] * LS
    n = 0
    while n * n < LS:
        ph[n * n] += 1 if n == 0 else 2
        n += 1
    ph4 = ps_mul(ps_mul(ph, ph, LS), ps_mul(ph, ph, LS), LS)
    phev = [Fr(ph4[2 * k]) for k in range(LL)]
    chat = [v / 4 for v in ps_mul(phev, ps_inv([Fr(v) for v in ps_mul(ps_mul(J1, J1, LL), J1, LL)], LL), LL)]
    print("    checks: m = %s ...; chat = %s ..." % ([str(v) for v in frm[:6]], [str(v) for v in chat[:6]]))

    def rho_norm(nidx, shift, LIM):
        """q^shift * rho_n as dict (rho_n = sum_j q^{j^2 + n j}/(q;q)_j)"""
        D = {}
        j = 0
        while True:
            e = j * j + nidx * j + shift
            if e >= LIM and j > abs(nidx):
                break
            if e < LIM:
                add_mono_ps(D, 1, e, ps_inv_poch(j, LIM - e), LIM)
            j += 1
        return D

    def Lam(i, LIM):
        D = {}
        for e, c in rho_norm(i, i * (i - 1) // 2, LIM).items():
            D[e] = D.get(e, 0) + Fr(c, 2)
        k = 1
        while True:
            a = rho_norm(i - k, (i - k) * (i - k - 1) // 2, LIM)
            b = rho_norm(i + k, k + (i + k) * (i + k - 1) // 2, LIM)
            if not a and not b and k > abs(i) + 3:
                break
            s = {}
            for dd in (a, b):
                for e, c in dd.items():
                    s[e] = s.get(e, 0) + c
            ge = [Fr(0)] * LIM          # 1/(1 + q^k)
            m = 0
            while k * m < LIM:
                ge[k * m] = Fr((-1) ** m)
                m += 1
            for e, c in lmul(s, ge, LIM).items():
                D[e] = D.get(e, 0) + c
            k += 1
        return clean(D)

    worst = []
    for i in range(-8, 9):
        sh = i * (i - 1) // 2
        LIM = L
        psn = {e + sh: c for e, c in psi_def(i, LIM - sh).items()}       # q^{i(i-1)/2} Psi_i
        nun = {e + sh: c for e, c in nu_def(i, LIM - sh).items()}
        assert min(psn, default=0) >= 0 and min(nun, default=0) >= 0
        mc = [a - b for a, b in zip(frm, chat)]
        lhs = dict(psn)
        for e, c in lmul(nun, mc, LIM).items():
            lhs[e] = lhs.get(e, 0) - c
        rhs = lmul(nun, chat, LIM)
        lam_i = Lam(i, LIM)
        for e, c in lmul(lam_i, ipsi, LIM).items():
            rhs[e] = rhs.get(e, 0) - (-1) ** (i % 2) * c / 2
        d = diff(clean(lhs), clean(rhs), LIM)
        worst.append((i, len(d)))
    print("    mismatching coefficients below q^%d for i = -8 .. 8: %s %s" % (L, worst, el()))
    # corollary against round 8's exact series
    N = 30
    X8, Y8, P1, P0 = series8.rhs(N)
    LIM = N + 1
    mq = ps_poch_inf(1, 1, LIM, sign=-1)
    imq = ps_inv([Fr(v) for v in mq], LIM)
    R0 = nu_def(0, LIM)
    R1 = nu_def(1, LIM)
    L0, L1 = Lam(0, LIM), Lam(1, LIM)
    r0 = [Fr(R0.get(e, 0)) for e in range(LIM)]
    r1 = [Fr(R1.get(e, 0)) for e in range(LIM)]
    l0 = [Fr(L0.get(e, 0)) for e in range(LIM)]
    l1 = [Fr(L1.get(e, 0)) for e in range(LIM)]
    ip = ipsi[:LIM]
    br0 = [-a + b / 2 for a, b in zip(ps_mul(chat[:LIM], r0, LIM), ps_mul(l0, ip, LIM))]
    br1 = [a + b / 2 for a, b in zip(ps_mul(chat[:LIM], r1, LIM), ps_mul(l1, ip, LIM))]
    two_psi1 = ps_mul(imq, br0, LIM)
    two_psi0 = [Fr(0)] + ps_mul(imq, br1, LIM)[:LIM - 1]
    d1 = [k for k in range(LIM) if two_psi1[k] != 2 * P1[k]]
    d0 = [k for k in range(LIM) if two_psi0[k] != 2 * P0[k]]
    print("    corollary: 2Psi1° = (-chat R0 + Lambda0/(2psi))/(-Q;Q), 2Psi0° = Q (chat R1 + Lambda1/(2psi))/(-Q;Q) against round 8's")
    print("    exact X U+ + Y U- (stress8/series8.py) to Q^%d: mismatches %s, %s" % (N, d1, d0))
    print("    2Psi1° = %s ..." % [str(v) for v in two_psi1[:10]])
    print("    2Psi0° = %s ... %s" % [str(v) for v in two_psi0[:10]] if False else "    2Psi0° = %s ... %s" % ([str(v) for v in two_psi0[:10]], el()))


# ---------------------------------------------------------------- d: Theorem 76
def lat_raw(n, Q, kind):
    """Psi_n, nu_n, Ups_n themselves = Q^{-n(n-1)/2} * lattice_norm"""
    return lattice_norm(n, Q, kind) * Q ** (-(n * (n - 1) // 2))


def lambert_m(Q):
    psi = mp.nsum(lambda n: Q ** (n * (n + 1) / 2), [0, mp.inf])
    s = 1 + 4 * mp.nsum(lambda n: Q ** (n * (n + 1) / 2) / (1 + Q ** n), [1, mp.inf])
    return s / (4 * psi), psi


def frame(Q):
    def S(par, f, ex, sg):
        tot = mp.mpc(0)
        m = par
        pm = poch(Q, Q, par)
        while True:
            t = sg(m) * Q ** ex(m) / pm
            tot += t
            if m > 8 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
                return tot
            pm *= (1 - Q ** (m + 1)) * (1 - Q ** (m + 2))
            m += 2
    Up0 = S(0, None, lambda m: m * (m + 2) // 4, lambda m: (-1) ** (m // 2))
    Um1 = S(0, None, lambda m: m * m // 4 + 1, lambda m: (-1) ** (m // 2))
    Um0 = S(1, None, lambda m: (m + 1) ** 2 // 4, lambda m: (-1) ** ((m - 1) // 2))
    Up1 = -S(1, None, lambda m: (m * m + 3) // 4, lambda m: (-1) ** ((m - 1) // 2))
    return mp.matrix([Up0, Up1]), mp.matrix([Um0, Um1])


def part_d():
    mp.mp.dps = 200
    Q = mp.mpc(0.15, 0.1)
    print("\n(d) Theorem 76 at Q = 0.15 + 0.1i (|Q| = %s). G_i = -(-1)^i Q^{i(i-1)/2} Psi*_{-i}/(2(-Q;Q)), Psi* = Psi + a nu + b Ups," % mp.nstr(abs(Q), 3))
    print("    from the definitions (lattice sums), a = 0.37 - 0.2i, b = -0.21 + 0.1i unless stated")
    mq = poch(-Q, Q)
    J1 = poch(Q, Q)
    a0, b0 = mp.mpc(0.37, -0.2), mp.mpc(-0.21, 0.1)
    rng = range(-22, 23)
    base = {}
    for kind in ("Psi", "nu", "Ups"):
        for n in rng:
            base[(kind, n)] = lattice_norm(n, Q, kind)       # Q^{n(n-1)/2} X_n

    def G(i, a, b):
        n = -i
        y = base[("Psi", n)] + a * base[("nu", n)] + b * base[("Ups", n)]     # Q^{n(n-1)/2} Psi*_n
        # G_i = -(-1)^i Q^{i(i-1)/2} Psi*_{-i}/(2(-Q;Q)) and Q^{i(i-1)/2} Psi*_{-i} = Q^{i(i-1)/2 - i(i+1)/2} y = Q^{-i} y
        return -(-1) ** (i % 2) * Q ** (-i) * y / (2 * mq)
    w = max(abs(G(i + 2, a0, b0) + Q ** (i + 1) * G(i + 1, a0, b0) + Q ** i * G(i, a0, b0) - 1) for i in range(-20, 19))
    print("   (R) G_{i+2} + Q^{i+1} G_{i+1} + Q^i G_i = 1 for -20 <= i <= 18: max error %s" % mp.nstr(w, 3))
    c = [mp.mpc(1)]
    for n in range(1, 6):
        c.append(c[-1] * Q ** (-2 * n) * (1 + Q ** n))
    print("   (b) i -> +inf: [G_i - sum_{n<N} c_n z^n]/(c_N z^N), z = z_i = -Q^i (-> 1 means the expansion holds to that order)")
    for a, b in ((a0, b0), (a0, 0), (0, b0)):
        rows = []
        for N in (1, 2, 3, 4):
            vals = []
            for i in (8, 12, 16, 20):
                z = -Q ** i
                vals.append(mp.nstr(abs((G(i, a, b) - sum(c[n] * z ** n for n in range(N))) / (c[N] * z ** N) - 1), 2))
            rows.append("N=%d: |ratio-1| %s" % (N, ", ".join(vals)))
        print("     a = %s, b = %s:  %s" % (mp.nstr(a, 3), mp.nstr(b, 3), ";  ".join(rows)))
    h = [mp.mpc(-0.5)]
    for n in range(1, 6):
        h.append(h[-1] / (Q ** n * (1 + Q ** n)))
    print("   (c) i -> -inf: z_i G_i + 1/2 - (-1)^i b J1/(2(-Q;Q)) (should be O(|Q|^|i|)); for b = 0 the ratio test of the other half")
    for a, b in ((a0, b0), (0, b0), (a0, 0)):
        vals = []
        for i in (-6, -10, -14, -18, -22):
            z = -Q ** i
            vals.append("%s (|Q|^|i| %s)" % (mp.nstr(abs(z * G(i, a, b) + mp.mpf(1) / 2 - (-1) ** (i % 2) * b * J1 / (2 * mq)), 2), mp.nstr(abs(Q) ** abs(i), 2)))
        print("     a = %s, b = %s: %s" % (mp.nstr(a, 3), mp.nstr(b, 3), ", ".join(vals)))
        if b == 0:
            rows = []
            for N in (1, 2, 3):
                vv = []
                for i in (-10, -14, -18, -22):
                    z = -Q ** i
                    vv.append(mp.nstr(abs((z * G(i, a, b) - sum(h[n] * z ** (-n) for n in range(N))) / (h[N] * z ** (-N)) - 1), 2))
                rows.append("N=%d: |ratio-1| %s" % (N, ", ".join(vv)))
            print("       other half, %s" % ";  ".join(rows))
        else:
            vv = []
            for i in (-15, -16, -17, -18):
                z = -Q ** i
                vv.append(mp.nstr(z * G(i, a, b), 8))
            print("       b != 0: z_i G_i at i = -15 .. -18 alternates: %s (no limit, so no expansion in 1/z)" % ", ".join(vv))
    # (d) decomposition
    Up, Um = frame(Q)
    mL, psi = lambert_m(Q)
    aQ, bQ = poch(mp.sqrt(Q), Q), poch(-mp.sqrt(Q), Q)
    chat = J1 * (aQ ** 8 + bQ ** 8) / 8
    MAT = mp.matrix([[Up[0], Um[0]], [Up[1], Um[1]]])
    XY = {}
    for a in (mp.mpc(0), a0, mp.mpc(-1.3, 0.4), chat - mL):
        v = mp.lu_solve(MAT, mp.matrix([G(0, a, 0), G(-1, a, 0)]))
        XY[a] = (v[0], v[1])
    X0, Y0 = XY[mp.mpc(0)]
    q2 = poch(Q, Q * Q) ** 2
    print("   (d) (G0, G-1) = X_a U+ + Y_a U- with U+- from the v72 frame sums (round 8's definitions), b = 0:")
    for a in (a0, mp.mpc(-1.3, 0.4), chat - mL):
        Xa, Ya = XY[a]
        print("     a = %s: |Y_a - Y_0| = %s;  |X_a - X_0 + a (Q;Q^2)^2/2| = %s" % (mp.nstr(a, 5), mp.nstr(abs(Ya - Y0), 2), mp.nstr(abs(Xa - X0 + a * q2 / 2), 2)))
    X8, Y8, P1, P0 = series8.rhs(120)
    Xs = sum(mp.mpf(v.numerator) / v.denominator * Q ** k for k, v in enumerate(X8))
    Ys = sum(mp.mpf(v.numerator) / v.denominator * Q ** k for k, v in enumerate(Y8))
    Xc, Yc = XY[chat - mL]
    print("     a = chat - m (the canonical solution) against round 8's exact X, Y (to Q^120, |Q|^121 = %s): |X - X8| = %s, |Y - Y8| = %s  %s" %
          (mp.nstr(abs(Q) ** 121, 2), mp.nstr(abs(Xc - Xs), 2), mp.nstr(abs(Yc - Ys), 2), el()))


# ---------------------------------------------------------------- e: v79 Remark 2
def part_e():
    mp.mp.dps = 50
    Q = mp.mpf(0.2) * mp.exp(0.3j)
    Q2 = Q * Q
    mq = poch(-Q, Q)
    J1 = poch(Q, Q)
    mL, psi = lambert_m(Q)
    cc = J1 ** 3 / (4 * psi ** 2)
    print("\n(e) v79 Remark 2 at Q = 0.2 e^{0.3i}: the series at z = 0, sum c_n z^n, c_n = Q^{-n(n+1)}(-Q;Q)_n, summed in base Q^2:")
    print("    S_lam(z) = sum_m phi0(lam Q^{2m})/Theta(lam Q^{2m}/z), Theta(y) = j(-y; Q^2) (my normalisation: S[xi^n] = Q^{-n(n-1)} z^n),")
    print("    G_i = S_{lam Q^i}(z_i); then Psi* - Psi = a nu + b Ups")

    def phi0(xi):
        s = mp.mpc(0)
        j = 0
        pj = mp.mpc(1)
        while True:
            t = (-1) ** j * Q ** j / (pj * (1 - xi * Q ** (j - 2)))
            s += t
            if j > 5 and abs(t) < mp.mpf(10) ** (-mp.mp.dps - 5):
                return mq * s
            j += 1
            pj *= 1 - Q ** j

    xi = mp.mpc(0.004, 0.01)
    ser = mp.mpc(0)
    pn = mp.mpc(1)
    for n in range(0, 400):
        if n > 0:
            pn *= 1 + Q ** n
        ser += Q ** (-2 * n) * pn * xi ** n
    print("   phi0 closed form against sum c_n Q^{n(n-1)} xi^n at xi = 0.004 + 0.01i (|xi| < |Q|^2): %s" % mp.nstr(abs(phi0(xi) - ser) / abs(ser), 3))

    def Th(y):
        return jf(-y, Q2)

    def Lap(f, lam, z):
        s = mp.mpc(0)
        m = 0
        while True:
            a = f(lam * Q2 ** m) / Th(lam * Q2 ** m / z)
            b = 0 if m == 0 else f(lam * Q2 ** (-m)) / Th(lam * Q2 ** (-m) / z)
            s += a + b
            if m > 3 and abs(a) + abs(b) < mp.mpf(10) ** (-mp.mp.dps - 5) * max(1, abs(s)):
                return s
            m += 1
    lam, z = mp.mpc(0.37, 0.52), mp.mpc(-0.8, 0.45)
    print("   S_lam[xi^n] = Q^{-n(n-1)} z^n, n = 0 .. 3: %s" % ", ".join(mp.nstr(abs(Lap(lambda u: u ** n, lam, z) / (Q ** (-n * (n - 1)) * z ** n) - 1), 2) for n in range(4)))
    rng = range(-4, 5)
    base = {}
    for kind in ("Psi", "nu", "Ups"):
        for n in range(-5, 6):
            base[(kind, n)] = lat_raw(n, Q, kind)
    T = lambda u: jf(u, Q) / jf(-u, Q)
    for lam in (mp.mpc(0.37, 0.52), mp.mpc(-0.9, 0.3), mp.mpc(0, 1), mp.mpc(0.7, 0.1), mp.mpc(0.05, -0.31), mp.mpf(-1), -Q, mp.mpc(-1.02, 0.01)):
        G = {}
        for i in range(-5, 6):
            G[i] = Lap(phi0, lam * Q ** i, -Q ** i)
        R = max(abs(G[i + 2] + Q ** (i + 1) * G[i + 1] + Q ** i * G[i] - 1) for i in range(-5, 4))
        Ps = {n: -2 * mq * (-1) ** (n % 2) * Q ** (-n * (n + 1) // 2) * G[-n] for n in range(-5, 6)}
        A = mp.matrix([[base[("nu", 0)], base[("Ups", 0)]], [base[("nu", 1)], base[("Ups", 1)]]])
        rhs = mp.matrix([Ps[0] - base[("Psi", 0)], Ps[1] - base[("Psi", 1)]])
        ab = mp.lu_solve(A, rhs)
        a, b = ab[0], ab[1]
        cons = max(abs(Ps[n] - base[("Psi", n)] - a * base[("nu", n)] - b * base[("Ups", n)]) / abs(Ps[n]) for n in range(-4, 5))
        print("   lam = %-16s (R): %s; a, b fit at n = 0, 1, residual at n = -4 .. 4: %s; |b - T(-lam)| = %s (|b| = %s); (a + m)/c = %s" %
              (mp.nstr(lam, 4), mp.nstr(R, 2), mp.nstr(cons, 2), mp.nstr(abs(b - T(-lam)), 2), mp.nstr(abs(b), 3), mp.nstr((a + mL) / cc, 12)))
    print("   %s" % el())


if __name__ == "__main__":
    {"a": part_a, "b": part_b, "c": part_c, "d": part_d, "e": part_e}[sys.argv[1]]()
