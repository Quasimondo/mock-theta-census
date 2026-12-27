"""Checks for Sections 2, 4 and 5 of 'The size of Cohen's function sigma(q) at roots of unity'.

Runs without arguments (Python 3 with mpmath), a few minutes.  Own code.

Parts
 A  Lemma 2.1: the exact identities at primitive roots of even order
 B  Proposition 4.6: the formal series, the function Lambda, the exact formula for 2B
 C  two estimates used in the proof of Lemma 5.1
 D  Theorem 5.2: sigma(e(-1/N)) against the expansion, J = 0..6, N up to 6000
 E  Corollary 5.3
 F  Lemma 4.1 (Rogers's identity with z), Lemma 4.2 (the radial limit), Lemma 4.3 (the error function),
    Lemma 4.4 (the Poisson form), Lemma 4.5 (periodic sequences), Lemma 5.1 and the bound (5.1)
"""
from fractions import Fraction as Fr
from math import factorial
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, sin, cos, bernpoly, erfc, nstr, fabs

FAIL = []
def check(name, ok, info=''):
    print(('  ok    ' if ok else '  FAIL  ') + name + ('   ' + info if info else ''))
    if not ok:
        FAIL.append(name)

def e(x):
    return exp(2j * pi * x)

# ---------------------------------------------------------------- finite sums at a root
def sums(z, M):
    """z with z^M = -1.  Returns sigma (Cohen's terminating second form), T = sum_{n<2M}(-1)^n (z;z)_n,
    S = sum_{m<M}(-1)^m (z;z)_m, B = sum_{i<M}(-1)^i(-z;z)_i, A = sum_{i<M}(-z;z)_i, (z;z)_M, the lists."""
    N = 2 * M
    poch = [mpc(1)]
    zp = mpc(1)
    for n in range(1, N + 1):
        zp *= z
        poch.append(poch[-1] * (1 - zp))
    P = [mpc(1)]
    zp = mpc(1)
    for n in range(1, M):
        zp *= z
        P.append(P[-1] * (1 + zp))
    sig = 1 + sum((-1) ** n * z ** (n + 1) * poch[n] for n in range(N))
    T = sum((-1) ** n * poch[n] for n in range(N))
    S = sum((-1) ** n * poch[n] for n in range(M))
    B = sum((-1) ** i * P[i] for i in range(M))
    A = sum(P)
    return sig, T, S, B, A, poch, P

# ---------------------------------------------------------------- formal series (exact rationals)
def ser_mul(a, b, J):
    c = [Fr(0)] * J
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j >= J:
                    break
                c[i + j] += x * y
    return c

def ser_exp(c, J):
    """exp(c*tau) to order J."""
    return [Fr(c) ** j / factorial(j) for j in range(J)]

def ser_inv(a, J):
    b = [Fr(0)] * J
    b[0] = 1 / a[0]
    for n in range(1, J):
        b[n] = -sum(a[k] * b[n - k] for k in range(1, n + 1)) / a[0]
    return b

def sigma_hat(J):
    """2 * sum_m (-1)^m (e^-tau; e^-tau)_m  as a power series in tau, exact, order J."""
    tot = [Fr(0)] * J
    term = [Fr(1)] + [Fr(0)] * (J - 1)
    for m in range(0, J + 1):
        for j in range(J):
            tot[j] += 2 * (-1) ** m * term[j]
        f = [-x for x in ser_exp(-(m + 1), J)]
        f[0] += 1
        term = ser_mul(term, f, J)
    return tot

def psi_hat_num(J, K=400):
    """sum_k a_k(e^-tau), a_k = (-1)^k e^{-tau k(k+1)/2}/prod_{j<=k}(1+e^{-j tau}); coefficients as mpf."""
    tot = [mpf(0)] * J
    term = [Fr(1)] + [Fr(0)] * (J - 1)
    for k in range(0, K):
        for j in range(J):
            tot[j] += mpf(term[j].numerator) / term[j].denominator
        # u_{k+1} = -e^{-(k+1)tau}/(1+e^{-(k+1)tau}) = -1/(1+e^{(k+1)tau})
        d = ser_exp(k + 1, J)
        d[0] += 1
        term = ser_mul(term, [-x for x in ser_inv(d, J)], J)
        if k > 40:                       # keep the rationals small: go on in floating point
            break
    termf = [mpf(x.numerator) / x.denominator for x in term]
    for k in range(k + 1, K):
        for j in range(J):
            tot[j] += termf[j]
        df = [mpf(k + 1) ** j / factorial(j) for j in range(J)]
        df[0] += 1
        inv = [mpf(0)] * J
        inv[0] = 1 / df[0]
        for n in range(1, J):
            inv[n] = -sum(df[i] * inv[n - i] for i in range(1, n + 1)) / df[0]
        new = [mpf(0)] * J
        for i in range(J):
            for j in range(J - i):
                new[i + j] -= termf[i] * inv[j]
        termf = new
    return tot

def lam_coeff(m):
    """coefficient of tau^m in  sum_m (2/pi)(2m-1)!! L_{2m+1} (3 tau/(4 pi^2))^m,
    L_s = sum_k sin(pi k/3)/k^s = (-1)^{m+1}(2 pi)^{2m+1} B_{2m+1}(1/6)/(2 (2m+1)!),  s = 2m+1."""
    s = 2 * m + 1
    L = (-1) ** (m + 1) * (2 * pi) ** s * bernpoly(s, mpf(1) / 6) / (2 * factorial(s))
    df = 1
    for i in range(1, 2 * m, 2):
        df *= i
    return (2 / pi) * df * L * (3 / (4 * pi ** 2)) ** m

def Lambda(y, K=400):
    """Lambda(y) of Proposition 4.6.  The series over k converges only conditionally; here the first
    three terms of the expansion of e^{w^2} erfc(w) are taken out and summed in closed form (L_1, L_3, L_5),
    and what is left decreases like k^-7."""
    w0 = sqrt(pi * y / 3) * exp(1j * pi / 4)
    c = [1, mpf(-1) / 2, mpf(3) / 4]                      # e^{w^2} erfc(w) ~ (1/(sqrt(pi) w)) sum_m c_m w^{-2m}
    s = 0
    for k in range(1, K):
        wk = k * w0
        lead = sum(c[m] / wk ** (2 * m) for m in range(3)) / (sqrt(pi) * wk)
        s += sin(pi * k / 3) * (exp(wk * wk) * erfc(wk) - lead)
    for m in range(3):
        sm = 2 * m + 1
        L = (-1) ** (m + 1) * (2 * pi) ** sm * bernpoly(sm, mpf(1) / 6) / (2 * factorial(sm))
        s += c[m] * L / (sqrt(pi) * w0 ** sm)
    return 2 * exp(1j * pi / 4) * sqrt(y / 3) * s

# ---------------------------------------------------------------- part F
def L_value(s):
    """L_s = sum_k sin(pi k/3)/k^s for odd s (closed form with a Bernoulli polynomial)."""
    m = (s - 1) // 2
    return (-1) ** (m + 1) * (2 * pi) ** s * bernpoly(s, mpf(1) / 6) / (2 * factorial(s))

def cond_sum(w0, K=400):
    """sum_{k>=1} sin(pi k/3) e^{w_k^2} erfc(w_k), w_k = k*w0, as the limit of its partial sums:
    three terms of the expansion are taken out and summed in closed form."""
    c = [1, mpf(-1) / 2, mpf(3) / 4]
    s = 0
    for k in range(1, K):
        wk = k * w0
        lead = sum(c[m] / wk ** (2 * m) for m in range(3)) / (sqrt(pi) * wk)
        s += sin(pi * k / 3) * (exp(wk * wk) * erfc(wk) - lead)
    for m in range(3):
        s += c[m] * L_value(2 * m + 1) / (sqrt(pi) * w0 ** (2 * m + 1))
    return s

def part_F():
    import random
    random.seed(7)
    print('F. Lemmas 4.1 to 4.5 and Lemma 5.1')
    mp.dps = 40
    # Lemma 4.1
    def Acal(z, q, K=300):
        s = mpc(0); den = mpc(1)
        for m in range(K):
            if m:
                den *= 1 + q ** m
            s += (-z) ** m * q ** (m * (m + 1) // 2) / den
        return s
    wa = wb = wc = mpf(0)
    for z, q in ((mpc(0.7, 0.4), mpc(0.5, 0.3)), (mpc(-1.3, 0.2), mpc(-0.4, 0.5)), (mpc(2, -1), mpc(0, 0.3)), (mpc(1), 0.6 * exp(2j))):
        A0 = Acal(z, q)
        wa = max(wa, abs(A0 - (2 - (1 + z * q) * Acal(z * q, q))))
        s = mpc(0); p = mpc(1)
        for j in range(400):
            s += (-1) ** j * q ** (j + 1) * p
            p *= 1 + z * q ** (j + 1)
        wb = max(wb, abs(A0 - (1 - z * s)))
        s = mpc(0); num = mpc(1); den = mpc(1)
        for n in range(60):
            if n:
                num *= 1 + z * q ** n; den *= 1 + q ** n
            s += num / den * z ** n * q ** (n * (3 * n + 1) // 2) * (1 - z * q ** (2 * n + 1))
        wc = max(wc, abs(A0 - s))
    check('Lemma 4.1 (a), (b), (c) at four complex pairs (z, q)', max(wa, wb, wc) < mpf(10) ** -30,
          'worst %s, %s, %s' % (nstr(wa, 3), nstr(wb, 3), nstr(wc, 3)))
    q = mpc(0.5, 0.3)
    p1 = Acal(1, q)
    p2 = sum(q ** (n * (3 * n + 1) // 2) * (1 - q ** (2 * n + 1)) for n in range(40))
    p3 = sum((1 if n >= 0 else -1) * q ** (n * (3 * n + 1) // 2) for n in range(-40, 40))
    check('(4.1): the three forms of Psi(q) at q = 0.5 + 0.3i', abs(p1 - p2) + abs(p2 - p3) < mpf(10) ** -30)

    # Lemma 4.2
    ok = True; info = ''
    for N, h in ((4, 1), (6, 1), (10, 3), (16, 5)):
        M = N // 2
        z = e(mpf(h) / N)
        B = sums(z, M)[3]
        errs = []
        for t in (mpf(10) ** -3, mpf(10) ** -4):
            qq = z * exp(-t); s = mpc(0); n = 0
            while True:
                term = qq ** (n * (3 * n + 1) // 2) * (1 - qq ** (2 * n + 1))
                s += term; n += 1
                if 1.5 * n * n * t > 110:
                    break
            errs.append(abs(s - 2 * B))
        if not (errs[1] < errs[0] / 5 and errs[0] < 1):
            ok = False
        info = 'N = %d: %s, %s' % (N, nstr(errs[0], 3), nstr(errs[1], 3))
    check('Lemma 4.2: |Psi(zeta e^-t) - 2B| = O(t) at t = 1e-3, 1e-4, N = 4, 6, 10, 16', ok, 'e.g. ' + info)

    # Lemma 4.3
    worst = mpf(0)
    for J in range(0, 6):
        CJ = 2 / sqrt(pi) * factorial(2 * J) / factorial(J) * (2 * cos(3 * pi / 8)) ** (-2 * J - 1)
        for _ in range(150):
            r = mpf(random.uniform(0.3, 25)); a = mpf(random.uniform(0.25, 0.5)) * pi
            w = r * exp(1j * a)
            s = mpc(0); df = 1
            for m in range(J):
                if m:
                    df *= 2 * m - 1
                s += (-1) ** m * df / (2 * w * w) ** m
            rho = exp(w * w) * erfc(w) - s / (sqrt(pi) * w)
            worst = max(worst, abs(rho) * r ** (2 * J + 1) / CJ)
    check('Lemma 4.3: |rho_J(w)| <= C_J |w|^(-2J-1), J = 0..5, 900 random points of the sector', worst <= 1,
          'largest ratio %s' % nstr(worst, 4))

    # Lemma 4.4
    worst = mpf(0)
    for tau in (mpc(0.3), mpc(0.2, 0.5), mpc(0.05, -0.3)):
        al = 1.5 * tau
        lhs = sum((1 if n >= 0 else -1) * exp(-al * (n + mpf(1) / 6) ** 2) for n in range(-200, 200))
        first = sum(sin(pi * k / 3) * exp(-pi ** 2 * k * k / al) for k in range(1, 60))
        second = cond_sum(1j * pi / sqrt(al))
        rhs = 2 * sqrt(pi) / sqrt(al) * (-1j * first + 1j * second)
        worst = max(worst, abs(lhs - rhs))
    check('Lemma 4.4, (4.4): the Poisson form at tau = 0.3, 0.2 + 0.5i, 0.05 - 0.3i', worst < mpf(10) ** -12, 'worst %s' % nstr(worst, 3))

    # Lemma 4.5
    lim = -sum(r * sin(pi * r / 3) for r in range(1, 7)) / 6
    ok = True; errs = []
    for E0 in (mpf(10) ** -3, mpf(10) ** -5):
        for ph in (0, mpf(1) / 4, -mpf(1) / 4):
            E = E0 * exp(1j * pi * ph)
            s = mpc(0); k = 1
            while k * k * E.real < 100:
                s += sin(pi * k / 3) * exp(-E * k * k); k += 1
            errs.append(abs(s - lim) / E0)
    check('Lemma 4.5 for s_k = sin(pi k/3): sum s_k e^(-E k^2) -> sqrt(3)/2, error O(|E|) (six E)', max(errs) < 2 and abs(lim - sqrt(3) / 2) < mpf(10) ** -30,
          'largest error/|E| = %s' % nstr(max(errs), 3))

    # Lemma 5.1
    J = 7
    sh = sigma_hat(J)
    ph = psi_hat_num(J)
    okA = True; rowA = rowB = None; ratB = {}
    for N in (64, 256, 1000, 4096):
        M = N // 2; K = (M + 1) // 2
        mp.dps = int(0.075 * N) + 50
        z = e(mpf(-1) / N); tau = 2j * pi / N
        s = mpc(0); p = mpc(1); zp = mpc(1)
        for m in range(M - K):
            s += (-1) ** m * p
            zp *= z; p *= 1 - zp
        r = mpc(0); P = mpc(1); zp = mpc(1)
        for k in range(K):
            if k:
                zp *= z; P *= 1 + zp
            r += (-1) ** k * z ** (k * (k + 1) // 2) / P
        rowA = []; rowB = []
        for Jc in range(0, 6):
            dA = s - sum(mpf(sh[j].numerator) / sh[j].denominator * tau ** j for j in range(Jc)) / 2
            dB = r - sum(ph[j] * tau ** j for j in range(Jc))
            rowA.append(abs(dA) * mpf(N) ** Jc); rowB.append(abs(dB) * mpf(N) ** Jc)
            if rowA[-1] > 3 * abs(mpf(sh[Jc].numerator) / sh[Jc].denominator) / 2 * (2 * pi) ** Jc:
                okA = False
            ratB[N] = max(ratB.get(N, 0), rowB[-1] / (abs(ph[Jc]) * (2 * pi) ** Jc))
    check('Lemma 5.1 (a): the lower end of S against sigma^_J/2, J = 0..5, N = 64..4096 (below 3 times the next term)', okA,
          'N = 4096: N^J * error = ' + ' '.join(nstr(v, 3) for v in rowA))
    okB = ratB[256] < 3 and ratB[1000] < 1.5 and ratB[4096] < 1.1
    check('Lemma 5.1 (b): sum_{k<K} a_k(zeta) against Psi^_J: error / next term below 3 for N >= 256, and -> 1', okB,
          'largest ratio at N = 256, 1000, 4096: ' + ' '.join(nstr(ratB[n], 4) for n in (256, 1000, 4096)) + '; at N = 64 the cut at K = 16, of size 0.71^K, still shows: ' + nstr(ratB[64], 4))
    mp.dps = 40
    okC = True
    for t in (mpf('0.05'), mpf('0.01')):
        qq = exp(-t)
        val = sum(qq ** (n * (3 * n + 1) // 2) * (1 - qq ** (2 * n + 1)) for n in range(0, 400))
        for Jc in range(0, 6):
            d = abs(val - sum(ph[j] * t ** j for j in range(Jc)))
            if d > 3 * abs(ph[Jc]) * t ** Jc:
                okC = False
    check("Lemma 5.1 (b'): Psi(e^-t) against Psi^_J(t) at t = 0.05, 0.01, J = 0..5", okC)
    # (5.1): |h_k - T_J h_k| <= 2.28 * 0.65^k (4k|tau|)^J on |tau| <= 1/(8k)
    worst = mpf(0)
    for k in (1, 2, 5, 12):
        Jm = 6
        ser = [mpf(1)] + [mpf(0)] * (Jm - 1)
        def mul(a, b):
            c = [mpf(0)] * Jm
            for i in range(Jm):
                for j in range(Jm - i):
                    c[i + j] += a[i] * b[j]
            return c
        ser = mul(ser, [(-1) ** k * (-mpf(k * (k + 1)) / 2) ** j / factorial(j) for j in range(Jm)])
        for jj in range(1, k + 1):
            d = [(-mpf(jj)) ** j / factorial(j) for j in range(Jm)]; d[0] += 1
            inv = [mpf(0)] * Jm; inv[0] = 1 / d[0]
            for n in range(1, Jm):
                inv[n] = -sum(d[i] * inv[n - i] for i in range(1, n + 1)) / d[0]
            ser = mul(ser, inv)
        for _ in range(100):
            tau = mpc(random.uniform(-1, 1), random.uniform(-1, 1))
            tau = tau / abs(tau) * random.uniform(0.05, 1) / (8 * k)
            val = (-1) ** k * exp(-tau * k * (k + 1) / 2)
            for jj in range(1, k + 1):
                val /= 1 + exp(-jj * tau)
            for Jc in (1, 3, 5):
                d = abs(val - sum(ser[j] * tau ** j for j in range(Jc)))
                worst = max(worst, d / (mpf('2.28') * mpf('0.65') ** k * (4 * k * abs(tau)) ** Jc))
    check('(5.1): |h_k - T_J h_k| <= 2.28 * 0.65^k (4k|tau|)^J on |tau| <= 1/(8k), k = 1, 2, 5, 12, J = 1, 3, 5', worst <= 1,
          'largest ratio %s' % nstr(worst, 4))

def main():
    mp.dps = 60
    print('A. Lemma 2.1: exact identities at primitive roots of even order')
    worst = [mpf(0)] * 6
    cnt = 0
    from math import gcd
    for M in list(range(1, 16)) + [20, 33, 50]:
        N = 2 * M
        hs = [h for h in range(1, N) if gcd(h, N) == 1]
        if M > 15:
            hs = hs[:4] + hs[-2:]
        for h in hs:
            z = e(mpf(-h) / N)
            sig, T, S, B, A, poch, P = sums(z, M)
            cnt += 1
            worst[0] = max(worst[0], abs(sig - 2 * T))                                  # (a)
            worst[1] = max(worst[1], abs(T - (S + (-1) ** M * poch[M] * B)))            # (b)
            worst[2] = max(worst[2], abs(poch[M] - 2 * poch[M - 1]),
                           abs(poch[M - 1] - z ** (-(M * (M - 1) // 2)) * P[M - 1]) if M * (M - 1) % 2 == 0
                           else abs(poch[M - 1] - z ** (-M * (M - 1) // 2) * P[M - 1]))
            for k in range(M):                                                          # (c)
                worst[3] = max(worst[3], abs(poch[M - 1 - k] - poch[M - 1] * z ** (k * (k + 1) // 2) / P[k])
                               / max(1, abs(poch[M - 1 - k])))
            worst[4] = max(worst[4], abs(sig + 2 * A))                                  # (e) Cohen's Remark 4.6
            R = sum((-1) ** k * z ** (k * (k + 1) // 2) / P[k] for k in range(M))
            worst[5] = max(worst[5], abs(S - (-1) ** (M - 1) * poch[M - 1] * R))
    names = ['(a) sigma = 2 sum_{n<N}(-1)^n (z;z)_n', '(b) splitting at n = M',
             '(c) (z;z)_M = 2 (z;z)_{M-1}, (z;z)_{M-1} = z^{-M(M-1)/2}(-z;z)_{M-1}',
             '(c) reflection (z;z)_{M-1-k} = (z;z)_{M-1} z^{k(k+1)/2}/(-z;z)_k',
             '(e) sigma = -2 sum_{i<M}(-z;z)_i  (Cohen, Remark 4.6)',
             '(c) S = (-1)^{M-1}(z;z)_{M-1} sum_{k<M} a_k']
    for nm, wv in zip(names, worst):
        check(nm + '  [%d roots]' % cnt, wv < mpf(10) ** -40, 'worst %s' % nstr(wv, 3))
    wd = mpf(0)
    for M in list(range(1, 60)) + [100, 257]:
        z = e(mpf(-1) / (2 * M))
        poch = mpc(1)
        for n in range(1, M + 1):
            poch *= 1 - z ** n
        wd = max(wd, abs(poch - 2 * sqrt(M) * e(mpf(M - 1) / 8)) / sqrt(M))
    check('(d) (z;z)_M = 2 sqrt(M) e((M-1)/8) at z = e(-1/N), M = 1..59, 100, 257', wd < mpf(10) ** -40,
          'worst %s' % nstr(wd, 3))

    print('B. Proposition 4.6: the formal series, Lambda, the formula for 2B')
    J = 9
    sh = sigma_hat(J)
    print('     sigma^(tau) =', ' '.join(str(x) for x in sh))
    check('sigma^ begins 2 - 2 tau + 5 tau^2 - (55/3) tau^3 (the expansion printed by Zagier)',
          sh[:4] == [Fr(2), Fr(-2), Fr(5), Fr(-55, 3)])
    mp.dps = 60
    ph = psi_hat_num(J)
    print('     Psi^(tau)   =', ' '.join(nstr(x, 12) for x in ph))
    check('Psi^ begins 2/3 + (2/27) tau', abs(ph[0] - mpf(2) / 3) < mpf(10) ** -40 and abs(ph[1] - mpf(2) / 27) < mpf(10) ** -40)
    lam = [lam_coeff(m) for m in range(J)]
    # e^{tau/24} * lam-series
    ex = [mpf(1) / 24 ** j / factorial(j) for j in range(J)]
    prod = [sum(ex[i] * lam[j - i] for i in range(j + 1)) for j in range(J)]
    wv = max(abs(prod[j] - ph[j]) / max(1, abs(ph[j])) for j in range(J))
    check('Proposition 4.6 (c): Psi^(tau) = e^{tau/24} * sum_m (2/pi)(2m-1)!! L_{2m+1} (3 tau/(4 pi^2))^m, orders 0..%d' % (J - 1),
          wv < mpf(10) ** -35, 'worst rel. %s' % nstr(wv, 3))
    check('the first coefficients of Lambda(y) in 1/y: 2/3, 5 pi i/54, -17 pi^2/432',
          abs(lam[0] - mpf(2) / 3) < mpf(10) ** -40 and abs(lam[1] * 2 * pi - 5 * pi / 54) < mpf(10) ** -40
          and abs(lam[2] * (2 * pi) ** 2 - 17 * pi ** 2 / 432) < mpf(10) ** -40)
    # Lambda(N) itself against its expansion and against the exact formula of Corollary 54 (b)
    mp.dps = 40
    wv = mpf(0)
    for N in (40, 100, 400):
        tau = 2j * pi / N
        approx = sum(lam[m] * tau ** m for m in range(6))
        wv = max(wv, abs(Lambda(mpf(N)) - approx) * N ** 6)
    bound6 = 3 * abs(lam[6]) * (2 * pi) ** 6
    check('Proposition 4.6 (b): Lambda(N) - (6 terms) = O(N^-6) at N = 40, 100, 400: below 3 |lambda_6| N^-6', wv < bound6,
          'N^6 * error <= %s, |lambda_6| = %s' % (nstr(wv, 4), nstr(abs(lam[6]) * (2 * pi) ** 6, 4)))
    wv = mpf(0)
    for M in (4, 9, 20, 51):
        N = 2 * M
        mp.dps = 40 + N // 5
        z = e(mpf(-1) / N)
        sig, T, S, B, A, poch, P = sums(z, M)
        rhs = e(mpf(1) / (24 * N)) * (-exp(1j * pi / 4) * sqrt(N) * exp(1j * pi * N / 3) + Lambda(mpf(N)))
        wv = max(wv, abs(2 * B - rhs))
    check('Proposition 4.6 (a): 2B = zeta^{-1/24}(-w sqrt(N) e^{i pi N/3} + Lambda(N)), N = 8, 18, 40, 102',
          wv < mpf(10) ** -18, 'worst %s (the series of Lambda is cut at k = 400)' % nstr(wv, 3))

    print('C. Two estimates in the proof of Lemma 5.1')
    mp.dps = 30
    ok = True
    for N in (8, 20, 64, 200, 1000):
        pr = mpf(1)
        for m in range(1, N // 4 + 1):
            pr *= 2 * sin(pi * m / N)
            if pr > (2 * sin(pi * (m + 1) / (2 * N))) ** m * (1 + mpf(10) ** -20):
                ok = False
    check('prod_{l<=m} 2 sin(pi l/N) <= (2 sin(pi(m+1)/(2N)))^m for m <= N/4', ok)
    import random
    random.seed(3)
    wmax = mpf(0)
    for k in (1, 2, 5, 12, 40, 100):
        for _ in range(200):
            tau = mpc(random.uniform(-1, 1), random.uniform(-1, 1))
            tau = tau / abs(tau) * random.uniform(0, 1) / (4 * k)
            val = exp(-tau * k * (k + 1) / 2)
            for j in range(1, k + 1):
                val /= 1 + exp(-j * tau)
            wmax = max(wmax, abs(val) / (mpf('1.14') * mpf('0.65') ** k))
    check('|a_k(e^-tau)| <= 1.14 * 0.65^k on |tau| <= 1/(4k)  (1200 random points)', wmax <= 1,
          'largest ratio %s' % nstr(wmax, 4))

    print('D. Theorem 5.2: sigma(e(-1/N)) + sqrt(2) N e(-N/48 + 1/(24N)) - sum_{j<J} s_j tau^j, times N^J')
    J = 8
    sh = sigma_hat(J)
    Ns = [8, 14, 30, 50, 64, 100, 250, 256, 502, 1000, 1024, 2000, 3000, 4096, 6000]
    print('        N ' + ''.join('     J=%d   ' % j for j in range(0, 7)))
    rows = {}
    for N in Ns:
        M = N // 2
        mp.dps = int(0.075 * N) + 60
        z = e(mpf(-1) / N)
        sig = sums(z, M)[0]
        tau = 2j * pi / N
        main_term = -sqrt(2) * N * e(-mpf(N) / 48 + mpf(1) / (24 * N))
        row = []
        for Jc in range(0, 7):
            d = sig - main_term - sum(mpf(sh[j].numerator) / sh[j].denominator * tau ** j for j in range(Jc))
            row.append(abs(d) * mpf(N) ** Jc)
        rows[N] = row
        print('   %6d ' % N + ' '.join('%10s' % nstr(x, 5) for x in row))
    lim = [abs(mpf(sh[j].numerator) / sh[j].denominator) * (2 * pi) ** j for j in range(7)]
    print('    limit ' + ' '.join('%10s' % nstr(x, 5) for x in lim) + '    (= |s_J| (2 pi)^J)')
    okD = all(abs(rows[6000][j] / lim[j] - 1) < mpf('0.02') * (j + 1) for j in range(7))
    check('N^J * |remainder| tends to |s_J|(2 pi)^J for J = 0..6 (at N = 6000 within 2(J+1) per cent)', okD)
    okD = all(rows[N][j] < 3 * lim[j] for N in Ns for j in range(7))
    check('the remainder is below 3 |s_J| (2 pi/N)^J at every N of the table', okD)
    # the form of the first-order statement
    wv = mpf(0)
    for N in (64, 256, 1000, 4096):
        M = N // 2
        mp.dps = int(0.075 * N) + 60
        z = e(mpf(-1) / N)
        sig = sums(z, M)[0]
        d = sig - (-sqrt(2) * N * e(-mpf(N) / 48) + 2 - sqrt(2) * pi * 1j / 12 * e(-mpf(N) / 48))
        wv = max(wv, abs(d) * N)
    check('sigma = -sqrt2 N e(-N/48) + 2 - (sqrt2 pi i/12) e(-N/48) + O(1/N)', wv < 20, 'N * error <= %s' % nstr(wv, 4))

    print('E. Corollary 5.3')
    wv = mpf(0)
    for N in (64, 250, 1000, 4096):
        M = N // 2
        mp.dps = int(0.075 * N) + 60
        z = e(mpf(-1) / N)
        sig, T, S, B, A, poch, P = sums(z, M)
        tau = 2j * pi / N
        sh3 = sum(mpf(sh[j].numerator) / sh[j].denominator * tau ** j for j in range(3))
        Aap = N / sqrt(2) * e(-mpf(N) / 48 + mpf(1) / (24 * N)) - sh3 / 2
        wv = max(wv, abs(A - Aap) * mpf(N) ** 3)
    check('A = (N/sqrt2) e(-N/48 + 1/(24N)) - sigma^_3(tau)/2 + O(N^-3)', wv < 3000, 'N^3 * error <= %s' % nstr(wv, 4))
    part_F()

    print()
    print('ALL CHECKS PASSED' if not FAIL else 'FAILED: ' + '; '.join(FAIL))
    return 0 if not FAIL else 1

if __name__ == '__main__':
    sys.exit(main())
