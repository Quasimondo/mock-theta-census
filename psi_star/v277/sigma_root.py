"""Addendum v277: Cohen's sigma at e(-1/N), N even -- the exact splitting and the expansion to all orders.

Run without arguments (about one minute):  python3 psi_star/v277/sigma_root.py
Own code; nothing imported from other scripts of the repository.

Parts
 A  exact identities at primitive roots of even order (Lemma P378)
 B  the formal series  sigma^(tau), Psi^(tau)  and the coefficients of Lambda (Lemma P379 (c))
 C  the estimates used in the proof (Lemma P379 (a), (b))
 D  Theorem 309: sigma(e(-1/N)) against the expansion, J = 0..6, N up to 6000
 E  Corollary 144: the sum A and Delta_e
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
    """Lambda(y) of Theorem 203 of v193.  The series over k converges only conditionally; here the first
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

def main():
    mp.dps = 60
    print('A. Exact identities at primitive roots of even order (Lemma P378)')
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

    print('B. The formal series (Lemma P379 (c))')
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
    check('Psi^(tau) = e^{tau/24} * sum_m (2/pi)(2m-1)!! L_{2m+1} (3 tau/(4 pi^2))^m, orders 0..%d' % (J - 1),
          wv < mpf(10) ** -35, 'worst rel. %s' % nstr(wv, 3))
    check('the coefficients of Lambda: 2/3, 5 pi i/54, -17 pi^2/432 (v193) from the same formula',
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
    check('Lambda(N) - (6 terms) = O(N^-6) at N = 40, 100, 400: below 3 |lambda_6| N^-6', wv < bound6,
          'N^6 * error <= %s, |lambda_6| = %s' % (nstr(wv, 4), nstr(abs(lam[6]) * (2 * pi) ** 6, 4)))
    wv = mpf(0)
    for M in (4, 9, 20, 51):
        N = 2 * M
        mp.dps = 40 + N // 5
        z = e(mpf(-1) / N)
        sig, T, S, B, A, poch, P = sums(z, M)
        rhs = e(mpf(1) / (24 * N)) * (-exp(1j * pi / 4) * sqrt(N) * exp(1j * pi * N / 3) + Lambda(mpf(N)))
        wv = max(wv, abs(2 * B - rhs))
    check('Corollary 54 (b) of v193: 2B = zeta^{-1/24}(-w sqrt(N) e^{i pi N/3} + Lambda(N)), N = 8, 18, 40, 102',
          wv < mpf(10) ** -18, 'worst %s (the series of Lambda is cut at k = 400)' % nstr(wv, 3))

    print('C. The estimates of the proof (Lemma P379 (a), (b))')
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

    print('D. Theorem 309: sigma(e(-1/N)) + sqrt(2) N e(-N/48 + 1/(24N)) - sum_{j<J} s_j tau^j, times N^J')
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

    print('E. Corollary 144')
    wv = mpf(0); wv2 = mpf(0); wv3 = mpf(0)
    for N in (64, 250, 1000, 4096):
        M = N // 2
        mp.dps = int(0.075 * N) + 60
        z = e(mpf(-1) / N)
        sig, T, S, B, A, poch, P = sums(z, M)
        tau = 2j * pi / N
        sh3 = sum(mpf(sh[j].numerator) / sh[j].denominator * tau ** j for j in range(3))
        Aap = N / sqrt(2) * e(-mpf(N) / 48 + mpf(1) / (24 * N)) - sh3 / 2
        wv = max(wv, abs(A - Aap) * mpf(N) ** 3)
        wv3 = max(wv3, abs(P[M - 1] - sqrt(M) * e(-mpf(M - 1) / 8)) / sqrt(M))
        for ee in (-3, -1, 1, 5):
            De = 4 * (-1) ** (M + (ee - 1) // 2) * P[M - 1] * A
            Dap = (-1) ** ((ee + 1) // 2) * 2 * N * (
                -exp(1j * pi / 4) * sqrt(N) * exp(1j * pi * N / 3) * e(mpf(1) / (24 * N))
                + (-1) ** M * e(-mpf(M - 1) / 8) / (2 * sqrt(M)) * sh3)
            wv2 = max(wv2, abs(De - Dap) * mpf(N) ** 2.5)
    check('A = (N/sqrt2) e(-N/48 + 1/(24N)) - sigma^_3(tau)/2 + O(N^-3)', wv < 3000, 'N^3 * error <= %s' % nstr(wv, 4))
    check('(-zeta;zeta)_{M-1} = sqrt(M) e(-(M-1)/8)  (Lemma P183 (c) of v187)', wv3 < mpf(10) ** -40)
    check('Delta_e = (-1)^{(e+1)/2} [ -2w N^{3/2} e^{i pi N/3} e(1/(24N)) + (-1)^M sqrt(2N) e(-(M-1)/8) sigma^_3(tau) ] + O(N^-5/2)',
          wv2 < 20000, 'N^2.5 * error <= %s' % nstr(wv2, 4))

    print()
    print('ALL CHECKS PASSED' if not FAIL else 'FAILED: ' + '; '.join(FAIL))
    return 0 if not FAIL else 1

if __name__ == '__main__':
    sys.exit(main())
