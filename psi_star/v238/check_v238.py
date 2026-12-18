"""Independent check of addendum v238 (Claude Opus, 18 Dec 2026). Own code; nothing from g3_radial_limits.py, no sympy.
Theta functions are evaluated by their series (Jacobi triple product as a bilateral sum, Euler's pentagonal series),
not as products.

A. Lemma P318 (a), (b) as identities in x, q at random complex points (|q| < 1, not roots of unity), m <= 10.
B. Lemma P317 (b), (c), Theorem 250 (the four functions) and the divisibility (1 + x^m) | N_m: all primitive
   q of order m <= 15, random x.
C. Corollary 102 (a) at random x; (b) (3.2) and (3.3) at x^m = 1; (c) the printed form fails for k = 2..6.
D. Lemma P319 (a): (4.3) at generic (X, Q) for both signs, with my own g3, j, AL.
E. Theorem 251 at new cases with 3 | k' and ||alpha|| < 1/6 (both parities of hB'), and the sign test of Remark 2:
   with the wrong sign the difference does not converge to G_{k'}.
"""
import random
from math import gcd
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, floor, nstr
mp.dps = 40
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def e(s): return exp(2j * pi * s)
def poch(a, q, n):
    r = mpc(1)
    for i in range(n): r *= 1 - a * q**i
    return r

def S_(m, x, q): return sum(poch(q/x, q, j-1) * poch(x, q, j) * q**j for j in range(1, m+1))
def T_(m, x, q): return sum(q**n * poch(x, q, n) * poch(q/x, q, n) for n in range(m))
def Nm(m, x, q): return sum((-1)**j * x**(3*j-2) * q**(-((3*j+1)*j)//2) * (q**j + x) for j in range(1, m+1))
def G(m, x, q): return Nm(m, x, q) / (1 + x**(3*m))
def Dl(m, x): return 2 - x**m - x**(-m)
def Ftail(m, x, q): return -1/x + S_(m, x, q) / (x**2 * (1 - Dl(m, x)))
def Ffwd(m, x, q): return sum(q**(j*(j-1)) / (poch(x, q, j) * poch(q/x, q, j)) for j in range(1, m+1)) / (1 - 1/Dl(m, x))
def FSch(m, x, q): return T_(m, x, q) / (1 - x**m - x**(-m))

random.seed(5)
def rc(r=1.5): return mpc(random.uniform(-r, r), random.uniform(-r, r))
print("A. Lemma P318")
wa = 0
for m in range(1, 11):
    for _ in range(3):
        x = rc(); q = mpc(random.uniform(-.7, .7), random.uniform(-.7, .7))
        A = S_(m, x*q, q) + x**3*q**2*S_(m, x, q) + x**3*q**2 - x*q
        B = q*(1 - x**2*q)*poch(q/x, q, m-1)*poch(x, q, m+1)
        C = S_(m, x, q) + x**2*T_(m, x, q) - x*(1 - poch(x, q, m)*poch(q/x, q, m))
        wa = max(wa, abs(A - B)/max(1, abs(B)), abs(C))
ok(wa < 1e-30, "P318 (a), (b) at 30 random (x, q), m <= 10: %.1e" % wa)

print("B. Lemma P317, Theorem 250")
wsh = wc = w4 = wdiv = 0; nq = 0
for m in range(1, 16):
    for h in range(m):
        if gcd(h, m) != 1: continue
        q = e(mpf(h)/m); nq += 1
        for _ in range(2):
            x = rc(1.3)
            g = G(m, x, q)
            wsh = max(wsh, abs(G(m, x*q, q) + x**3*g + x**2 + x) / max(1, abs(g)))
            wc = max(wc, abs(g + G(m, e(mpf(1)/3)*x, q) + G(m, e(mpf(2)/3)*x, q)) / max(1, abs(g)))
            w4 = max(w4, max(abs(f(m, x, q) - g) for f in (Ftail, Ffwd, FSch)) / max(1, abs(g)))
        for r in range(m):
            xr = e((mpf(2*r) + 1) / (2*m))           # roots of 1 + x^m
            wdiv = max(wdiv, abs(Nm(m, xr, q)))
ok(wsh < 1e-30 and wc < 1e-30, "P317 (b) the shift equation and (c) the cube-root sum at all %d primitive q of order <= 15: %.1e, %.1e" % (nq, wsh, wc))
ok(w4 < 1e-30, "Theorem 250: G = F^tail = F^fwd = F^Sch at the same points: %.1e" % w4)
ok(wdiv < 1e-30, "Theorem 250: N_m vanishes at every root of 1 + x^m: %.1e" % wdiv)

print("C. Corollary 102")
w31 = w32 = w33 = 0; fails = []
for k in range(1, 7):
    m = 3*k
    for h in range(m):
        if gcd(h, m) != 1: continue
        q = e(mpf(h)/m)
        x = rc(1.2)
        lhs = sum((-1)**j * x**(3*j-2) * q**(-((3*j+1)*j)//2) * (q**j*(1 + x**m*q**k) + x*(1 + x**m*q**(2*k))) for j in range(1, k+1)) / (1 - x**m + x**(2*m))
        w31 = max(w31, abs(lhs - G(m, x, q)) / max(1, abs(lhs)))
        for r in range(m):
            x = e(mpf(r)/m)
            rhs = -1/x + S_(m, x, q) / x**2
            cor = sum((-1)**j * x**(3*j-2) * q**(-((3*j+1)*j)//2) * (q**j*(1 + x**m*q**k) + x*(1 + x**m*q**(2*k))) for j in range(1, k+1)) / (1 - x**m + x**(2*m))
            prt = sum((-1)**j * x**(3*j-2) * q**(-((3*j+1)*j)//2) * (q*(1 + x**m*q**k) + x*(1 + x**m*q**(2*k))) for j in range(1, k+1)) / (1 - x**m + x**(2*m))
            w32 = max(w32, abs(cor - rhs))
            if k >= 2: fails.append(abs(prt - rhs))
            if k == 1: w32 = max(w32, abs(prt - rhs))
for m in range(1, 13):
    for h in range(m):
        if gcd(h, m) != 1: continue
        q = e(mpf(h)/m)
        for r in range(m):
            x = e(mpf(r)/m)
            w33 = max(w33, abs(Nm(m, x, q)/2 - (-1/x + S_(m, x, q)/x**2)))
ok(w31 < 1e-30, "Corollary 102 (a): (3.1) = G_{3k} at random x, k <= 6, all primitive q: %.1e" % w31)
ok(w32 < 1e-30 and w33 < 1e-30, "Corollary 102 (b): corrected (3.2) at every x^{3k} = 1, k <= 6 (and the printed form at k = 1); (3.3) for all m <= 12: %.1e, %.1e" % (w32, w33))
q6 = e(mpf(1)/6); x = q6; k = 2
prt = sum((-1)**j * x**(3*j-2) * q6**(-((3*j+1)*j)//2) * (q6*(1 + x**6*q6**k) + x*(1 + x**6*q6**(2*k))) for j in range(1, 3)) / (1 - x**6 + x**12)
rhs = -1/x + S_(6, x, q6)/x**2
ok(abs(prt - (-1 - q6)) < 1e-35 and abs(rhs + 1) < 1e-35 and max(fails) > 0.5,
   "Corollary 102 (c): at k = 2, q = x = zeta_6 the printed left side is -1 - zeta_6, the right side -1; the printed form fails somewhere for each k = 2..6 (largest miss %.2f)" % max(fails))

print("D. Lemma P319 (a)")
def jth(x, q):
    """j(x, q) = (x, q/x, q; q)_inf = sum_n (-1)^n q^{n(n-1)/2} x^n; stop when the Gaussian factor has won by e^{-150}."""
    L = -log(abs(q)); lx = abs(log(abs(x)))
    s = mpc(0); n = 0
    while True:
        for nn in ((n, -n) if n else (0,)):
            s += (-1)**nn * q**(nn*(nn-1)//2) * x**nn
        if n > 5 and (n*(n-1)/2 - n) * L - n * lx > 150 + mp.dps * 2.31: return s
        n += 1
def qinf(q):
    L = -log(abs(q)); s = mpc(1); n = 1
    while True:
        s += (-1)**n * (q**(n*(3*n-1)//2) + q**(n*(3*n+1)//2))
        if n*(3*n-1)/2 * L > 150 + mp.dps * 2.31: return s
        n += 1
def g3(X, Q, _depth=0):
    """stop only when Q^{n(n-1)} has beaten every possible growth of 1/(X, Q/X; Q)_n (each factor is at least
    e^{-logmax}), never on a single small term; if the largest term exceeds the working precision by less than
    25 digits, recompute with more digits (the terms can be much larger than their sum near a root of unity)."""
    L = -log(abs(Q)); s = mpc(0); n = 1; P = mpc(1); logmax = mpf(0); big = mpf(0)
    while True:
        f = (1 - X*Q**(n-1)) * (1 - Q**n/X); P *= f
        logmax = max(logmax, -log(abs(f)))
        term = Q**(n*(n-1)) / P; s += term; big = max(big, abs(term))
        if n > 20 and n*(n-1)*L - n*logmax > 150 + mp.dps * 2.31: break
        n += 1
    need = int(mp.log10(big + 1)) + 25 + int(mp.log10(abs(s) + 1) < 0) * 0
    if need > mp.dps and _depth < 3:
        old = mp.dps; mp.dps = need + 10
        r = g3(mpc(X), mpc(Q), _depth + 1); mp.dps = old
        return +r
    return s
def gt(X, Q):
    s = mpc(0); n = 1; P1 = mpc(1); P2 = mpc(1)
    while True:
        P2 *= 1 - X*Q**(n-1)                    # (X; Q)_n
        if n > 1: P1 *= 1 - Q**(n-1)/X          # (Q/X; Q)_{n-1}
        term = P1 * P2 * Q**n; s += term
        if n > 20 and abs(term) < mpf(10)**-38: return s
        n += 1
def AL(X, Q, Qh):
    s = mpc(0); n = 0
    while True:
        for nn in ((n, -n) if n else (0,)):
            s += (-X)**nn * Qh**(nn*nn) / (1 - Q**nn / (X*Qh))
        if n > 5 and abs(Qh)**(n*n) * max(abs(X), 1/abs(X))**n < mpf(10)**-38: break
        n += 1
    return jth(X, Q) / (X**3 * qinf(Q) * jth(X*Qh, Q)) * s
def Mf(X, Q, Qh):
    return qinf(Q)**2 * jth(Qh, Q)**2 / (X * jth(X*Qh, Q)**2 * jth(X, Q))
wd = 0
for X, Qh in [(mpc('0.53', '0.31'), mpc('0.41', '0.22')), (mpc('-0.7', '0.45'), mpc('-0.35', '0.5'))]:
    for eps in (1, -1):
        Q = Qh**2; Qe = eps*Qh
        lhs = g3(X, Q) - Mf(X, Q, Qe)
        rhs = -1/X + gt(X, Q)/X**2 + AL(X, Q, Qe)
        wd = max(wd, abs(lhs - rhs) / max(1, abs(lhs)))
ok(wd < 1e-30, "P319 (a): (4.3) at two generic (X, Q), both signs, own series for g3, j, (Q;Q), AL: %.1e" % wd)
X, Qh = mpc('0.53', '0.31'), mpc('0.41', '0.22'); Q = Qh**2
printed = g3(X, Q) - Mf(X, Q, Qh) / qinf(Q)          # Lemma 3.6 as printed: (q)_inf instead of (q)_inf^2
miss = abs(printed - (-1/X + gt(X, Q)/X**2 + AL(X, Q, Qh)))
ok(miss > 0.1, "errata item 14, Lemma 3.6: with (q)_inf in place of (q)_inf^2 the decomposition fails (miss %.3f)" % miss)

print("E. Theorem 251 and the sign")
mp.dps = 260  # j(X, Q) is of size e^{-(1/2 - ||alpha||)^2 2 pi^2/(k'^2 B t)}, about 10^-80 at k'^2 B t = 0.02, and it is
              # computed as a sum of terms of size 1; g3 and M are each about e^{1.6/(k'^2 B t)}, their difference O(1)
from fractions import Fraction
def case(a, b, A, B, h, k):
    g_ = gcd(k, B); kp, Bp = k // g_, B // g_
    alpha = (kp * (Fraction(a, b) + Fraction(A*h, k))) % 1        # exact
    return kp, Bp, alpha
found = []
for b in (2, 3, 4, 5, 7):
    for a in range(1, b):
        if gcd(a, b) != 1: continue
        for A in range(1, 6):
            for B in range(1, 6):
                for k in (3, 6, 9, 12):
                    for h in range(1, k):
                        if gcd(h, k) != 1: continue
                        kp, Bp, alpha = case(a, b, A, B, h, k)
                        nal = min(alpha, 1 - alpha)
                        if kp % 3 == 0 and 0 < nal < Fraction(1, 6) - Fraction(1, 50) and kp <= 6:
                            found.append((a, b, A, B, h, k, kp, Bp, alpha))
random.seed(2); pick = []
for par in (1, 0):
    for kpwant in (3, 6):
        c = [f for f in found if (f[4]*f[7]) % 2 == par and f[6] == kpwant]
        if c: pick.append(random.choice(c))
print("   cases (a, b, A, B, h, k; k', B', alpha):", [(f[:6], f[6], f[7], str(f[8])) for f in pick])
rows = []; allok = True; signtest = []
for (a, b, A, B, h, k, kp, Bp, alpha) in pick:
    eps = 1 if (h*Bp) % 2 == 1 else -1
    X0 = e(mpf(a)/b + mpf(h*A)/k); Q0 = e(mpf(h*Bp)/kp)
    target = G(kp, X0, Q0)
    vals = []; wrong = []
    for T in (mpf('0.08'), mpf('0.04'), mpf('0.02')):
        t = T / (kp**2 * B)
        tau = mpf(h)/k + 1j*t/(2*pi)
        X = e(mpf(a)/b + A*tau); Q = e(B*tau); qB2 = exp(1j*pi*B*tau)
        g = g3(X, Q)
        vals.append(abs(g - Mf(X, Q, eps*qB2) - target))
        if kp % 2 == 1 and eps == -1:
            wrong.append(abs(g - Mf(X, Q, qB2) - target))
    good = vals[0] / vals[1] > 1.7 and vals[1] / vals[2] > 1.7     # the distance halves with t: O(t) convergence to the limit
    allok &= good
    rows.append(((a, b, A, B, h, k), kp, eps, alpha, vals))
    if wrong: signtest.append(wrong)
for r in rows: print("   %s k'=%d eps=%+d alpha=%s: |g3 - M^eps - G_{k'}(X0; Q0)| at k'^2 B t = 0.08, 0.04, 0.02: %s" % (r[0], r[1], r[2], str(r[3]), ', '.join(nstr(v, 3) for v in r[4])))
ok(allok, "Theorem 251 at %d new cases with 3 | k' and ||alpha|| < 1/6, both parities of hB': the distance to G_{k'}(X0; Q0) halves with each halving of t (O(t) convergence)" % len(rows))
if signtest:
    print("   with the other sign (+1) where eps = -1: %s" % ['; '.join(nstr(v, 3) for v in w) for w in signtest])
    ok(all(w[-1] > 1e-2 for w in signtest), "Remark 2: with the sign +1 at k' odd, hB' even, the difference does not tend to G_{k'} (the sign matters)")
print("\n%d of %d checks passed" % (N_OK, N_ALL))
