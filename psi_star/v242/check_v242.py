"""Independent check of addendum v242 (Claude Opus, 18 Dec 2026). Own code; nothing from g3_boundary_limits.py, no
sympy. The series for g3, j, (Q;Q)_inf, AL are those of my check of v238 (psi_star/v238/check_v238.py), copied here.

A. Lemma P326 (a): T_m(x1, x2)^m P_m(x1, x2) = C_m x1^{m(m-3)/2} x2^{m(m+1)/2} at random points of the Fermat curve
   (1 - x1^m)(1 - x2^m) = 1 (x2 taken among all m-th roots), all primitive q0 of order m <= 9; |C_m| = m^{m/2}; and
   that the identity fails off the curve.
B. Lemma P326 (b): (1.1) at random Y; (1.2) at X0^m = e^{+-i pi/3} for all such X0, m <= 8, random A, B, with R and C_0
   taken as Laurent coefficients of G_m(X0 e^u; q0) by a trapezoid rule on a circle |u| = rho (no closed forms), G_m
   computed both as -T_m(x, 1/x)/(1 - Delta_m) and from the numerator N_m of v238.
C. Lemma P327: |AL_eps(X, Q)| at a boundary cusp against exp(-pi^2/(18 T)).
D. Theorem 260 at boundary cusps not among the eleven of Check 4 of g3_boundary_limits.py, with both signs eps,
   odd and even k', 3 | k', A < 0 and A > B: g3 - M/2 against C_0 + 3(1/2 - A/B) R; the distance should halve with t.
   And: with M in place of M/2, or with the other sign, the difference diverges.
"""
import random
from math import gcd
from fractions import Fraction
from mpmath import mp, mpf, mpc, exp, pi, sqrt, log, nstr, diff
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
def T2(m, x1, x2, q0): return sum(q0**r * poch(x1, q0, r) * poch(q0*x2, q0, r) for r in range(m))
def P2(m, x1, x2, q0):
    r = mpc(1)
    for i in range(m): r *= (1 - x1*q0**i)**i * (1 - x2*q0**(i+1))**(i+1)
    return r
def Cm(m, q0):
    r = (-1)**(m*(m+1)//2) * q0**(m*(m+1)*(2*m+1)//6)
    for i in range(1, m): r *= (1 - q0**i)**i
    return r
random.seed(11)
def rc(r=1.3): return mpc(random.uniform(-r, r), random.uniform(-r, r))

print("A. Lemma P326 (a)")
worst = 0; worst_mod = 0; offc = mpf(10)**9; npts = 0
for m in range(1, 10):
    for h in range(m):
        if gcd(h, m) != 1: continue
        q0 = e(mpf(h)/m)
        worst_mod = max(worst_mod, abs(abs(Cm(m, q0)) - mpf(m)**(mpf(m)/2)) / mpf(m)**(mpf(m)/2))
        for _ in range(2):
            x1 = rc()
            x2m = -x1**m / (1 - x1**m)
            for k in range(m):
                x2 = x2m**(mpf(1)/m) * e(mpf(k)/m)
                lhs = T2(m, x1, x2, q0)**m * P2(m, x1, x2, q0)
                rhs = Cm(m, q0) * x1**(m*(m-3)//2) * x2**(m*(m+1)//2)
                worst = max(worst, abs(lhs - rhs) / abs(rhs)); npts += 1
            if m >= 2:   # off the curve: perturb x2
                x2 = x2m**(mpf(1)/m) * 1.01
                lhs = T2(m, x1, x2, q0)**m * P2(m, x1, x2, q0)
                rhs = Cm(m, q0) * x1**(mpf(m*(m-3))/2) * x2**(m*(m+1)//2)
                offc = min(offc, abs(lhs - rhs) / abs(rhs))
ok(worst < mpf(10)**-30, "P326 (a) at %d points on the Fermat curve, all primitive q0 of order <= 9: %s" % (npts, nstr(worst, 3)))
ok(worst_mod < mpf(10)**-30, "|C_m(q0)| = m^(m/2) for all primitive q0 of order <= 9")
ok(offc > 1e-4, "control: 1%% off the curve the identity fails (smallest relative miss %s)" % nstr(offc, 3))

print("B. Lemma P326 (b)")
def Dm(m, x1, x2): return (1 - x1**m) * (1 - x2**m)
def Sfwd(m, X0, Y, q0):
    return sum(q0**(j*(j+1)) * Y**(2*j+1) / (poch(X0*Y, q0, j+1) * poch(q0*Y/X0, q0, j+1)) for j in range(m))
def Stail(m, X0, Y, q0):
    return X0**-2 * Y * sum(poch(q0*Y/X0, q0, j-1) * poch(X0*Y, q0, j) * q0**j for j in range(1, m+1))
def Gm(m, x, q0): return -T2(m, x, 1/x, q0) / (1 - Dm(m, x, 1/x))
def Nm(m, x, q): return sum((-1)**j * x**(3*j-2) * q**(-((3*j+1)*j)//2) * (q**j + x) for j in range(1, m+1))
def laurent(f, rho, n=96):
    """coefficients c_{-1}, c_0 of f(u) on |u| = rho by the trapezoid rule"""
    c = {-1: mpc(0), 0: mpc(0)}
    for k in range(n):
        u = rho * e(mpf(k)/n); fu = f(u)
        c[-1] += fu * u / n; c[0] += fu / n
    return c[-1], c[0]
w11 = 0; w12 = 0; wN = 0; n12 = 0
for m in range(1, 9):
    for h in range(m):
        if gcd(h, m) != 1: continue
        q0 = e(mpf(h)/m)
        for sg in (1, -1):
            for kroot in range(m):
                X0 = e((mpf(sg)/6 + kroot) / m)
                Y = rc(0.9)
                lhs1 = Sfwd(m, X0, Y, q0); rhs1 = T2(m, X0/Y, 1/(X0*Y), q0) / (Y * Dm(m, X0/Y, 1/(X0*Y)))
                lhs2 = Stail(m, X0, Y, q0); rhs2 = (1 - Dm(m, X0*Y, Y/X0)) / X0 - Y * T2(m, X0*Y, Y/X0, q0)
                w11 = max(w11, abs(lhs1 - rhs1) / max(1, abs(rhs1)), abs(lhs2 - rhs2) / max(1, abs(rhs2)))
                if kroot > 1 and m > 4: continue      # (1.2) at up to two roots per (m, q0, sigma)
                xx = X0 * e(mpf(1)/17)
                wN = max(wN, abs(Gm(m, xx, q0) - Nm(m, xx, q0) / (1 + xx**(3*m))) / max(1, abs(Gm(m, xx, q0))))
                R, C0 = laurent(lambda u: Gm(m, X0 * exp(u), q0), mpf(1)/(20*m))
                for (A, B) in [(0, 1), (random.randint(-3, 5), random.randint(1, 4))]:
                    dS = diff(lambda yy: Sfwd(m, X0, yy, q0) + Stail(m, X0, yy, q0), 1)
                    sA = sum(X0*q0**i/(1 - X0*q0**i) - q0**(i+1)/X0/(1 - q0**(i+1)/X0) for i in range(m))
                    sB = sum(i*X0*q0**i/(1 - X0*q0**i) + (i+1)*q0**(i+1)/X0/(1 - q0**(i+1)/X0) for i in range(m))
                    lhs = (-1/X0 - (mpf(7)/3 + 2*(sB*B + sA*A)/(m*m*B)) * Sfwd(m, X0, 1, q0) - dS/m) / 2
                    rhs = C0 + 3*(mpf(1)/2 - mpf(A)/B) * R
                    w12 = max(w12, abs(lhs - rhs) / max(1, abs(rhs))); n12 += 1
ok(w11 < mpf(10)**-30, "(1.1): both identities at random Y, all X0 with X0^m = e^(+-i pi/3), m <= 8: %s" % nstr(w11, 3))
ok(wN < mpf(10)**-30, "G_m = -T_m(x, 1/x)/(1 - Delta_m) = N_m/(1 + x^{3m}) at test points: %s" % nstr(wN, 3))
ok(w12 < mpf(10)**-25, "(1.2) at %d cases (m <= 8, both sigma, random A, B), R and C_0 by contour integration: %s" % (n12, nstr(w12, 3)))

# ---------- the series of my v238 check ----------
def jth(x, q):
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
    L = -log(abs(Q)); s = mpc(0); n = 1; P = mpc(1); logmax = mpf(0); big = mpf(0)
    while True:
        f = (1 - X*Q**(n-1)) * (1 - Q**n/X); P *= f
        logmax = max(logmax, -log(abs(f)))
        term = Q**(n*(n-1)) / P; s += term; big = max(big, abs(term))
        if n > 20 and n*(n-1)*L - n*logmax > 150 + mp.dps * 2.31: break
        n += 1
    need = int(mp.log10(big + 1)) + 25
    if need > mp.dps and _depth < 3:
        old = mp.dps; mp.dps = need + 10
        r = g3(mpc(X), mpc(Q), _depth + 1); mp.dps = old
        return +r
    return s
def AL(X, Q, Qh):
    s = mpc(0); n = 0
    while True:
        for nn in ((n, -n) if n else (0,)):
            s += (-X)**nn * Qh**(nn*nn) / (1 - Q**nn / (X*Qh))
        if n > 5 and abs(Qh)**(n*n) * max(abs(X), 1/abs(X))**n < mpf(10)**(-mp.dps):
            break
        n += 1
    return jth(X, Q) / (X**3 * qinf(Q) * jth(X*Qh, Q)) * s
def Mf(X, Q, Qh):
    return qinf(Q)**2 * jth(Qh, Q)**2 / (X * jth(X*Qh, Q)**2 * jth(X, Q))

def params(a, b, A, B, h, k):
    g_ = gcd(k, B); kp, Bp = k // g_, B // g_
    alpha = (kp * (Fraction(a, b) + Fraction(A*h, k))) % 1
    return kp, Bp, alpha
GEMINI = {(1, 6, 0, 1, 1, 1), (1, 6, 1, 2, 1, 1), (1, 6, 2, 3, 1, 1), (1, 6, 0, 1, 2, 5), (1, 6, 0, 1, 3, 5), (1, 6, 0, 1, 2, 7),
          (1, 18, 0, 1, 2, 3), (1, 12, 0, 1, 1, 2), (1, 3, 1, 2, 3, 8), (1, 6, -1, 2, 2, 5), (1, 6, 4, 3, 1, 5)}
found = []
for b in (2, 3, 4, 6, 9, 12):
    for a in range(1, b):
        if gcd(a, b) != 1: continue
        for A in range(-2, 6):
            for B in range(1, 5):
                for k in range(1, 10):
                    for h in range(0 if k == 1 else 1, k):
                        if gcd(h, k) != 1: continue
                        kp, Bp, alpha = params(a, b, A, B, h, k)
                        if alpha in (Fraction(1, 6), Fraction(5, 6)) and kp <= 6 and (a, b, A, B, h, k) not in GEMINI:
                            found.append((a, b, A, B, h, k, kp, Bp, alpha))
random.seed(4)
want = [lambda f: f[6] % 2 == 1 and f[6] > 1 and (f[4]*f[7]) % 2 == 1,      # k' odd, eps = +1
        lambda f: f[6] % 2 == 1 and (f[4]*f[7]) % 2 == 0,                    # k' odd, eps = -1
        lambda f: f[6] % 2 == 0 and f[6] > 2,                                # k' even (4 or 6)
        lambda f: f[6] == 3 and (f[4]*f[7]) % 2 == 0,                        # 3 | k', eps = -1
        lambda f: f[6] == 6,                                                 # 6 = k'
        lambda f: f[2] < 0 and f[6] > 1,                                     # A < 0
        lambda f: f[2] > f[3] and f[6] > 1,                                  # A > B
        lambda f: f[1] == 9]                                                 # b = 9
pick = []
for w in want:
    c = [f for f in found if w(f) and f not in pick]
    if c: pick.append(random.choice(c))

print("C. Lemma P327")
mp.dps = 260
(a, b, A, B, h, k, kp, Bp, alpha) = pick[0]
eps = 1 if (h*Bp) % 2 == 1 else -1
rat = []
for T in (mpf('0.08'), mpf('0.04'), mpf('0.02')):
    t = T / (kp**2 * B); tau = mpf(h)/k + 1j*t/(2*pi)
    X = e(mpf(a)/b + A*tau); Q = e(B*tau); Qh = eps * exp(1j*pi*B*tau)
    rat.append(float(log(abs(AL(X, Q, Qh))) + pi**2 / (18 * T)))
print("   case", pick[0][:6], ": log|AL| + pi^2/(18 T) at T = 0.08, 0.04, 0.02:", [round(x, 4) for x in rat])
ok(max(rat) - min(rat) < 0.1, "P327: log|AL_eps| + pi^2/(18 T) stays bounded (|AL| = O(exp(-pi^2/(18 T))), and the exponent is sharp)")

print("D. Theorem 260")
rows = []; allok = True; div_ok = True
for (a, b, A, B, h, k, kp, Bp, alpha) in pick:
    eps = 1 if (h*Bp) % 2 == 1 else -1
    X0 = e(mpf(a)/b + mpf(h*A)/k); Q0 = e(mpf(h*Bp)/kp)
    mp.dps = 60
    R, C0 = laurent(lambda u: Gm(kp, X0 * exp(u), Q0), mpf(1)/(20*kp))
    cc = 3*(mpf(1)/2 - mpf(A)/B)
    _, C0b = laurent(lambda u: exp(cc*u) * Gm(kp, X0 * exp(u), Q0), mpf(1)/(20*kp))
    target = C0 + cc * R
    assert abs(target - C0b) < mpf(10)**-30
    mp.dps = 260
    dist = []; full = []; other = []
    for T in (mpf('0.08'), mpf('0.04'), mpf('0.02')):
        t = T / (kp**2 * B); tau = mpf(h)/k + 1j*t/(2*pi)
        X = e(mpf(a)/b + A*tau); Q = e(B*tau); qB2 = exp(1j*pi*B*tau)
        g = g3(X, Q); Mv = Mf(X, Q, eps*qB2)
        dist.append(abs(g - Mv/2 - target)); full.append(abs(g - Mv - target))
        other.append(abs(g - Mf(X, Q, -eps*qB2)/2 - target))
    good = dist[0]/dist[1] > 1.7 and dist[1]/dist[2] > 1.7
    allok &= good
    div_ok &= full[2] > full[0]
    if kp % 2 == 1: div_ok &= other[2] > 1e-2      # at even k' both signs satisfy Q_{h,0}^{k'} = -1 (see below)
    else: div_ok &= abs(other[2] - dist[2]) < 1e-6 * max(1, dist[2]) or other[2] < 2 * dist[2]
    rows.append(((a, b, A, B, h, k), kp, eps, str(alpha), dist, full, other))
    print("   %s k'=%d eps=%+d alpha=%s  limit %s\n      |g3 - M/2 - limit| at T = 0.08, 0.04, 0.02: %s\n      with M: %s; with the other sign: %s"
          % ((a, b, A, B, h, k), kp, eps, alpha, nstr(target, 10), ', '.join(nstr(v, 3) for v in dist),
             ', '.join(nstr(v, 3) for v in full), ', '.join(nstr(v, 3) for v in other)), flush=True)
ok(allok, "Theorem 260 at %d new boundary cusps: g3 - M/2 -> C_0 + 3(1/2 - A/B) R, the distance halving with t" % len(rows))
ok(div_ok, "controls: g3 - M (whole M) grows as t -> 0; at odd k' the other sign eps does not give the limit, at even k' it gives the same limit (for even k' both signs satisfy Q_{h,0}^{k'} = -1, as Corollary 104 allows)")
print("\n%d of %d checks passed" % (N_OK, N_ALL))
