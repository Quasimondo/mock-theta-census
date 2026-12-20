"""Independent check of the comparison with the literature after Theorem C of the g_3 paper (Claude Opus, 20 Dec 2026):
the paragraphs on Folsom-Metacarpa, Lovejoy, Folsom-Ki-Vu-Yang and Zagier, and of fm.py. Own code from the text of the
paper (front.md); nothing from fm.py. mpmath, 40 digits; every primitive m-th root of unity, m <= 12.

 1. The fourth expression -1/x - x^(-m-2)(1-x)/(1-x^m-x^(-m)) sum_{n<m} x^(n+1)(x/q;1/q)_n equals G_m (random x).
 2. Lovejoy's identity as printed in the paper: sum_{n<m}(b;q)_n z^n = b^(m-1) sum_{n<m}(b;q)_n(q/z;q)_n (z/b)^n q^(-n^2-n).
 3. Its case q -> 1/q, b = x/q, z = x, AS THE IDENTITY ITSELF (not only its consequence): x times the right side is
    x^m/(1-x) sum_{j=1}^m (q/x;q)_{j-1}(x;q)_j q^j, the sum of the first expression.
 4. Its case q -> 1/q, b = z = 1/x: the right side is x^(1-m) sum_{n<m} q^n (x;q)_n (q/x;q)_n (the sum of the third
    expression), and the left side sum (1/x;1/q)_n x^(-n) is the sum of (3.2) of Folsom-Metacarpa at q/x in place of x,
    i.e. G_m = q^(-1) x^(1-m)/(1-x^m-x^(-m)) sum (x/q;1/q)_n (x/q)^n, used with G_m(q/x) = G_m(x).
 5. Zagier's identity (1-x) sum x^n (xq;q)_n = sum (-1)^n x^(3n) q^(n(3n+1)/2)(1 - x^2 q^(2n+1)) for |q|, |x| < 1.
 6. At a root of unity rho: block ratios x^m(1-x^m) (left) and -x^(3m) (right), exactly; hence the closed form of
    sum_{n<m} x^(n+1)(x rho;rho)_n, and inserted into the fourth expression: -1/x + P/(x(1 + x^(3m))) = G_m.
 7. The wording 'hence it holds for |x| < 1 at every root of unity': the left side, summed at a root of unity,
    diverges at some |x| < 1 (its block ratio x^m(1-x^m) has modulus > 1 there); the identity holds where both sides
    converge, near x = 0, and then as an identity of rational functions.
"""
import random, time
from math import gcd
from mpmath import mp, mpc, mpf, exp, pi, nstr

mp.dps = 40
random.seed(20261220)
T0 = time.time()
N_OK = N_ALL = 0
def ok(c, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(c); print(("PASS " if c else "FAIL ") + msg, flush=True)
def poch(a, q, n):
    p = mpc(1)
    for i in range(n): p *= 1 - a*q**i
    return p
def roots(m): return [exp(2j*pi*h/m) for h in range(1, m + 1) if gcd(h, m) == 1]
def rnd(r=1.3): return mpc(random.uniform(-r, r), random.uniform(-r, r))
def G(x, q, m): return sum((-1)**j*x**(3*j - 2)*q**(-(3*j + 1)*j//2)*(q**j + x) for j in range(1, m + 1))/(1 + x**(3*m))
def lov(b, z, q, m):
    L = sum(poch(b, q, n)*z**n for n in range(m))
    R = b**(m - 1)*sum(poch(b, q, n)*poch(q/z, q, n)*(z/b)**n*q**(-n*n - n) for n in range(m))
    return L, R
w = [mpf(0)]*8; npts = 0
for m in range(1, 13):
    for q in roots(m):
        r = 1/q
        for _ in range(3):
            x = rnd(); npts += 1
            kz = sum(x**(n + 1)*poch(x/q, r, n) for n in range(m))
            g = G(x, q, m); sc = max(1, abs(g))
            w[1] = max(w[1], abs(-1/x - x**(-m - 2)*(1 - x)/(1 - x**m - x**(-m))*kz - g)/sc)
            b, z = rnd(), rnd(); L, R = lov(b, z, q, m); w[2] = max(w[2], abs(L - R)/max(1, abs(L)))
            L, R = lov(x/q, x, r, m)
            S1 = sum(poch(q/x, q, j - 1)*poch(x, q, j)*q**j for j in range(1, m + 1))
            w[3] = max(w[3], abs(L - R)/max(1, abs(L)), abs(x*L - kz)/max(1, abs(kz)), abs(x*R - x**m/(1 - x)*S1)/max(1, abs(S1)))
            L, R = lov(1/x, 1/x, r, m)
            S3 = sum(q**n*poch(x, q, n)*poch(q/x, q, n) for n in range(m))
            g32 = 1/q*(q/x)**(1 - m)/(1 - (q/x)**m - (q/x)**(-m))*sum(poch((q/x)/q, r, n)*((q/x)/q)**n for n in range(m))
            w[4] = max(w[4], abs(R - x**(1 - m)*S3)/max(1, abs(R)), abs(g32 - g)/sc, abs(G(q/x, q, m) - g)/sc)
            # 6: the closed form at the root of unity rho = 1/q, and G_m from it
            P = sum((-1)**n*x**(3*n)*r**(n*(3*n + 1)//2)*(1 - x*x*r**(2*n + 1)) for n in range(m))
            # block ratios, exactly: (x rho; rho)_{n+m} = (1 - x^m)(x rho; rho)_n, and term(n+m)/term(n) = -x^(3m) on the right
            n0 = random.randrange(m)
            lr = x**m*poch(x*r, r, n0 + m)/poch(x*r, r, n0)
            tR = lambda n: (-1)**n*x**(3*n)*r**(n*(3*n + 1)//2)*(1 - x*x*r**(2*n + 1))
            w[6] = max(w[6], abs(lr - x**m*(1 - x**m)), abs(tR(n0 + m)/tR(n0) + x**(3*m)),
                       abs(kz - x*(1 - x**m + x**(2*m))/((1 - x)*(1 + x**(3*m)))*P)/max(1, abs(kz)),
                       abs(-1/x + P/(x*(1 + x**(3*m))) - g)/sc)
ok(w[1] < 1e-30, "1. the fourth expression (Folsom-Metacarpa, Prop. 3.1) = G_m, %d points (max rel err %s)" % (npts, nstr(w[1], 3)))
ok(w[2] < 1e-30, "2. Lovejoy's identity as printed, random b, z (max rel err %s)" % nstr(w[2], 3))
ok(w[3] < 1e-30, "3. q -> 1/q, b = x/q, z = x: the identity itself, and it is 'fourth sum = x^m/(1-x) first sum' (max err %s)" % nstr(w[3], 3))
ok(w[4] < 1e-30, "4. q -> 1/q, b = z = 1/x: right side = x^(1-m) (third sum); left side = (3.2) of FM at q/x; G_m(q/x) = G_m(x) (max err %s)" % nstr(w[4], 3))
w5 = mpf(0)
for _ in range(12):
    q = rnd(0.5); x = rnd(0.6)
    L = (1 - x)*sum(x**n*poch(x*q, q, n) for n in range(300))
    R = sum((-1)**n*x**(3*n)*q**(n*(3*n + 1)//2)*(1 - x*x*q**(2*n + 1)) for n in range(60))
    w5 = max(w5, abs(L - R))
ok(w5 < 1e-30, "5. Zagier's identity as printed, |q|, |x| < 1, 12 random points (max err %s)" % nstr(w5, 3))
ok(w[6] < 1e-30, "6. block ratios x^m(1-x^m) and -x^(3m) exactly, the closed form of the truncated sum, and -1/x + P/(x(1+x^(3m))) = G_m (max err %s)" % nstr(w[6], 3))
# 7: |x| < 1 with |x^m (1 - x^m)| > 1
bad = []
for m in (1, 2, 3, 6, 12):
    x = mpf('0.8')**(mpf(1)/m)*exp(1j*pi/m)  # |x| = 0.8^(1/m) < 1, x^m = -0.8
    bad.append((m, abs(x**m*(1 - x**m))))
ok(all(v > 1 for (m, v) in bad), "7. at x^m = -0.8 (|x| < 1): |x^m (1 - x^m)| = %s > 1 (m = 1, 2, 3, 6, 12), so the left side diverges there; "
   "'for |x| < 1' should read 'for small |x|'" % ", ".join(nstr(v, 4) for (m, v) in bad))
print("\n%d of %d checks passed in %.1f s" % (N_OK, N_ALL, time.time() - T0))
