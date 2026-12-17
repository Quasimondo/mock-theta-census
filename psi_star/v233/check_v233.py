"""Independent check of addendum v233 (Claude Opus, 17 Dec 2026). Own code; nothing from cusps.py.

A. the law of Lemma P306 (a): own q-series, own Mordell integrals (Theorem 17 of [Z], on the turned ray),
   at points of H not used in v233, including one close to the real axis.
B. Lemma P306 (c): |M1|, |M0| on a grid of x down to Im x = 1e-9, and the lower bound of the kernel.
C. Lemma P307: rho built by an own word decomposition; the relations; (c) at every g in SL2(Z) with
   entries in [-9, 9]; that rho(g) depends on g mod 5 (and sign) up to a scalar, at random pairs.
D. Theorem 244 as a statement about the vector, not only the moduli: Psi~(x) is parallel to
   rho(gamma)(1,0)^T up to O(1), i.e. det[Psi~(x), v] stays bounded while |Psi~(x)| grows; at cusps not
   used in v233 (m up to 35), with gamma computed here; and the moduli against the table.
E. Corollary 98: |g A(h/m;1)| against (m/2)^{1/2}|rho(gamma)_11|/((2/sqrt5) s2) for all odd m <= 45
   (v233: m <= 35), with A and |g| from the formulas of v231 (own code); the zeros of A for odd m <= 55.
"""
import random
from fractions import Fraction
from mpmath import mp, mpf, mpc, sqrt, exp, pi, sin, cos, cosh, quad, inf, matrix, fabs, log, nint, arg
mp.dps = 40
N_OK = 0; N_ALL = 0
def ok(cond, msg):
    global N_OK, N_ALL
    N_ALL += 1; N_OK += bool(cond)
    print(("PASS " if cond else "FAIL ") + msg)
def e(s): return exp(2j * pi * s)

# ---------- q-series ----------
def psi1(q, tol):
    s = mpc(0); prod = mpc(1); n = 0
    while True:
        if n: prod *= (1 + q**n)
        term = q**(n*(n+1)//2) * prod
        s += term
        if n > 20 and abs(q)**(n*(n+1)/2) * max(1, abs(prod)) < tol: return s
        n += 1
def psi0(q, tol):
    s = mpc(0); prod = mpc(1); n = 0
    while True:
        if n: prod *= (1 + q**n)
        s += q**((n+1)*(n+2)//2) * prod
        if n > 20 and abs(q)**((n+1)*(n+2)/2) * max(1, abs(prod)) < tol: return s
        n += 1
def phi0(q, tol):   # sum q^{n^2} (-q;q^2)_n
    s = mpc(0); prod = mpc(1); n = 0
    while True:
        if n: prod *= (1 + q**(2*n-1))
        s += q**(n*n) * prod
        if n > 10 and abs(q)**(n*n) * max(1, abs(prod)) < tol: return s
        n += 1
def phi1(q, tol):   # sum q^{(n+1)^2} (-q;q^2)_n
    s = mpc(0); prod = mpc(1); n = 0
    while True:
        if n: prod *= (1 + q**(2*n-1))
        s += q**((n+1)**2) * prod
        if n > 10 and abs(q)**((n+1)**2) * max(1, abs(prod)) < tol: return s
        n += 1
def qpow(x, s): return exp(2j*pi*s*x)          # q^s with q = e(x)
def ppow(y, s): return exp(1j*pi*s*y)          # p^s with p = e^{pi i y}

def Psi(x, tol=mpf(10)**-45):
    q = e(x)
    return [qpow(x, mpf(11)/60) * psi1(q, tol), qpow(x, -mpf(1)/60) * psi0(q, tol)]
def Phi(y, tol=mpf(10)**-45):
    p = ppow(y, 1)
    return [ppow(y, -mpf(1)/120) * phi0(-p, tol), ppow(y, -mpf(49)/120) * phi1(-p, tol)]

def L(r, alpha):
    th = arg(alpha); w = exp(-0.5j * th)
    f = lambda rho: exp(-1.5*alpha*(rho*w)**2) * 2*cosh(3*(r - mpf(1)/2)*alpha*rho*w) / (2*cosh(alpha*rho*w) - 1) * w
    return quad(f, [0, 1/sqrt(abs(alpha)), 4/sqrt(abs(alpha)), inf])
def M(x):
    t = -2j*pi*x
    c = sqrt(60*t/pi)
    return [c * L(mpf(2)/5, 10*t), c * L(mpf(1)/5, 10*t)]

s1, s2 = sin(pi/5), sin(2*pi/5)
Sm = (2/sqrt(5)) * matrix([[s2, s1], [s1, -s2]])
RT = matrix([[e(-mpf(1)/60), 0], [0, e(mpf(11)/60)]])

print("A. the law Psi~(x) = (pi/t)^{1/2} S Phi~(-1/x) - M(x)/2")
for x in [mpc('0.31', '0.07'), mpc('-0.43', '0.21'), mpc('0.123', '0.5'), mpc('0.2857', '0.012'), mpc('-0.05', '0.9')]:
    t = -2j*pi*x; P = Psi(x); F = Phi(-1/x); MM = M(x)
    rhs = [sqrt(pi/t)*(Sm[i,0]*F[0] + Sm[i,1]*F[1]) - MM[i]/2 for i in range(2)]
    d = max(abs(P[i] - rhs[i]) for i in range(2))
    ok(d < mpf(10)**-25, "law at x = %s: defect %.1e (|Psi~| = %.3g)" % (mp.nstr(x, 6), d, max(abs(P[0]), abs(P[1]))))

print("B. Lemma P306 (c)")
cmin = min(abs(2*cosh(mpf(rr)*exp(1j*th)) - 1) * exp(-mpf(rr)*cos(th))
           for rr in [k/20 for k in range(0, 1201)] for th in [-pi/4 + k*pi/80 for k in range(41)])
ok(0.6 < cmin < 0.7, "min of |2cosh Z - 1| e^{-Re Z} on |arg Z| <= pi/4, |Z| <= 60: %.4f" % cmin)
mx = 0
for re in [-0.5, -0.31, -0.2, 0, 0.13, 1/3., 0.4, 0.5]:
    for im in [1, 0.1, 1e-2, 1e-3, 1e-5, 1e-7, 1e-9]:
        MM = M(mpc(re, im)); mx = max(mx, abs(MM[0]), abs(MM[1]))
ok(mx < 2/cmin, "sup of |M1|, |M0| at 56 points down to Im x = 1e-9: %.4f (bound 2/c = %.3f)" % (mx, 2/cmin))

print("C. Lemma P307")
ok(max(abs(x) for x in (Sm*Sm - matrix([[1,0],[0,1]]))) < 1e-35, "S^2 = 1")
X = Sm*RT; X3 = X*X*X
ok(max(abs(X3[i,j] - (1 if i == j else 0)) for i in range(2) for j in range(2)) < 1e-35, "(S rho(T))^3 = 1")
T5 = RT**5
ok(abs(T5[0,1]) + abs(T5[1,0]) < 1e-35 and abs(T5[0,0] - T5[1,1]) < 1e-35 and abs(T5[0,0] - e(-mpf(1)/12)) < 1e-35, "rho(T)^5 = e(-1/12)")
def word(g):
    """g in SL2(Z) as +-T^{k0} S T^{k1} S ... ; returns rho(g) up to sign."""
    a, b, c, d = g; R = matrix([[1,0],[0,1]])
    while c != 0:
        k = a // c                                    # floor(a/c)
        # g = T^k * g', g' = T^{-k} g
        R = R * RT**k if k >= 0 else R * (RT**(-k))**-1
        a, b = a - k*c, b - k*d
        # g' = S * g'', g'' = S^{-1} g' = (c d; -a -b)
        R = R * Sm
        a, b, c, d = c, d, -a, -b
    # now c = 0: +-T^{b*a}
    k = b * a
    R = R * (RT**k if k >= 0 else (RT**(-k))**-1)
    return R
def inv2(g): a, b, c, d = g; return (d, -b, -c, a)
def mul2(g, h): a, b, c, d = g; p, q_, r, s = h; return (a*p + b*r, a*q_ + b*s, c*p + d*r, c*q_ + d*s)
def projeq(A, B):   # A = lambda B
    i, j = max(((i, j) for i in range(2) for j in range(2)), key=lambda ij: abs(B[ij[0], ij[1]]))
    lam = A[i, j] / B[i, j]
    return abs(abs(lam) - 1) < 1e-25 and max(abs(A[k, l] - lam*B[k, l]) for k in range(2) for l in range(2)) < 1e-25
random.seed(5)
def rand_sl2(K):
    while True:
        a, b, c = random.randint(-K, K), random.randint(-K, K), random.randint(-K, K)
        if a and (1 + b*c) % a == 0: return (a, b, c, (1 + b*c)//a)
good = all(projeq(word(mul2(g, h)), word(g)*word(h)) for g, h in [(rand_sl2(30), rand_sl2(30)) for _ in range(40)])
ok(good, "the word map is a homomorphism up to scalars (40 random pairs, entries up to 30)")
cnt = 0; bad = 0
v1, v2 = (2/sqrt(5))*s2, (2/sqrt(5))*s1
for a in range(-9, 10):
    for b in range(-9, 10):
        for c in range(-9, 10):
            if a == 0 or (1 + b*c) % a: continue
            d = (1 + b*c)//a
            if abs(d) > 9: continue
            R = word((a, b, c, d)); cnt += 1
            if c % 5 == 0:
                exp11 = 1 if d % 5 in (1, 4) else 0
                want = (exp11, 1 - exp11)
            else:
                want = (v1, v2) if c % 5 in (1, 4) else (v2, v1)
            got = (abs(R[0,0]), abs(R[1,0]))
            bad += max(abs(got[0] - want[0]), abs(got[1] - want[1]), abs(abs(R[1,1]) - want[0]), abs(abs(R[0,1]) - want[1])) > 1e-25
ok(bad == 0, "Lemma P307 (c) at all %d matrices of SL2(Z) with entries in [-9, 9]" % cnt)
good = 0
for _ in range(40):
    g = rand_sl2(25)   # g' = g T^{5j} (1 0; 5l 1) is congruent to g mod 5
    j, l = random.randint(-3, 3), random.randint(-3, 3)
    gp = mul2(mul2(g, (1, 5*j, 0, 1)), (1, 0, 5*l, 1))
    good += projeq(word(gp), word(g))
ok(good == 40, "rho(g) depends on g mod 5 up to a scalar (40 random g, g' = g T^{5j} (1 0; 5l 1))")

print("D. Theorem 244: the vector")
def gamma_of(h, m):
    for c in range(-4*m, 4*m + 1, 2):
        if (1 - h*c) % m == 0:
            d = (1 - h*c)//m
            return (-h, -d, m, -c)
cases = [(3, 7), (2, 9), (4, 11), (6, 13), (1, 15), (7, 15), (4, 17), (2, 21), (3, 25), (11, 25), (8, 35), (12, 35)]
for h, m in cases:
    G = gamma_of(h, m); R = word(G); v = [R[0, 0], R[1, 0]]
    # table
    if m % 5 == 0: want = (1, 0) if h % 5 in (1, 4) else (0, 1)
    else: want = (v1, v2) if m % 5 in (1, 4) else (v2, v1)
    tab = max(abs(abs(v[0]) - want[0]), abs(abs(v[1]) - want[1])) < 1e-25
    rows = []
    for mt in [mpf('0.06'), mpf('0.03')]:
        t = mt / m**2; x = mpf(h)/m + 1j*t/(2*pi)
        P = Psi(x, tol=mpf(10)**-30)
        Eabs = sqrt(pi/(m*t)) * exp(pi**2/(60*m**2*t))
        det = abs(P[0]*v[1] - P[1]*v[0])
        rows.append((mt, abs(P[0])/Eabs, abs(P[1])/Eabs, det, Eabs))
    (mt1, a1, b1, d1, E1), (mt2, a2, b2, d2, E2) = rows
    par = d1 < 3 and d2 < 3 and E2 > 50
    close = abs(a2 - abs(v[0])) < 3/E2*5 + 0.01 and abs(b2 - abs(v[1])) < 3/E2*5 + 0.01
    ok(tab and par and close, "h/m = %d/%d: |rho(gamma)_11|, |_21| = %.5f, %.5f (table ok: %s); at m^2 t = 0.03 |psi1|/|E| = %.5f, |psi0|/|E| = %.5f; |det[Psi~, v]| = %.3f, %.3f while |E| = %.0f, %.0f"
       % (h, m, abs(v[0]), abs(v[1]), tab, a2, b2, d1, d2, E1, E2))

print("E. Corollary 98 and the zeros of A")
phi = (1 + sqrt(5))/2
worst = 0; zeros = []; n = 0
for m in range(1, 56, 2):
    y = phi**(-mpf(1)/m)
    for h in range(m):
        if m > 1 and Fraction(h, m).denominator != m: continue
        if m == 1 and h != 0: continue
        z = e(Fraction(h, m))
        A = mpc(0); P = mpc(1)
        for r in range(m):
            if r: P *= y*(1 + z**r * y)
            A += z**(r*(r+1)//2) * P
        if abs(A) < mpf(10)**-30: zeros.append((h, m))
        if m <= 45:
            g = sqrt(y)
            for rho in range(1, m + 1):
                g *= abs((1 + z**rho * y)/(1 + z**rho))**(mpf(rho)/m - mpf(1)/2)
            R = word(gamma_of(h, m)); pred = sqrt(mpf(m)/2) * abs(R[0, 0]) / ((2/sqrt(5))*s2)
            worst = max(worst, abs(g*abs(A) - pred)); n += 1
ok(worst < mpf(10)**-25, "|g A(h/m;1)| = (m/2)^{1/2}|rho(gamma)_11|/((2/sqrt5)s2) at all %d fractions with odd m <= 45: largest difference %.1e" % (n, worst))
ok(all(m % 5 == 0 and h % 5 in (2, 3) for h, m in zeros) and
   len(zeros) == sum(1 for m in range(5, 56, 10) for h in range(m) if Fraction(h, m).denominator == m and h % 5 in (2, 3)),
   "A(h/m;1) = 0 (to 1e-30) exactly at 5 | m, h = +-2 mod 5, for odd m <= 55: %d zeros" % len(zeros))
print("\n%d of %d checks passed" % (N_OK, N_ALL))
