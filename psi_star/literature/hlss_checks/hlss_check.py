"""Checks of Han-Li-Sauzin-Sun, Resurgence and partial theta series, arXiv:2112.15223v3.
Theta(tau; nu, f, M) = sum_{n>=1} n^nu f(n) e^{i pi n^2 tau / M}.
"""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, bernpoly, factorial, fsum, nstr, sin, matrix
mp.dps = 40
I = mpc(0, 1)

def L_neg(m, g, N):
    # L(-m, g) for N-periodic g: -(N^m/(m+1)) sum_{l=1}^N g(l) B_{m+1}(l/N)
    return -(mpf(N)**m/(m+1))*fsum(g(l)*bernpoly(m+1, mpf(l)/N) for l in range(1, N+1))

def Theta(tau, nu, f, M, nmax=4000):
    return fsum(mpf(n)**nu*f(n)*exp(I*pi*n*n*tau/M) for n in range(1, nmax))

def chi_m8(n):
    return {1: 1, 3: 1, 5: -1, 7: -1}.get(n % 8, 0)

def U(f, M):
    return lambda n: fsum(f(l)*exp(-2*pi*I*l*n/M) for l in range(M))/sqrt(M)

print("0. Part V: eps_n = (+,+,-,-) period 4 equals chi_{-8}(2n+1):",
      all([1, 1, -1, -1][n % 4] == chi_m8(2*n+1) for n in range(200)))

M = 8; f = chi_m8
fh = U(f, M)
J = fh(1)/f(1)
print("   U_8 chi_{-8} = J chi_{-8}, J =", nstr(J, 15),
      " eigenvector:", max(abs(fh(n) - J*f(n)) for n in range(8)) < mpf(10)**-30)

# 1. (3.10): Theta(it) ~ sum L(-2p,f)/p! (pi i/M)^p (it)^p (f odd, nu=0: Theta^- = 0, <f> = 0)
t = mpf('0.01')
val = Theta(I*t, 0, f, M)
terms = [L_neg(2*p, f, M)/factorial(p)*(pi*I/M)**p*(I*t)**p for p in range(0, 60)]
absmin = min(range(60), key=lambda p: abs(terms[p]))
s = fsum(terms[:absmin])
print("1. (3.10) at tau=0.01i: Theta =", nstr(val, 20), " optimal truncation (", absmin, "terms) =", nstr(s, 20),
      " diff", nstr(abs(val-s), 3), " e^{-pi/(8t)} =", nstr(exp(-pi/(M*t)), 3))

# 2. (3.19): Theta(alpha + i t) -> L(0, f_{alpha/M}) if <f_{alpha/M}> = 0
def f_beta(beta):
    return lambda n: f(n)*exp(I*pi*n*n*beta)
for (a, b) in [(1, 1), (1, 3), (2, 5), (-1, 7)]:
    alpha = mpf(a)/b
    Nb = 16*b  # a period of f_{alpha/M}
    g = f_beta(alpha/M)
    mean = fsum(g(l) for l in range(Nb))/Nb
    lim = L_neg(0, g, Nb)
    th = Theta(alpha + I*mpf('1e-4'), 0, f, M, nmax=3000)
    print("2. (3.19) alpha=%d/%d: mean %s, L(0,f_a) = %s, Theta(alpha+1e-4 i) = %s" % (a, b, nstr(abs(mean), 3), nstr(lim, 12), nstr(th, 12)))

# 3. Corollary 5 (5.18), f odd, upper sign: Theta^nt(1/k) = -i e^{-i pi/4} k^{1/2} J Theta^nt(-k) + G_+(1/k)
#    with G_+(1/k) ~ sum (s)^p L(-2p,f)/p! (pi i/M)^p k^{-p}; printed s = (-/+1) -> -1 for the upper sign
for k in [40, 41, 60]:
    lhs = L_neg(0, f_beta(mpf(1)/(M*k)), 16*k)
    rhs0 = -I*exp(-I*pi/4)*sqrt(k)*J*L_neg(0, f_beta(mpf(-k)/M), 16)
    out = {}
    for sgn in (+1, -1):
        tt = [sgn**p*L_neg(2*p, f, M)/factorial(p)*(pi*I/M)**p/mpf(k)**p for p in range(0, 40)]
        pm = min(range(40), key=lambda p: abs(tt[p]))
        out[sgn] = abs(lhs - rhs0 - fsum(tt[:pm]))
    print("3. (5.18) k=%d: |LHS-RHS| with (+1)^p: %s ; with (-1)^p (as printed): %s" % (k, nstr(out[1], 3), nstr(out[-1], 3)))
# same for the lower sign, alpha = -1/k: printed (+1)^p
for k in [40, 60]:
    lhs = L_neg(0, f_beta(mpf(-1)/(M*k)), 16*k)
    rhs0 = -I*exp(I*pi/4)*sqrt(k)*J*L_neg(0, f_beta(mpf(k)/M), 16)
    out = {}
    for sgn in (+1, -1):
        tt = [sgn**p*L_neg(2*p, f, M)/factorial(p)*(pi*I/M)**p/mpf(k)**p for p in range(0, 40)]
        pm = min(range(40), key=lambda p: abs(tt[p]))
        out[sgn] = abs(lhs - rhs0 - fsum(tt[:pm]))
    print("   (5.18) alpha=-1/%d: |LHS-RHS| with (+1)^p (as printed): %s ; with (-1)^p: %s" % (k, nstr(out[1], 3), nstr(out[-1], 3)))

# 4. (5.20) with Part III's chi_A = f_+ (LZ chi_+), chi_B = chi_- : U_60 (chi_A, chi_B)
def chiA(n):
    r = n % 60
    return 1 if r in (1, 11, 19, 29) else (-1 if r in (31, 41, 49, 59) else 0)
def chiB(n):
    r = n % 60
    return 1 if r in (7, 13, 17, 23) else (-1 if r in (37, 43, 47, 53) else 0)
s1 = sqrt((5 - sqrt(5))/10); s2 = sqrt((5 + sqrt(5))/10)
print("   s1 = 2/sqrt5 sin(pi/5):", abs(s1 - 2/sqrt(5)*sin(pi/5)) < 1e-30, " s2 = 2/sqrt5 sin(2pi/5):", abs(s2 - 2/sqrt(5)*sin(2*pi/5)) < 1e-30)
UA, UB = U(chiA, 60), U(chiB, 60)
for name, Uf in (("U chi_A", UA), ("U chi_B", UB)):
    # solve Uf = a chiA + b chiB on residues 1, 7
    a = Uf(1); b = Uf(7)
    res = max(abs(Uf(n) - a*chiA(n) - b*chiB(n)) for n in range(60))
    print("4. %s = (%s) chi_A + (%s) chi_B, residual %s" % (name, nstr(a, 12), nstr(b, 12), nstr(res, 3)))
print("   -i s1 =", nstr(-I*s1, 12), " -i s2 =", nstr(-I*s2, 12))

# 2b. (3.19) convergence: the difference should shrink as t -> 0
mp.dps = 25
for (a, b) in [(2, 5), (-1, 7)]:
    alpha = mpf(a)/b; Nb = 16*b; g = f_beta(alpha/M); lim = L_neg(0, g, Nb)
    for t, nm in [(mpf('1e-3'), 1500), (mpf('1e-4'), 3000), (mpf('1e-5'), 9000)]:
        print("2b. alpha=%d/%d t=%s |Theta - L(0,f_a)| = %s" % (a, b, nstr(t, 2), nstr(abs(Theta(alpha + I*t, 0, f, M, nmax=nm) - lim), 3)))

# 5. Part V's theta series: eps' = (+,-,-,+) equals chi_8(2n+1); chi_8 even, eigenvalue of U_8
def chi_8(n):
    return {1: 1, 3: -1, 5: -1, 7: 1}.get(n % 8, 0)
print("5. eps' = chi_8(2n+1):", all([1, -1, -1, 1][n % 4] == chi_8(2*n+1) for n in range(200)))
g8 = U(chi_8, 8)
print("   U_8 chi_8 = (%s) chi_8, residual %s" % (nstr(g8(1), 12), nstr(max(abs(g8(n) - g8(1)*chi_8(n)) for n in range(8)), 3)))
