"""Addendum v114, later remark: two attempts to identify the double sums G'(1), G'(-1), both negative (python-flint).

 1. Parity (after L. Wang, Parity of coefficients of mock theta functions, J. Number Theory 229 (2021)): the coefficients of G'(1) modulo 2
    (G'(1) = G'(-1) mod 2), and G'(1) times eta products (p^d;p^d)^e, d = 1, 3, 5, 7, modulo 2: is any of them sparse?
 2. Linear search: is G'(+-1) in the span of  m * c * g,  m in {1, alpha_+, alpha_-, beta_+, beta_-} (v113),  c in {1, 1-p},
    g in {1} and the seven third order mock theta functions f, phi, psi, chi, omega, nu, rho at p, -p, p^2 ?  (220 series, to p^520, rank modulo a prime)
    with a positive control: G(1) - G'(1), which is in the span by Lemma P95.

python3 tried.py        (seconds)
"""
import time
from flint import fmpz_series, nmod_poly, nmod_mat, ctx
N = 520
ctx.cap = N
p = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
def P(e, c=1): return c*p**e if 0 <= e < N else zero
def geo(e): return one/(one - p**e) if e < N else one
inv_s = [one]
for s in range(1, 70): inv_s.append(inv_s[-1]*geo(2*s))
inv_r = [one]
for r in range(1, 40): inv_r.append(inv_r[-1]*geo(2*r + 1))
w = [P(s*(s + 1)//2)*inv_s[s] for s in range(70)]
def invpoch(sg, base, step, n):
    r = one
    for i in range(n):
        if base + step*i < N: r = r/(one + sg*p**(base + step*i))
    return r
def Ft(eps, s): return -(one - p)*sum((P(s*k + k*(k - 1), eps**k)*invpoch(eps, s + 1, 2, k) for k in range(1, 30)), zero)
Gp = {eps: sum((w[s]*Ft(eps, s) for s in range(0, 34)), zero) for eps in (1, -1)}
G1 = zero
for r in range(40):
    for s in range(70):
        e = r*r + r - r*s + s*(s + 1)//2
        if 0 <= e < N: G1 += P(e)*inv_r[r]*inv_s[s]

print("1. parity")
M = 420
b1 = [int(Gp[1][i]) % 2 for i in range(M)]; b2 = [int(Gp[-1][i]) % 2 for i in range(M)]
print("   G'(1) = G'(-1) modulo 2 (first %d coefficients): %s;  odd coefficients: %d of %d" % (M, b1 == b2, sum(b1), M))
print("   first 80 coefficients modulo 2:", "".join(map(str, b1[:80])))
def trunc(f): return nmod_poly([int(f[i]) for i in range(M)], 2) if f.degree() >= M else f
def weight(f): return sum(int(f[i]) for i in range(min(M, f.degree() + 1)))
def eta(d):
    c = [0]*M
    for k in range(-40, 41):
        e = d*k*(3*k - 1)//2
        if 0 <= e < M: c[e] ^= 1
    return nmod_poly(c, 2)
def inv2(a):                       # over GF(2): r <- r^2 a doubles the precision
    r = nmod_poly([1], 2); n = 1
    while n < M:
        n *= 2; r = trunc(trunc(r*r)*a)
    return r
g2 = nmod_poly(b1, 2); pw = {}
for d in (1, 3, 5, 7):
    e = eta(d); ei = inv2(e); pw[d] = {0: nmod_poly([1], 2)}
    for k in range(1, 9): pw[d][k] = trunc(pw[d][k - 1]*e); pw[d][-k] = trunc(pw[d][-k + 1]*ei)
best = []
for e1 in range(-8, 9):
    a1 = trunc(g2*pw[1][e1])
    for e7 in range(-4, 5):
        a7 = trunc(a1*pw[7][e7])
        for e5 in range(-3, 4):
            a5 = trunc(a7*pw[5][e5])
            for e3 in range(-3, 4): best.append((weight(trunc(a5*pw[3][e3])), e1, e3, e5, e7))
best.sort()
print("   G'(1) * (p;p)^e1 (p^3;p^3)^e3 (p^5;p^5)^e5 (p^7;p^7)^e7 modulo 2, |e1| <= 8, |e3|, |e5| <= 3, |e7| <= 4 (%d products):" % len(best))
print("   the five lowest numbers of odd coefficients among the first %d (count, e1, e3, e5, e7): %s;  a random series has about %d" % (M, best[:5], M//2))

print("2. linear search")
def sub(f, sgn=1, power=1):
    c = [0]*N
    for i in range(N):
        if i*power < N: c[i*power] = int(f[i])*(sgn**i)
    return fmpz_series(c, N)
def pochs(sg, base, step, n):
    r = one
    for i in range(n):
        if base + step*i < N: r = r*(one + sg*P(base + step*i))
    return r
L = 40
third = {"f": sum((P(n*n)/pochs(1, 1, 1, n)**2 for n in range(L) if n*n < N), zero),
         "phi": sum((P(n*n)/pochs(1, 2, 2, n) for n in range(L) if n*n < N), zero),
         "psi": sum((P(n*n)/pochs(-1, 1, 2, n) for n in range(1, L) if n*n < N), zero),
         "chi": sum((P(n*n)*pochs(1, 1, 1, n)/pochs(1, 3, 3, n) for n in range(L) if n*n < N), zero),
         "omega": sum((P(2*n*(n + 1))/pochs(-1, 1, 2, n + 1)**2 for n in range(L) if 2*n*(n + 1) < N), zero),
         "nu": sum((P(n*(n + 1))/pochs(1, 1, 2, n + 1) for n in range(L) if n*(n + 1) < N), zero),
         "rho": sum((P(2*n*(n + 1))*pochs(-1, 1, 2, n + 1)/pochs(-1, 3, 6, n + 1) for n in range(L) if 2*n*(n + 1) < N), zero)}
print("   f(q) =", [int(third["f"][i]) for i in range(9)], "...   rho(q) =", [int(third["rho"][i]) for i in range(9)], "...")
mocks = {"1": one}
for name, g in third.items():
    mocks[name + "(p)"] = g; mocks[name + "(-p)"] = sub(g, -1); mocks[name + "(p^2)"] = sub(g, 1, 2)
def qinf(sg, base, step):
    r = one; e = base
    while e < N: r = r*(one + sg*p**e); e += step
    return r
alpha = sum((P(l*l + 2*l)*qinf(1, 1, 2)/qinf(1, 2*l + 1, 2)*inv_s[2*l] for l in range(24)), zero)
beta = sum((P(l*l + 3*l + 1)*qinf(1, 2, 2)/qinf(1, 2*l + 2, 2)*inv_s[2*l + 1] for l in range(24)), zero)
betam = sum(((-1)**j*(P(21*j*j + 11*j + 1) + P(21*j*j + 17*j + 3) + P(21*j*j + 25*j + 7) + P(21*j*j + 31*j + 11)) for j in range(0, 8)), zero)
mults = {"1": one, "alpha+": alpha, "alpha-": sub(alpha, -1), "beta+": beta, "beta-": betam}
cols = [m*fac*g for m in mults.values() for fac in (one, one - p) for g in mocks.values()]
PR = 1000003
def rank_with(extra):
    A = nmod_mat(N, len(cols) + (1 if extra is not None else 0), PR)
    for j, c in enumerate(cols):
        for i in range(N): A[i, j] = int(c[i]) % PR
    if extra is not None:
        for i in range(N): A[i, len(cols)] = int(extra[i]) % PR
    return A.rank()
r0 = rank_with(None)
print("   %d candidate series to p^%d, rank %d modulo %d" % (len(cols), N, r0, PR))
print("   positive control, G(1) - G'(1) in the span:", rank_with(G1 - Gp[1]) == r0)
for eps in (1, -1): print("   G'(%2d) in the span: %s" % (eps, rank_with(Gp[eps]) == r0))
