"""Addendum v92, section 5: the cone of P and two attempts with Bailey pairs.

  1  Lemma P69: the two reflections R1, R2 preserve the lattice coset, the sign and the exponent of the
     summand of P (all points of a box); the points on the two boundary lines are their fixed points.
  2  Bailey pairs relative to a = 1 that would give Observation M8 in one step:
     (a) the inverse of beta_m = Phi_{m-1}/(Q)_m^2 (Theorem 95 (ii));
     (b) the beta of the alpha read off from the cone sum.
     Neither is of a simple form (printed for m <= 4).
  3  The diagonals b - a = d of the double sum: the Bailey pair relative to a general a with
     beta_n = q^n/(aq;q)_{2n} (Slater's pairs at a = 1, q), inverted symbolically for n <= 4.
  4  Sharp tails of the theta series of the diagonal against the tails of its q-hypergeometric series.

Run: python3 structure.py      (sympy; about 20 seconds)
"""
import sympy as sp

print("1  Lemma P69")
def R1(n, nu): return (-4*n - 3*nu - 2, 5*n + 4*nu + 2)
def R2(n, nu): return (-4*n + 3*nu - 1, -5*n + 4*nu - 1)
def ex(n, nu): return (3*nu*nu + nu)//2 - (5*n*n + 3*n)//2
ok = True; fix1 = fix2 = 0; bnd = 0
for n in range(-60, 61):
    for nu in range(-60, 61):
        X, Y = 10*n + 3, 6*nu + 1
        for R, line in ((R1, X == -Y), (R2, X == Y)):
            m, mu = R(n, nu)
            ok &= (ex(m, mu) == ex(n, nu)) and ((m + mu - n - nu) % 2 == 0) and (R(m, mu) == (n, nu))
            ok &= ((10*m + 3, 6*mu + 1) == ((-4*X - 5*Y, 3*X + 4*Y) if R is R1 else (-4*X + 5*Y, -3*X + 4*Y)))
            ok &= (((m, mu) == (n, nu)) == line)
            # the sign of Y, and the property |X| < |Y|, are preserved
            Xm, Ym = 10*m + 3, 6*mu + 1
            if abs(X) < abs(Y): ok &= (abs(Xm) > abs(Ym)) or (Ym*Y > 0)
        if abs(X) == abs(Y): bnd += 1
        fix1 += (X == -Y); fix2 += (X == Y)
print("  involutions, exponent, sign, action on (X, Y), fixed points = boundary lines:", ok)
print("  boundary points in the box: %d (X = -Y: %d, X = Y: %d)" % (bnd, fix1, fix2))
# the reflected chamber is disjoint from the chamber: R maps {|X|<|Y|} to {|X|>|Y|, same sign of Y}... check
cnt = 0; good = True
for n in range(-30, 31):
    for nu in range(-30, 31):
        X, Y = 10*n + 3, 6*nu + 1
        if abs(X) < abs(Y):
            for R in (R1, R2):
                m, mu = R(n, nu); Xm, Ym = 10*m + 3, 6*mu + 1
                good &= (abs(Xm) > abs(Ym)) and (3*Xm*Xm - 5*Ym*Ym == 3*X*X - 5*Y*Y)
                cnt += 1
print("  images of the open chamber lie outside it (%d points):" % cnt, good)
print("  determinant of the boundary lines: negative cone |det((5,-3),(5,3))| = %d, positive cone |det((1,-1),(1,1))| = %d"
      % (abs(5*3 + 3*5), abs(1*1 + 1*1)))

print("2  Bailey pairs relative to a = 1")
Q = sp.symbols('Q')
def poch(n):
    r = sp.Integer(1)
    for k in range(1, n+1): r *= (1 - Q**k)
    return r
def beta_a(m):
    return sum(Q**(-n*n-n)*poch(n) for n in range(m))/poch(m)**2
def alpha_from(beta, n):
    if n == 0: return beta(0)
    s = 0
    for j in range(n+1):
        s += poch(n+j-1)*(-1)**(n-j)*Q**((n-j)*(n-j-1)//2)*beta(j)/poch(n-j)
    return sp.expand(sp.cancel((1 - Q**(2*n))*s))
print(" (a) alpha_n for beta_m = Phi_{m-1}/(Q)_m^2:")
for n in range(0, 5):
    print("    n = %d: %s" % (n, alpha_from(beta_a, n)))
def S2(nu):
    s = 0; Y = abs(6*nu + 1)
    for n in range(-abs(nu) - 2, abs(nu) + 3):
        X = abs(10*n + 3)
        if X <= Y: s += (2 if X < Y else 1)*(-1)**(n % 2)*Q**(-(5*n*n + 3*n)//2)
    return s
def al_b(r):
    if r == 0: return -S2(0)
    return -(-1)**(r % 2)*(Q**(r*(r+1)//2)*S2(r) + Q**(r*(r-1)//2)*S2(-r))
print(" (b) beta_m for alpha_r = -(-1)^r [Q^{r(r+1)/2} 2S_r + Q^{r(r-1)/2} 2S_{-r}] (sum_r Q^{r^2} alpha_r = -2P):")
for m in range(0, 5):
    b = sum(al_b(r)/(poch(m-r)*poch(m+r)) for r in range(m+1))
    num, den = sp.fraction(sp.cancel(b*poch(2*m)))
    print("    m = %d: beta_m (Q)_{2m} = (%s)/(%s)" % (m, sp.expand(num), sp.factor(den)))

print("3  the pair with beta_n = q^n/(aq;q)_{2n} relative to a general a")
q, a = sp.symbols('q a')
def pch(x, n):
    r = sp.Integer(1)
    for k in range(n): r *= (1 - x*q**k)
    return r
def alpha_gen(n):
    if n == 0: return sp.Integer(1)
    s = 0
    for j in range(n+1):
        s += pch(a*q, n+j-1)*(-1)**(n-j)*q**((n-j)*(n-j-1)//2)*(q**j/pch(a*q, 2*j))/pch(q, n-j)
    return sp.factor(sp.cancel((1 - a*q**(2*n))*s))
for n in range(1, 5):
    al = alpha_gen(n)
    print("    n = %d: general a: %s" % (n, al))
    print("           a = 1: %s ;  a = q: %s" % (sp.factor(al.subs(a, 1)), sp.factor(sp.cancel(al.subs(a, q)))))

print("4  D = sum_{i>=1} Q^{i^2} (Q^{2i})_inf = sum_U chi(U) Q^{(U^2+11)/60}; for k >= 1:")
print("   Delta_k = (terms |U| < 8k, half weight at |U| = 8k) - (terms i <= k); nonzero coefficients up to Q^40")
ORD = 60
def tail_prod(n):
    c = [1] + [0]*(ORD-1)
    for k in range(n, ORD):
        for i in range(ORD-1, k-1, -1): c[i] -= c[i-k]
    return c
def chi(U):
    r = U % 30
    return 1 if r == 7 else (-1 if r == 13 else 0)
theta = {U: ((U*U + 11)//60, chi(U)) for U in range(-200, 201) if chi(U)}
T = [0]*ORD
for U, (e, c) in theta.items():
    if e < ORD: T[e] += c
S = [0]*ORD; parts = []
for i in range(1, 8):
    t = tail_prod(2*i); p = [0]*ORD
    for j in range(ORD - i*i): p[i*i + j] = t[j]
    parts.append(p); S = [x + y for x, y in zip(S, p)]
print("   the two forms of D agree to Q^%d:" % (ORD - 1), S == T)
for k in range(1, 4):
    sharp = [0]*ORD
    for U, (e, c) in theta.items():
        if e < ORD:
            if abs(U) < 8*k: sharp[e] += 2*c
            elif abs(U) == 8*k: sharp[e] += c
    sl = [0]*ORD
    for p in parts[:k]: sl = [x + y for x, y in zip(sl, p)]
    D = [x - 2*y for x, y in zip(sharp, sl)]
    print("   k = %d: 2 Delta_k = %s" % (k, {i: D[i] for i in range(41) if D[i]}))
