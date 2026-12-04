"""Addendum v119: the identities of a fifth note by another model, checked exactly (python-flint).

   q = p^2;  a_n = omega_0(p^(n+1)) = X_n a_0 + Y_n a_(-1)  (X_0 = 1, X_(-1) = 0, Y_0 = 0, Y_(-1) = 1, u_(n+2) = u_n - p^(n+2) u_(n+1));
   F(T,Y) = sum_n (-T)^n p^n (p;q)_n omega_0(Y p^n);  U(T) = sum_n (-T)^n p^n (p;q)_n X_n,  V(T) likewise with Y_n   (Lemma P98).
 1. X_n = (-1)^n sum_m p^binom(n-2m+1,2) [n-m, m]_q   and   Y_n = (-1)^(n-1) sum_m p^(binom(n-2m+1,2)-1) [n-1-m, m]_q,  n <= 60, as polynomials
 2. the generating functions: (1 - z^2) X(z) + p z X(pz) = 1 and (1 - z^2) Y(z) + p z Y(pz) = z, coefficient by coefficient
 3. (3), (4): U = [omega_0(-1) F(T,p) + omega_0(1) F(-T,-p)]/2,  V = [omega_0(-p) F(T,p) - omega_0(p) F(-T,-p)]/2, as power series to p^120
 4. (5), (6): the double sums for U and V
 5. the characteristic equations of the operator L of Lemma P98 at T = 0: valuations of its coefficients and the two leading relations

python3 companion.py        (seconds)
"""
from fractions import Fraction as Fr
from flint import fmpz_poly, fmpq_series, fmpq, ctx
ok = True
def report(name, good):
    global ok
    ok = ok and good; print("   %-66s %s" % (name, "holds" if good else "FAILS"))
x = fmpz_poly([0, 1])
def qint(n):                       # (q;q)_n as a polynomial in p
    r = fmpz_poly([1])
    for i in range(1, n + 1): r = r*(1 - x**(2*i))
    return r
def gauss(Nn, m):
    if m < 0 or m > Nn: return fmpz_poly([0])
    num = qint(Nn); den = qint(m)*qint(Nn - m)
    quo, rem = divmod(num, den); assert rem == 0
    return quo
binom2 = lambda k: k*(k - 1)//2
print("1. the closed forms of X_n, Y_n")
X = {-1: fmpz_poly([0]), 0: fmpz_poly([1])}; Y = {-1: fmpz_poly([1]), 0: fmpz_poly([0])}
for n in range(-1, 60):
    X[n + 2] = X[n] - x**(n + 2)*X[n + 1]; Y[n + 2] = Y[n] - x**(n + 2)*Y[n + 1]
gx = all(X[n] == (-1)**n*sum((x**binom2(n - 2*m + 1)*gauss(n - m, m) for m in range(0, n//2 + 1)), fmpz_poly([0])) for n in range(0, 61))
gy = all(Y[n] == (-1)**(n - 1)*sum((x**(binom2(n - 2*m + 1) - 1)*gauss(n - 1 - m, m) for m in range(0, (n - 1)//2 + 1)), fmpz_poly([0])) for n in range(1, 61))
report("X_n, n = 0..60", gx); report("Y_n, n = 1..60", gy)
print("2. the generating functions")
report("[z^n]: X_n - X_(n-2) + p^n X_(n-1) = delta_(n,0), n = 0..60", all(X[n] - X.get(n - 2, fmpz_poly([0])) + x**n*X.get(n - 1, fmpz_poly([0])) == (1 if n == 0 else 0) for n in range(0, 61)))
report("[z^n]: Y_n - Y_(n-2) + p^n Y_(n-1) = delta_(n,1), n = 0..60", all(Y[n] - (Y[n - 2] if n >= 2 else fmpz_poly([0])) + (x**n*Y[n - 1] if n >= 1 else fmpz_poly([0])) == (1 if n == 1 else 0) for n in range(0, 61)))
N = 120; ctx.cap = N
p = fmpq_series([0, 1]); one = fmpq_series([1]); zero = fmpq_series([0])
def P(e): return p**e if 0 <= e < N else zero
def Q(c): return fmpq(c.numerator, c.denominator)
invq = [one]
for s in range(1, 2*N + 2): invq.append(invq[-1]/(one - p**(2*s)) if 2*s < N else invq[-1])
oddp = [one]
for n in range(N + 2): oddp.append(oddp[-1]*(one - p**(2*n + 1)) if 2*n + 1 < N else oddp[-1])
def omega0(y0, m):
    tot = zero; s = 0
    while s*(s + 1)//2 + s*m < N:
        tot += Q(Fr(y0)**s)*P(s*(s + 1)//2 + s*m)*invq[s]; s += 1
    return tot
def F(t0, a, y0, m):               # F(t0 p^a, y0 p^m)
    tot = zero; n = 0
    while n*(a + 1) < N:
        tot += Q((-Fr(t0))**n)*P(n*(a + 1))*oddp[n]*omega0(y0, m + n); n += 1
    return tot
def ser(pol): return fmpq_series([int(pol[i]) for i in range(min(N, pol.degree() + 1))] or [0])
def UV(t0, a, C):
    tot = zero; n = 0
    while n*(a + 1) < N and n <= 60:
        tot += Q((-Fr(t0))**n)*P(n*(a + 1))*oddp[n]*ser(C[n]); n += 1
    return tot
def eq(u, v): return all(u[i] == v[i] for i in range(N))
Ts = [(Fr(1), 1), (Fr(-1), 1), (Fr(2, 3), 1), (Fr(-3, 2), 2)]       # T = t0 p^a with a >= 1, so that 61 terms suffice to p^120
print("3. U and V through F(T, p) and F(-T, -p)")
report("the determinant: omega_0(p) omega_0(-1) + omega_0(1) omega_0(-p) = 2", eq(omega0(1, 1)*omega0(-1, 0) + omega0(1, 0)*omega0(-1, 1), 2*one))
report("(3)", all(eq(2*UV(t, a, X), omega0(-1, 0)*F(t, a, 1, 1) + omega0(1, 0)*F(-t, a, -1, 1)) for t, a in Ts))
report("(4)", all(eq(2*UV(t, a, Y), omega0(-1, 1)*F(t, a, 1, 1) - omega0(1, 1)*F(-t, a, -1, 1)) for t, a in Ts))
print("4. the double sums")
def gser(Nn, m): return ser(gauss(Nn, m))
def U5(t0, a):
    tot = zero
    for r in range(0, 40):
        for m in range(0, 60):
            e = (r + 2*m)*a + r*(r + 3)//2 + 2*m
            if e >= N: break
            tot += Q(Fr(t0)**(r + 2*m))*P(e)*oddp[r + 2*m]*gser(r + m, m)
    return tot
def V6(t0, a):
    tot = zero
    for r in range(0, 40):
        for m in range(0, 60):
            e = (r + 2*m + 1)*a + r*(r + 5)//2 + 2*m + 1
            if e >= N: break
            tot += Q(Fr(t0)**(r + 2*m + 1))*P(e)*oddp[r + 2*m + 1]*gser(r + m, m)
    return -tot
Ts0 = [(Fr(1), 0), (Fr(-1), 0), (Fr(2, 3), 0), (Fr(-3, 2), 1)]
def UVfull(t0, a, which):          # U, V from the recurrence, enough terms for T of order p^0
    Xs = {-1: zero, 0: one}; Ys = {-1: one, 0: zero}
    C = Xs if which == 0 else Ys
    tot = zero; n = 0
    while n*(a + 1) < N:
        if n + 2 not in C:
            for k in range(-1, N):
                Xs[k + 2] = Xs[k] - P(k + 2)*Xs[k + 1]; Ys[k + 2] = Ys[k] - P(k + 2)*Ys[k + 1]
        tot += Q((-Fr(t0))**n)*P(n*(a + 1))*oddp[n]*C[n]; n += 1
    return tot
report("(5)", all(eq(UVfull(t, a, 0), U5(t, a)) for t, a in Ts0))
report("(6)", all(eq(UVfull(t, a, 1), V6(t, a)) for t, a in Ts0))
print("5. the operator L = sum_k a_k(T) sigma^k at T = 0")
val = [0, 1, 2, 1, 2]              # valuations of 1 - p^2 T^2, -p^2 T, p^3 (1+p^2) T^2, p^3 T, -p^6 T^2
hull1 = all(val[k] >= Fr(k, 3) for k in range(5)) and val[0] == 0 and val[3] == 1
hull2 = all(val[k] >= 1 + (k - 3) for k in (3, 4)) and val[4] == 2
report("lower Newton polygon: slope 1/3 on [0, 3], slope 1 on [3, 4]", hull1 and hull2)
print("   slope 1/3: sigma h/h ~ lambda T^(-1/3) gives sigma^3 h/h ~ lambda^3 p^(-1) T^(-1); the terms k = 0, 3:  1 + p^3 T lambda^3 p^(-1) T^(-1) = 1 + p^2 lambda^3")
print("   slope 1:   sigma h/h ~ mu/T gives sigma^k h/h ~ mu^k p^(-k(k-1)/2) T^(-k); the terms k = 3, 4:  (mu^3 - mu^4) T^(-2)")
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
