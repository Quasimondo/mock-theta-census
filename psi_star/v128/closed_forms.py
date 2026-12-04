"""Addendum v128: closed forms for the Laurent polynomials phi_alpha, psi_m of Theorem 113 (Lemma P104), after a note by another model.

  T_1 x = x,  T_1[x^-j (x;q)_{j+1}] = x^-j (1-x) (x q^-j; q)_{2j+1},   T_1 phi_{2j+3} = x^-j (1 + x^{2j+3})/(1 + x);
  T_2[x^-j (qx;q)_j] = x^-j (x q^{1-j}; q)_{2j},                        T_2 psi_m = x^{1-m} (1 - q^m x^{2m})/(1 - q x^2).

Lemma P104:  phi_{2j+3}(x) = x + sum_{r=0}^{j} q^{-(r+1)(j-r)} [j+r+2; 2r+2] x^-r (x;q)_{r+1},
             psi_m(x)      =     sum_{r=0}^{m-1} q^{-r(m-1-r)} [m+r; 2r+1] x^-r (qx;q)_r.

 1. The note's two identities: T_1[x^-j (x;q)_{j+1}] = (1-x)^2 prod_{r=1}^j (y - q^r - q^-r), y = x + 1/x, and
    T_2[x^-j (qx;q)_j] = prod_{r=1}^j (z - q^r - q^{1-r}), z = 1/x + q x  (j <= 10).
 2. The defining equations for the closed forms: T_1 and T_2 applied termwise (j <= 14, m <= 15).
 3. Independently of the note: phi, psi from the definition by solving the linear system (as in v105), against the closed forms (j <= 6, m <= 7).
 4. The note's recurrences (8), (9) and divided differences (3), (6) against the q-binomial coefficients (j <= 8, m <= 9; divided differences j, m <= 5).
 5. The identity behind the proof: [N;K] = q^{N-K} [N-2;K-2] + (1 + q^K) [N-1;K] - q^K [N-2;K]   (N <= 18).
 6. The first cases as printed in docs/blr-components-theorems-v1.md, section 0.2 A.

python3 closed_forms.py      (about seven minutes; sympy)
"""
import sympy as sp
q, x = sp.symbols('q x')
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "ok" if c else "FAILED"
def qp(a, n):
    r = sp.Integer(1)
    for i in range(n): r *= (1 - a*q**i)
    return r
_f = {0: sp.Integer(1)}
def qfac(n):
    if n not in _f: _f[n] = sp.expand(qfac(n - 1)*sum(q**i for i in range(n)))
    return _f[n]
_b = {}
def qbin(a, b):
    if b < 0 or b > a or a < 0: return sp.Integer(0)
    if (a, b) not in _b: _b[a, b] = sp.cancel(qfac(a)/(qfac(b)*qfac(a - b)))
    return _b[a, b]
def zero(e): return sp.simplify(sp.cancel(sp.together(e))) == 0
def A(j, r): return q**(-(r + 1)*(j - r))*qbin(j + r + 2, 2*r + 2)
def B(m, r): return q**(-r*(m - 1 - r))*qbin(m + r, 2*r + 1)
def phi(j): return x + sum(A(j, r)*x**(-r)*qp(x, r + 1) for r in range(j + 1))
def psi(m): return sum(B(m, r)*x**(-r)*qp(q*x, r) for r in range(m))
y = x + 1/x; z = 1/x + q*x

good = True
for j in range(0, 11):
    P = sp.Integer(1); Qz = sp.Integer(1)
    for r in range(1, j + 1):
        P *= (y - q**r - q**(-r)); Qz *= (z - q**r - q**(1 - r))
    good = good and zero(x**(-j)*(1 - x)*qp(x*q**(-j), 2*j + 1) - (1 - x)**2*P) and zero(x**(-j)*qp(x*q**(1 - j), 2*j) - Qz)
print("1. the images under T_1, T_2 as polynomials in y = x + 1/x and z = 1/x + qx, j <= 10: %s" % check(good), flush=True)

good = True
for j in range(-1, 15):
    img = x + sum(A(j, r)*x**(-r)*(1 - x)*qp(x*q**(-r), 2*r + 1) for r in range(j + 1))
    good = good and zero(img*(1 + x) - x**(-j)*(1 + x**(2*j + 3)))
print("2. T_1 phi_{2j+3} = x^-j (1 + x^{2j+3})/(1 + x) for the closed form, j = -1 .. 14: %s" % check(good), flush=True)
good = True
for m in range(1, 16):
    img = sum(B(m, r)*x**(-r)*qp(x*q**(1 - r), 2*r) for r in range(m))
    good = good and zero(img*(1 - q*x**2) - x**(1 - m)*(1 - q**m*x**(2*m)))
print("   T_2 psi_m = x^{1-m} (1 - q^m x^{2m})/(1 - q x^2) for the closed form, m = 1 .. 15: %s" % check(good), flush=True)

def solve_weights(basis, target, lo, hi):
    cs = sp.symbols('c0:%d' % len(basis))
    expr = sp.expand(sum(c*b[1] for c, b in zip(cs, basis)) - target)
    sol = sp.solve([sp.Eq(expr.coeff(x, e), 0) for e in range(lo, hi + 1)], cs, dict=True)[0]
    return sp.expand(sum(sol.get(c, 0)*b[0] for c, b in zip(cs, basis)))
J = 6
b1 = [(x, x)] + [(sp.expand(x**(-j)*qp(x, j + 1)), sp.expand(x**(-j)*(1 - x)*qp(x*q**(-j), 2*j + 1))) for j in range(J + 1)]
good = True
for j in range(-1, J + 1):
    w = solve_weights(b1, sp.expand(sp.cancel(x**(-j)*(1 + x**(2*j + 3))/(1 + x))), -J - 2, J + 4)
    good = good and zero(w - phi(j))
print("3. phi_{2j+3} from the linear system of the definition against the closed form, j = -1 .. %d: %s" % (J, check(good)), flush=True)
b2 = [(sp.expand(x**(-j)*qp(q*x, j)), sp.expand(x**(-j)*qp(x*q**(1 - j), 2*j))) for j in range(J + 2)]
good = True
for m in range(1, J + 2):
    w = solve_weights(b2, sp.expand(x**(-(m - 1))*sum(q**i*x**(2*i) for i in range(m))), -J - 3, 2*J + 4)
    good = good and zero(w - psi(m))
print("   psi_m from the linear system against the closed form, m = 1 .. %d: %s" % (J + 1, check(good)), flush=True)

good = True
for j in range(0, 9):
    for r in range(0, j + 1):
        rhs = (1 if r == 0 else 0) + (A(j - 1, r - 1) if r >= 1 else 0) + (q**(r + 1) + q**(-r - 1))*A(j - 1, r) - A(j - 2, r)
        good = good and zero(A(j, r) - rhs)
for m in range(1, 10):
    for r in range(0, m):
        if m == 1: continue
        rhs = (B(m - 1, r - 1) if r >= 1 else 0) + (q**(r + 1) + q**(-r))*B(m - 1, r) - q*B(m - 2, r)
        good = good and zero(B(m, r) - rhs)
print("4. the recurrences (8), (9) of the note for the q-binomial coefficients, j <= 8, m <= 9: %s" % check(good), flush=True)
def C(n, yy):      # C_n(y) = x^-n (1 + x^(2n+1))/(1 + x)
    a, b = sp.Integer(1), yy - 1
    if n == 0: return a
    for _ in range(n - 1): a, b = b, sp.expand(yy*b - a)
    return b
def Dm(m, zz):
    a, b = sp.Integer(0), sp.Integer(1)
    for _ in range(m - 1): a, b = b, sp.expand(zz*b - q*a)
    return b if m >= 1 else a
good = True
Y = sp.symbols('Y')
for j in range(0, 6):
    R = sp.cancel((C(j + 1, Y) - 1)/(Y - 2))
    for r in range(0, j + 1):
        s = [q**i + q**(-i) for i in range(1, r + 2)]
        dd = sum(R.subs(Y, s[i])/sp.prod([s[i] - s[k] for k in range(r + 1) if k != i]) for i in range(r + 1))
        good = good and zero(dd - A(j, r))
for m in range(1, 6):
    Dp = Dm(m, Y)
    for r in range(0, m):
        t = [q**i + q**(1 - i) for i in range(1, r + 2)]
        dd = sum(Dp.subs(Y, t[i])/sp.prod([t[i] - t[k] for k in range(r + 1) if k != i]) for i in range(r + 1))
        good = good and zero(dd - B(m, r))
print("   the divided differences (3), (6) of the note equal the q-binomial coefficients, j, m <= 5: %s" % check(good), flush=True)

good = True
for N in range(0, 19):
    for K in range(0, N + 3):
        good = good and zero(qbin(N, K) - q**(N - K)*qbin(N - 2, K - 2) - (1 + q**K)*qbin(N - 1, K) + q**K*qbin(N - 2, K)) if not (N < 2 and K <= 2) else good
print("5. [N;K] = q^(N-K) [N-2;K-2] + (1 + q^K) [N-1;K] - q^K [N-2;K], 2 <= N <= 18: %s" % check(good), flush=True)

ex = [(zero(phi(-1) - x), "phi_1 = x"), (zero(phi(0) - 1), "phi_3 = 1"), (zero(phi(1) - (1/x + (1 - x)/q)), "phi_5 = 1/x + (1 - x)/q"),
      (zero(phi(2) - (x**-2 + (1/q + q**-2)/x - 1/q - x/q**2)), "phi_7"), (zero(psi(1) - 1), "psi_1 = 1"),
      (zero(psi(2) - (1 + 1/x)), "psi_2 = 1 + 1/x"), (zero(psi(3) - (x**-2 + (1 + 1/q)/x)), "psi_3 = x^-2 + (1 + 1/q)/x")]
print("6. the first cases of section 0.2 A: " + ", ".join("%s: %s" % (nm, check(v)) for v, nm in ex))
print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
