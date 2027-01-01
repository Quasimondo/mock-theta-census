# Vigneras operator check for Q = 15y^2 - x^2, c1 = (0,1) (y,x), w = (4,15), linear factor B(r,w) = 120y - 30x.
import sympy as sp
y, x = sp.symbols('y x', real=True)
Q = lambda a, b: 15*a**2 - b**2
B = lambda r, s: 30*r[0]*s[0] - 2*r[1]*s[1]
X = (y, x)
# Vigneras: q(X) = Q, Laplacian of q: q = 1/2(u^2 - t^2) with u = sqrt(30) y, t = sqrt(2) x
# d/du = (1/sqrt30) d/dy, d/dt = (1/sqrt2) d/dx  =>  Delta = (1/30) d2/dy2 - (1/2) d2/dx2
Delta = lambda f: sp.diff(f, y, 2)/30 - sp.diff(f, x, 2)/2
E = lambda f: y*sp.diff(f, y) + x*sp.diff(f, x)
def V(f, lam, s):  # s = +1: (E - lam) f - Delta f/(4 pi); s = -1 with -Delta (other sign convention)
    return sp.simplify(E(f) - lam*f - s*Delta(f)/(4*sp.pi))
c = (0, 1); w = (4, 15)
Ef = lambda z: sp.erf(sp.sqrt(sp.pi)*z)   # Zwegers' E(z) = 2 int_0^z e^{-pi u^2} du
u = B(c, X)/sp.sqrt(-Q(*c))
p0 = Ef(u)
for s in (1, -1):
    print("sign", s, ": p0 = E(B(c,X)/sqrt(-Q(c))), lambda=0 residual:", V(p0, 0, s))
s = -1 if V(p0, 0, -1) == 0 else 1
p1 = B(w, X)*p0
print("B(c,w) =", B(c, w), "; p1 = B(w,X) p0, lambda=1 residual:", sp.simplify(V(p1, 1, s)))
k = sp.symbols('k')
p2 = p1 + k*sp.exp(-sp.pi*u**2)
sol = sp.solve(sp.simplify(V(p2, 1, s)/sp.exp(-sp.pi*u**2)), k)
print("p2 = p1 + k exp(-pi u^2): k solving Vigneras with lambda=1:", sol)
if sol:
    print("check residual:", sp.simplify(V(p2.subs(k, sol[0]), 1, s)))
