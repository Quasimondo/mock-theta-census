"""Addendum v35, the elementary identity in the proof of Theorem 27 (exact, sympy).
   delta_y(Q) conj delta_y(Q') / (2 k(Q) conj k(Q')) = 1/(1 - q/y),   Q' = rho S~ Q.
   All factors are  (constant) x (Phi_b value) x exp(pi i E)  with E a polynomial in a, c0 with coefficients rational in x:
     delta_y = nu c e^(-pi i a1^2/(2x)):   E1 = -a + c0^2/x - 2 a c0/x - x/4 - x/12 - 1/(12x) - (a - c0)^2/(2x),   constant  i 2^(-1/2) e^(-i pi/4)/b
     1/k = -2 wt p^(1/2) zt1:              Ek = 2 c0/x - 1/(2x) + (a - c0)/x
   conj g(rho P') = (conj constant) exp(-pi i E(-A', -C', -X')) for P' = (A', C', X') = S~ Q, because E has real coefficients.
   The constants multiply to 1 (see the addendum); the two Phi_b values give 1/(1 - y/q).  So the claim is
     E(a, c0, x) - E(-A', -C', -X') = 2 c0 + (an even integer),     E = E1 + Ek,      because e^(2 pi i c0) = -y/q."""
from sympy import symbols, Rational, simplify, expand, together
a, c0, x = symbols("a c0 x")
def E(a, c0, x):
    E1 = -a + c0**2/x - 2*a*c0/x - x/4 - x/12 - 1/(12*x) - (a - c0)**2/(2*x)
    Ek = 2*c0/x - 1/(2*x) + (a - c0)/x
    return E1 + Ek
h = Rational(1, 2)
A, C, X = (a - h)/x + h, (c0 + h)/x - h, -1/x
d = simplify(together(expand(E(a, c0, x) - E(-A, -C, -X))))
print("E(a, c0, x) - E(-A', -C', -X') =", d)
print("minus 2 c0:", simplify(d - 2*c0))
