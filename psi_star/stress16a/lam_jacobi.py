"""Round 16a, block 2b: the step 'Jacobi' in the proof of Theorem 91 (v89 §3):
lambda_P(e^{2 pi i beta/x}) = x lambda_Q(e^{2 pi i beta}) - beta + 1/2 - x/2 (lambda_P for the base P^2, lambda_Q for Q),
and Theorem 90 (c)'s input of Theorem 91 (c): S_Q(mu) - S_{P^2}(nu)/x^2 = i/(2 pi x) (the law of E_2), at four x, three beta."""
import mpmath as mp
from mpmath import mpc
from k1 import Base
mp.mp.dps = 30
I = mpc(0, 1); PI = mp.pi
w1 = w2 = 0
for x in [mpc("0.3", "-0.6"), mpc("1.0", "-0.15"), mpc("-0.8", "-0.3"), mpc("2.5", "-0.4")]:
    Q = mp.exp(-2 * PI * I * x); P = mp.exp(PI * I / x)
    FQ, FP = Base(Q), Base(P ** 2)
    for beta in [mpc("0.2", "0.1"), mpc("-0.35", "0.27"), mpc("0.61", "-0.13")]:
        lhs = FP.lam(mp.exp(2 * PI * I * beta / x))
        rhs = x * FQ.lam(mp.exp(2 * PI * I * beta)) - beta + mpc(1) / 2 - x / 2
        w1 = max(w1, abs(lhs - rhs))
        mu = mp.exp(2 * PI * I * beta); nu = mp.exp(2 * PI * I * beta / x)
        w2 = max(w2, abs(FQ.S(mu) - FP.S(nu) / x ** 2 - I / (2 * PI * x)))
    print("x = %s: max |lambda law| %.1e, max |E2 law| %.1e" % (mp.nstr(x, 3), w1, w2))
