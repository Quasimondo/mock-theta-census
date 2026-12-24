"""L13: the constants of v97 Lemma P75 and v98 Lemma P77 from Lewis-Zagier's integral after (1.17) (p. 205, page image):
f(z) - z^{-2s} f(-1/z) = (sin pi s/(2 pi^{s+2})) Int_{Re rho = C} [Gamma((rho+1)/2) Gamma((2s-rho+1)/2) L0*(rho-s+1/2)
                                  - i pi Gamma(rho/2) Gamma((2s-rho)/2) L1*(rho-s+1/2)] z^{-rho} d rho,  0 < C < 2 Re s.
At s = 1/2 with test functions L0*, L1* (entire, mild growth) the integral is computed numerically and compared with
Sum_k C_k z^k, C_k from Lemma P77 (i) (k = 0 is P75's 2 L1*(0)); then the gamma identities behind (ii), (iii)."""
from mpmath import mp, mpf, mpc, gamma, pi, quad, inf, exp, sqrt, factorial, rgamma
mp.dps = 25
I = mpc(0, 1)
tests = {"L* = 1": (lambda r: 1, lambda r: 1),
         "L0* = e^{r/3}, L1* = 1+r+r^2": (lambda r: exp(r/3), lambda r: 1 + r + r**2)}
def C(k, L0s, L1s):
    m = k//2
    if k % 2 == 0: return 2*(-1)**m*gamma(m + mpf(1)/2)/(sqrt(pi)*factorial(m))*L1s(-2*m)
    return 2*I*(-1)**m*gamma(m + mpf(3)/2)/(pi**mpf(1.5)*factorial(m))*L0s(-2*m - 1)
ok = True
for name, (L0s, L1s) in tests.items():
    for z in [mpf('0.04')*exp(0.3*I), mpf('0.06')*exp(-1.1*I)]:
        c0 = mpf('0.5')
        br = lambda r: gamma((r+1)/2)*gamma(1 - r/2)*L0s(r) - I*pi*gamma(r/2)*gamma((1-r)/2)*L1s(r)
        val = quad(lambda t: br(c0 + I*t)*z**(-(c0 + I*t))*I, [-inf, -20, 0, 20, inf])/(2*pi**mpf(2.5))
        K = 7
        ser = sum(C(k, L0s, L1s)*z**k for k in range(K))
        err = abs(val - ser); print(f"{name:34s} |z| = {float(abs(z))}: Psi = {mp.nstr(val, 12)}, |Psi - sum_(k<7) C_k z^k| = {float(err):.1e}  (|z|^7 = {float(abs(z)**7):.1e})")
        ok &= err < 50*abs(z)**7
# (ii): C_k = 1/2 (2 pi i)^k/k! L_{eps}(-k), eps = k+1 mod 2, with L*_eps(rho) = gamma_s(rho+eps) L_eps(rho), gamma(rho) = Gamma(rho/2)^2/(4 pi^rho)
g = lambda r: gamma(r/2)**2/(4*pi**r)
for k in range(8):
    eps = (k + 1) % 2; Lval = mpf(1)   # L_eps(-k) = 1, so L*_eps(-k) = g(-k+eps)
    Ls = g(-k + eps)
    Ck = C(k, (lambda r: Ls), (lambda r: Ls))
    d2 = abs(Ck - (2*pi*I)**k/factorial(k)/2*Lval)
    q = g(k + 1 + eps)/g(eps - k); d3 = abs(q - 4*factorial(k)**2/(2*pi)**(2*k + 2))
    print(f"k = {k}: (ii) |diff| {float(d2):.1e};  (iii) gamma quotient |diff| {float(d3):.1e}")
    ok &= d2 < 1e-20 and d3 < 1e-20
print("PASS" if ok else "FAIL")
