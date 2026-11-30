# Script of docs/addendum-v71.md: the growth of the known solutions on the radii to R = +1 and R = -1
# (W of v67, the Lambert series m(-R) of v64-v66, omega(-R), phi0 and phi1), with the constants.  30 digits.
from mpmath import *
mp.dps = 30
EPS = mpf(10)**(-mp.dps - 8)
phi_ = (sqrt(5) - 1)/2
def qp(a, q, n=None):
    s = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > EPS) or (n is not None and k < n):
        s *= 1 - x; x *= q; k += 1
    return s
def psi(q):                                  # sum_{n>=0} q^{n(n+1)/2}
    s = mpc(0); n = 0
    while abs(q)**(n*(n + 1)//2) > EPS:
        s += q**(n*(n + 1)//2); n += 1
    return s
def mm(q):                                   # the Lambert series of v64: [1 + 4 sum q^{n(n+1)/2}/(1+q^n)]/(4 psi(q))
    s = mpc(1); n = 1
    while abs(q)**(n*(n + 1)//2) > EPS:
        s += 4*q**(n*(n + 1)//2)/(1 + q**n); n += 1
    return s/(4*psi(q))
def s0(R):                                   # s0 of v57 (signs + + - -)
    sign = (1, 1, -1, -1); terms = []; m = 0; den = mpc(1)
    while m < 6 or abs(R)**(m*(m + 1)//2) > EPS:
        terms.append(R**(m*m)/den); m += 1; den *= 1 - R**(2*m)
    tail = [mpc(0)]*(len(terms) + 1)
    for i in range(len(terms) - 1, -1, -1): tail[i] = tail[i + 1] + terms[i]
    return -sum(sign[n % 4]*R**(-(n*(n + 1)//2))*tail[n + 1] for n in range(len(terms) - 1))
def s0pos(p):                                # s0(-p) = sum_{M>=1} p^{M(M+1)/2} c_M/(p^2;p^2)_M, 0 < p < 1
    out = mpf(0); den = mpf(1); M = 1
    while True:
        den *= 1 - p**(2*M)
        c = sum((-1)**j*p**(j*M - j*(j + 1)//2) for j in range(M))
        t = p**(M*(M + 1)//2)*c/den; out += t
        if t < EPS*out and p**M < mpf(1)/2: return out
        M += 1
def W(R): return s0(R) + qp(-R, R*R)*mm(-R)
def N2(u): return sqrt(2)*quad(lambda x: exp(2j*pi*u*x*x)*cosh(pi*x)/cosh(2*pi*x), linspace(-6, 6, 25))
def omega(q):
    s = mpc(0); n = 0; den = 1 - q
    while abs(q)**(2*n*(n + 1)) > EPS*abs(den)**2 or n < 5:
        s += q**(2*n*(n + 1))/den**2; n += 1; den *= 1 - q**(2*n + 1)
        if n > 20000: break
    return s
def phis(r):
    a = mpc(1); u0 = mpc(0); u1 = mpc(0); n = 0
    while True:
        t = r**(n*n)*a; u0 += t; u1 += r**((n + 1)**2)*a
        a *= 1 + r**(2*n + 1); n += 1
        if abs(t) < EPS and abs(r)**n < mpf(1)/2: return u0, u1

print("1. Dilogarithm values and the maxima of Phi")
print(f"  Li2(phi^2) - (pi^2/15 - log^2 phi) = {nstr(polylog(2, phi_**2) - pi**2/15 + log(phi_)**2, 3)}")
print(f"  Li2(-phi) - (-pi^2/15 + log^2(phi)/2) = {nstr(polylog(2, -phi_) + pi**2/15 - log(phi_)**2/2, 3)}")
print(f"  Li2(1/2) - (pi^2/12 - log^2(2)/2) = {nstr(polylog(2, mpf(1)/2) - pi**2/12 + log(2)**2/2, 3)}")
for name, Phi, val in (("s0:    -xi^2/2 + [pi^2/6 - Li2(e^{-2 xi})]/2", lambda x: -x*x/2 + (pi**2/6 - polylog(2, exp(-2*x)))/2, pi**2/20),
                       ("omega: -2 xi^2 + pi^2/6 - Li2(e^{-2 xi})", lambda x: -2*x*x + pi**2/6 - polylog(2, exp(-2*x)), pi**2/12),
                       ("phi0:  -xi^2 + [pi^2/12 + Li2(-e^{-2 xi})]/2", lambda x: -x*x + (pi**2/12 + polylog(2, -exp(-2*x)))/2, pi**2/120)):
    xs = findroot(lambda x: diff(Phi, x), mpf(1)/3)
    print(f"  {name}:  maximum at xi = {nstr(xs, 10)}, value - expected = {nstr(Phi(xs) - val, 3)}")

print("2. W at R -> -1 (R = -e^{-eps}):  W = s0 + (p;p^2)_inf m(p);  explicit bounds 0.03 h e^(pi^2/(10 h)) <= s0(-p) <= (3/h + 3) e^(pi^2/(10 h)), h = 2 eps;  constant sqrt(2) phi/5^(1/4)")
C = sqrt(2)*phi_/mpf(5)**(mpf(1)/4)
print(f"  sqrt(2) phi/5^(1/4) = {nstr(C, 12)}")
for e in ("0.4", "0.2", "0.1", "0.05", "0.025", "0.0125"):
    e = mpf(e); p = exp(-e); h = 2*e; a = s0pos(p); rest = (qp(p, p*p)*mm(p)).real
    lo = mpf(3)/100*h*exp(pi**2/(10*h)); hi = (3/h + 3)*exp(pi**2/(10*h))
    chk = abs(s0(-p) - a)/a if e >= mpf("0.05") else mpf(0)
    print(f"  eps = {nstr(e, 4)}:  eps*log W = {nstr(e*log(a + rest), 8)} (pi^2/20 = {nstr(pi**2/20, 8)});  W/(C e^(pi^2/(20 eps))) = {nstr((a + rest)/(C*exp(pi**2/(20*e))), 8)};"
          f"  W - s0 = {nstr(rest, 6)};  bounds hold: {lo <= a <= hi};  two forms of s0: {nstr(chk, 3)}")

print("3. W and m(-R) at R -> +1:  W = rho_+ (-P;P^2)_inf m(-P) + s0(R) + (-R;R^2)_inf R^(1/8) N2(u)")
for u in (mpc(0.3, 0.8), mpc(-1.4, 0.6), mpc(0, 0.35)):
    R = exp(1j*pi*u); P = exp(-1j*pi/u); c = (-1j*u)**(-mpf(1)/2)
    rho = -c*exp(1j*pi*u/6)*exp(1j*pi/(6*u)); n2 = N2(u)
    d1 = abs(exp(-1j*pi*u/8)*mm(-R) + c*exp(1j*pi/(8*u))*mm(-P) - n2)
    d2 = abs(W(R) - rho*qp(-P, P*P)*mm(-P) - s0(R) - qp(-R, R*R)*exp(1j*pi*u/8)*n2)
    print(f"  u = {nstr(u, 3)}:  Theorem 51: {nstr(d1, 3)}   the decomposition of W: {nstr(d2, 3)}   |N2| = {nstr(abs(n2), 6)} (<= 1)")
for e in ("0.4", "0.2", "0.1", "0.05"):
    e = mpf(e); R = exp(-e); u = 1j*e/pi; P = exp(-pi**2/e); c = (pi/e)**(mpf(1)/2)
    rho = c*exp(-e/6)*exp(pi**2/(6*e))
    bound_s0 = sum(M*R**(M*(M + 1)//2)/abs(qp(R*R, R*R, M)) for M in range(1, 400))
    print(f"  eps = {nstr(e, 4)}:  |W|/(|rho_+|/4) - 1 = {nstr(abs(W(R))/(rho/4) - 1, 3)};  |m(-R)|/(c (R/P)^(1/8)/4) - 1 = {nstr(abs(mm(-R))/(c*exp(-e/8)*exp(pi**2/(8*e))/4) - 1, 3)};"
          f"  |s0(R)| = {nstr(abs(s0(R)), 4)} <= {nstr(bound_s0, 4)};  (-R;R^2)_inf = {nstr(qp(-R, R*R).real, 4)} <= e^(1/(2 eps)) = {nstr(exp(1/(2*e)), 4)}")

print("4. m(-R) at R -> -1:  0 < m(p) < 1")
print("  " + "   ".join(f"m({p}) = {nstr(mm(mpf(p)).real, 8)}" for p in ("0.5", "0.9", "0.99", "0.999")))

print("5. omega(-R):  at R -> -1 the rate pi^2/12; at R -> +1 bounded by 1 + sqrt(pi/(8 eps))")
for e in ("0.2", "0.1", "0.05", "0.025", "0.0125"):
    e = mpf(e); a = omega(exp(-e)).real; b = omega(-exp(-e)).real
    print(f"  eps = {nstr(e, 4)}:  eps*log omega(e^-eps) = {nstr(e*log(a), 8)} (pi^2/12 = {nstr(pi**2/12, 8)});  omega(e^-eps)/[e^(2 eps/3) (pi/eps)^(1/2) e^(pi^2/(12 eps))/2] = {nstr(a/(exp(2*e/3)*sqrt(pi/e)*exp(pi**2/(12*e))/2), 10)};"
          f"  omega(-e^-eps) = {nstr(b, 6)} <= {nstr(1 + sqrt(pi/(8*e)), 6)}")

print("6. phi0, phi1 at r -> +1:  the rate pi^2/120, and the leading term (2/sqrt 5) (pi/eps)^(1/2) e^(pi^2/(120 eps)) (s2, s1)")
s1 = sin(pi/5); s2 = sin(2*pi/5)
for e in ("0.2", "0.1", "0.05", "0.025", "0.0125"):
    e = mpf(e); a, b = phis(exp(-e)); lead = 2/sqrt(5)*sqrt(pi/e)*exp(pi**2/(120*e))
    print(f"  eps = {nstr(e, 4)}:  eps*log phi0 = {nstr(e*log(a.real), 6)}, eps*log phi1 = {nstr(e*log(b.real), 6)} (pi^2/120 = {nstr(pi**2/120, 6)});"
          f"  phi0/(lead s2) = {nstr(a.real/(lead*s2), 8)},  phi1/(lead s1) = {nstr(b.real/(lead*s1), 8)}")

print("7. Every solution has the same rate at R -> +1:  [W + E(Z) s^h](R)/rho_+ -> 1/4 + E(0)   (E(Z) = 3 - 2Z + Z^2)")
def sh(R):                                   # s^h of v67: phi(R) [(R;R^2)^8 - 16 R (-R^2;R^2)^8]/(-R;R^2)^4
    th3 = 1 + 2*sum(R**(n*n) for n in range(1, 400) if abs(R)**(n*n) > EPS)
    return th3*(qp(R, R*R)**8 - 16*R*qp(-R*R, R*R)**8)/qp(-R, R*R)**4
for e in ("0.4", "0.2", "0.1"):
    e = mpf(e); R = exp(-e); rho = -sqrt(pi/e)*exp(-e/6)*exp(pi**2/(6*e))
    Z = R/qp(-R, R*R)**24
    print(f"  eps = {nstr(e, 4)}:  Z = {nstr(Z.real, 4)},  [W + E(Z) s^h]/rho_+ = {nstr(((W(R) + (3 - 2*Z + Z*Z)*sh(R))/rho).real, 12)}  (1/4 + E(0) = 3.25)")
