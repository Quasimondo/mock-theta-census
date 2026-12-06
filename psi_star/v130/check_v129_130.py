"""Independent check of addenda v129 and v130, Claude Opus 5.5, 6 Dec 2026. Own code from the texts; nothing from residues.py,
expansion.py or psi_star/v30/fad.py.
v129:
  1. Phi_b by the product (for Im x < 0 via Phi_b = Phi_{1/b}) against Faddeev's integral representation, at Im x > 0 and Im x < 0.
  2. The functional equation Phi_b(y - ib/2) = (1 + e^{2 pi b y}) Phi_b(y + ib/2) for Im x < 0, three y.
  3. Lemma P105: the residues of f(y) = e^{-pi i y^2 + 2 pi u y}/(Phi_b(y)(1 + e^{2 pi y/b})) at y_k = i b (k + 1/2), k = -4..4, by contour
     integrals, against C z^k q^{k(k+1)/2}(-q;q)_k and C z^{-m-1} q^{m^2+m}/(2(-q;q)_m), at x = 0.6 - 0.2i and x = -0.7 - 0.4i.
  4. |(-q;q)_k|/|q|^{k(k+1)/2} -> |lambda| (Proposition Q (iv)).
v130:
  5. Lemma P106: r_N against the bound (2 eps)^{N-1}|B_N| M_N/N!, N = 2, 4, 6, eps = 0.2, 0.1, 0.05, u on [-30, 30]; M_2, M_4, M_6.
  6. f'' = -1 - sigma <= -1; f(u0) = -pi^2/15; A = sqrt5 phi; a~0 = g(u0) A^{-1/2} = phi 5^{-1/4}; Step 4 constant identity.
  7. rho0 by quadrature divided by the leading term: Richardson extrapolation of a_1, a_2 from eps = 0.04, 0.02, 0.01, 0.005, against
     v130 §3 (a_1 = -0.1420, a_2 = 0.0749).
"""
from mpmath import (mp, mpf, mpc, exp, pi, sqrt, log, polylog, quad, inf, nstr, fabs, sinh, bernoulli, bernpoly, factorial,
                    diff, findroot, cos, sin)
mp.dps = 30
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
e = lambda z: exp(2j*pi*z)
def qp(v, q):
    p = mpc(1); n = 0
    while True:
        t = v*q**n; p *= 1 - t; n += 1
        if (fabs(t) < mpf(10)**(-mp.dps - 5) and n > 3) or n > 5000: break
    return p
def phi_prod(y, x):
    b = sqrt(mpc(x))
    if mpc(x).imag > 0:
        q, qt = e(x), e(-1/mpc(x))
        return qp(-e(x/2)*exp(2*pi*b*y), q)/qp(-e(-1/(2*mpc(x)))*exp(2*pi*y/b), qt)
    # Im x < 0: Phi_b(y) = (-e^{pi i/x} e^{2 pi y/b}; e^{2 pi i/x})_inf / (-q^{-1/2} e^{2 pi b y}; q^{-1})_inf
    return qp(-exp(1j*pi/x)*exp(2*pi*y/b), exp(2j*pi/x))/qp(-e(-x/2)*exp(2*pi*b*y), e(-x))
def phi_int(y, x):                                     # Faddeev: exp( int_{R + i0} e^{-2 i y w}/(4 sinh(wb) sinh(w/b)) dw/w )
    b = sqrt(mpc(x)); d = mpf('0.1')*1j
    g = lambda w: exp(-2j*y*(w + d))/(4*sinh((w + d)*b)*sinh((w + d)/b)*(w + d))
    return exp(quad(g, [-inf, -5, -1, 0, 1, 5, inf]))
ok = True
for x in (mpc('0.8', '0.5'), mpc('0.6', '-0.2'), mpc('-0.7', '-0.4')):
    for y in (mpc('0.05', '0.02'), mpc('-0.1', '0.03')):
        a, c = phi_prod(y, x), phi_int(y, x)
        ok &= fabs(a/c - 1) < mpf(10)**-15
        print('   x = %s, y = %s: product %s, integral %s' % (nstr(x, 3), nstr(y, 3), nstr(a, 12), nstr(c, 12)))
report('1. Phi_b: product formula (Im x > 0 and, through Phi_b = Phi_{1/b}, Im x < 0) = Faddeev integral, 6 points, 1e-15', ok)
ok = True
x = mpc('0.6', '-0.2'); b = sqrt(x)
for y in (mpc('0.1', '0.2'), mpc('-0.3', '0.05'), mpc('0.2', '-0.4')):
    ok &= fabs(phi_prod(y - 1j*b/2, x)/((1 + exp(2*pi*b*y))*phi_prod(y + 1j*b/2, x)) - 1) < mpf(10)**-25
report('2. functional equation Phi_b(y - ib/2) = (1 + e^{2 pi b y}) Phi_b(y + ib/2) at Im x < 0, three y', ok)
ok = True
for x in (mpc('0.6', '-0.2'), mpc('-0.7', '-0.4')):
    b = sqrt(x); q = e(x); a_ = mpc('0.13', '0.07'); u = a_/b; z = e(a_)
    f = lambda y: exp(-1j*pi*y*y + 2*pi*u*y)/(phi_prod(y, x)*(1 + exp(2*pi*y/b)))
    C = -(b/(2*pi))*exp(1j*pi*x/4)*exp(1j*pi*a_)/phi_prod(1j*b/2, x)
    for k in range(-4, 5):
        yk = 1j*b*(k + mpf(1)/2); r0 = fabs(b)/5
        res = quad(lambda th: f(yk + r0*exp(1j*th))*1j*r0*exp(1j*th), [0, pi/2, pi, 3*pi/2, 2*pi])/(2j*pi)
        if k >= 0:
            poch = mpc(1)
            for j in range(1, k + 1): poch *= 1 + q**j
            form = C*z**k*q**(k*(k + 1)//2)*poch
        else:
            m = -k - 1; poch = mpc(1)
            for j in range(1, m + 1): poch *= 1 + q**j
            form = C*z**(-m - 1)*q**(m*m + m)/(2*poch)
        ok &= fabs(res/form - 1) < mpf(10)**-18
report('3. Lemma P105: the residues at y_k, k = -4..4, by contour integrals = the formula, x = 0.6 - 0.2i and -0.7 - 0.4i', ok)
x = mpc('0.5', '-0.15'); q = e(x); vals = []
for k in (5, 10, 20, 40):
    poch = mpc(1)
    for j in range(1, k + 1): poch *= 1 + q**j
    vals.append(fabs(poch)/fabs(q)**(k*(k + 1)/mpf(2)))
lam = mpc(1)
for j in range(1, 400): lam *= 1 + q**(-j)
report('4. Proposition Q (iv): |(-q;q)_k|/|q|^{k(k+1)/2} at k = 5, 10, 20, 40: %s -> |lambda| = %s (v129: 0.67059 ... 0.672273031912)' % ([nstr(v, 10) for v in vals], nstr(fabs(lam), 12)),
       fabs(vals[-1] - fabs(lam)) < mpf(10)**-12 and fabs(fabs(lam) - mpf('0.672273031912')) < mpf(10)**-11)

# ---------- v130
sigma = lambda u: exp(u)/(1 + exp(u))
def logprod(u, eps):                                   # log(-P e^u; P^2)_inf, P = e^{-eps}
    s = mpf(0); k = 0
    while True:
        t = log(1 + exp(u - (2*k + 1)*eps)); s += t; k += 1
        if t < mpf(10)**-35 and (2*k + 1)*eps > u: break
    return s
beta = lambda n: bernpoly(n, mpf(1)/2)*mpf(2)**(n - 1)/factorial(n)
def MN(N): return quad(lambda v: fabs(diff(lambda w: log(1 + exp(w)), v, N)), [-40, -10, -2, 0, 2, 10, 40])
mp.dps = 20
Ms = {N: MN(N) for N in (2, 4, 6)}
report('5a. M_2, M_4, M_6 = %s, %s, %s (v130: 1, 0.3849, 0.5870)' % tuple(nstr(Ms[N], 5) for N in (2, 4, 6)),
       fabs(Ms[2] - 1) < 1e-6 and fabs(Ms[4] - mpf('0.3849')) < 1e-4 and fabs(Ms[6] - mpf('0.5870')) < 1e-4)
mp.dps = 30
ok = True; worst = {}
for N in (2, 4, 6):
    for eps in (mpf('0.2'), mpf('0.1'), mpf('0.05')):
        bound = (2*eps)**(N - 1)/factorial(N)*fabs(bernoulli(N))*Ms[N]
        mx = mpf(0)
        for i in range(-60, 61):
            u = mpf(i)/2
            approx = -polylog(2, -exp(u))/(2*eps) - sum(beta(n)*eps**(n - 1)*polylog(2 - n, -exp(u)) for n in range(2, N + 1, 2))
            mx = max(mx, fabs(logprod(u, eps) - approx))
        worst[(N, float(eps))] = mx
        ok &= mx <= bound
print('   largest |r_N|:', {k: nstr(v, 3) for k, v in worst.items()})
report('5b. Lemma P106: |r_N| <= (2 eps)^{N-1}|B_N| M_N/N! on u in [-30, 30], N = 2, 4, 6, eps = 0.2, 0.1, 0.05', ok)
ph = (sqrt(5) - 1)/2; u0 = log(ph)
f = lambda u: polylog(2, -exp(u)) - u*u/2
g = lambda u: exp(u/2)/(1 + exp(u))
ok = (fabs(diff(f, u0)) < mpf(10)**-25 and fabs(f(u0) + pi**2/15) < mpf(10)**-25 and fabs(-diff(f, u0, 2) - sqrt(5)*ph) < mpf(10)**-25
      and all(diff(f, mpf(i)/4, 2) <= -1 for i in range(-120, 121)) and fabs(g(u0)/sqrt(sqrt(5)*ph) - ph*mpf(5)**(-mpf(1)/4)) < mpf(10)**-25)
epsv = mpf('0.3')
Ce = sqrt(2)*sqrt(pi/epsv)*exp(pi**2/(12*epsv) - 5*epsv/24)
ok &= fabs(Ce*sqrt(epsv/pi)*mpf(5)**(-mpf(1)/4)*ph*exp(-pi**2/(30*epsv)) - sqrt(2)*ph/mpf(5)**(mpf(1)/4)*exp(pi**2/(20*epsv) - 5*epsv/24)) < mpf(10)**-20
report('6. f\'(u0) = 0, f(u0) = -pi^2/15, -f\'\'(u0) = sqrt5 phi, f\'\' <= -1 on [-30, 30], a~0 = phi 5^{-1/4}, the constant of Step 4', ok)
mp.dps = 40
def rho0(eps):
    P2 = exp(-2*eps)
    integrand = lambda u: exp(-u*u/(4*eps))*g(u)/exp(logprod(u, eps))
    w = 12*sqrt(eps)
    return quad(integrand, [u0 - w, u0 - w/3, u0, u0 + w/3, u0 + w])/(2*pi)
R = {}
for eps in (mpf('0.04'), mpf('0.02'), mpf('0.01'), mpf('0.005')):
    lead = sqrt(eps/pi)*mpf(5)**(-mpf(1)/4)*ph*exp(-pi**2/(30*eps))
    R[eps] = (rho0(eps)/lead - 1)/eps             # = a1 + a2 eps + ...
ks = sorted(R)
# Richardson on h(eps) = a1 + a2 eps + a3 eps^2 + ...: fit through the four values
from mpmath import matrix, lu_solve
Mx = matrix([[1, k, k**2, k**3] for k in ks]); rhs = matrix([R[k] for k in ks])
sol = lu_solve(Mx, rhs)
report('7. a_1 = %s, a_2 = %s by extrapolation from quadrature of rho0 (v130 §3: -0.1420, 0.0749)' % (nstr(sol[0], 6), nstr(sol[1], 5)),
       fabs(sol[0] - mpf('-0.1420')) < 5e-4 and fabs(sol[1] - mpf('0.0749')) < 2e-3)
print('ALL OK' if ok_all else 'SOME FAILED')
