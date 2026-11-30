"""Independent spot check of v55 (Theorem 37) and of the identity (*) of v55 §0 item 6 (Claude Opus, 30 Nov 2026).
Own code: the left sides I(a/b), J(a/b) by direct quadrature of the integrand with Phi_b below the axis written as
the product of v55 §1 (no Euler series, no partial fractions); the right sides typed in from the formulas of v55 §3;
mu(c) by its own quadrature over R. Nothing from psi_star/v55, v56.
 (a) Theorem 37 for I and J at three points (x, a), Im x < 0.
 (b) (*): sum_k q^{2k^2+2k}/((q^2;q^2)_k (1 - q^{2k+1})) = 1/2 [H(q^2) A(q) + G(q^2) B(q)], exact integer arithmetic."""
import sys
import mpmath as mp
mp.mp.dps = 25
I_ = mp.mpc(0, 1); pi = mp.pi
def qp(a, q, M=400):                                  # (a; q)_inf
    p = mp.mpc(1); t = a
    for _ in range(M):
        p *= 1 - t; t *= q
        if abs(t) < mp.mpf(10)**(-30): break
    return p
def qpn(a, q, n):
    p = mp.mpc(1)
    for j in range(n): p *= 1 - a*q**j
    return p
def setup(x):
    b = mp.sqrt(x); Q = mp.exp(-2j*pi*x); P = mp.exp(1j*pi/x); sig = -1j/(2*x)
    return b, Q, P, sig
def lhs(x, a, kernel):
    b, Q, P, sig = setup(x)
    def f(t):
        s = t*sig; w = mp.exp(2*pi*s)
        v = mp.exp(-1j*pi*x*s*s + 2*pi*a*s)*qp(-mp.exp(-1j*pi*x)*mp.exp(2*pi*x*s), Q)/qp(-P*w, P*P)
        if kernel: v /= 1 + w
        return v*sig
    return b*mp.quad(f, [-mp.inf, -3, 0, 3, mp.inf])
def mu(x, c): return mp.quad(lambda s: mp.exp(-1j*pi*x*s*s + 2*pi*c*s)/(1 + mp.exp(2*pi*s)), [-mp.inf, -2, 0, 2, mp.inf])
def rhs(x, a, kernel, K=12, Jm=40):
    b, Q, P, sig = setup(x)
    Qp = lambda al: mp.exp(-2j*pi*x*al); Pp = lambda al: mp.exp(1j*pi*al/x)
    z = mp.exp(2j*pi*a)
    gam = lambda c: (1j*x)**(-0.5)*mp.exp(-1j*pi*c*c/x)
    P2inf = qp(P*P, P*P)
    rho = [(-1)**(k+1)*Pp(k*k + 3*k + 1)/(P2inf*qpn(P*P, P*P, k)*(1 - Pp(2*k + 1))) for k in range(K)]
    rho2 = [(-1)**k*Pp(k*k + k)/(P2inf*qpn(P*P, P*P, k)) for k in range(K)]
    C = lambda r: mp.fsum((-1)**k*r[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a*(k + 0.5)/x) for k in range(K))
    E = lambda r: mp.fsum(r[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a*(k + 0.5)/x)*mp.fsum((-1)**(k - i)*gam(a - 0.5 - i) for i in range(1, k + 1)) for k in range(1, K))
    c = [Qp(mp.mpf(j*j)/2)/qpn(Q, Q, j) for j in range(Jm)]
    NQ = mp.fsum(Qp(j*j)*z**(-j)/qpn(Q, Q, j) for j in range(Jm))
    ex = lambda j, m: Qp(mp.mpf(2*j*m + j - 1 - m - m*m)/2)
    Q1 = -Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a)*mp.fsum((-1)**j*c[j]*(-z)**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    Q0 = 1j*Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a)*mp.fsum(c[j]*z**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    m0, mh = mu(x, a), mu(x, a - 0.5)
    if kernel:
        r0 = 1/qp(P, P*P); Cr = C(rho)
        return b*(NQ*(r0*m0 + Cr*mh + E(rho)) + r0*Q0 + Cr*Q1)
    C2 = C(rho2)
    return b*(NQ*(C2*mh + E(rho2)) + C2*Q1)
if 'b' not in sys.argv[1:] and 'c' not in sys.argv[1:]:
    for x, a in ((mp.mpc(0.3, -0.8), mp.mpf(0.37)), (mp.mpc(-0.5, -0.6), mp.mpc(0.2, 0.1)), (mp.mpc(0.8, -0.5), mp.mpf(1))):
        for kern, nm in ((False, 'I'), (True, 'J')):
            L = lhs(x, a, kern); R = rhs(x, a, kern)
            print(f'(a) Theorem 37, {nm}(a/b) at x = {mp.nstr(x, 3)}, a = {mp.nstr(a, 3)}: |lhs| = {mp.nstr(abs(L), 6)}, |lhs - rhs| = {mp.nstr(abs(L - R), 3)}')
if 'a' not in sys.argv[1:] and 'c' not in sys.argv[1:]:
    from fractions import Fraction
    Nn = int(sys.argv[-1]) if sys.argv[-1].isdigit() else 1500
    def mul(u, v):
        out = [0]*(Nn + 1)
        for i, x_ in enumerate(u):
            if x_:
                for j in range(Nn + 1 - i): out[i + j] += x_*v[j]
        return out
    def inv_poch(step, start, n):                       # 1/prod_{j<n} (1 - q^{start + step j}) as a series
        s = [1] + [0]*Nn
        for j in range(n):
            e = start + step*j
            for k in range(e, Nn + 1): s[k] += s[k - e]
        return s
    lhs_ = [0]*(Nn + 1); k = 0
    while 2*k*k + 2*k <= Nn:
        t = inv_poch(2, 2, k)
        e = 2*k + 1
        for i in range(e, Nn + 1): t[i] += t[i - e]          # / (1 - q^{2k+1})
        sh = 2*k*k + 2*k
        for i in range(Nn + 1 - sh): lhs_[i + sh] += t[i]
        k += 1
    def RR(lin):                                        # G (lin = 0) or H (lin = 1) at q^2
        s = [0]*(Nn + 1); n = 0
        while 2*(n*n + lin*n) <= Nn:
            t = inv_poch(2, 2, n); sh = 2*(n*n + lin*n)
            for i in range(Nn + 1 - sh): s[i + sh] += t[i]
            n += 1
        return s
    X60 = {}
    for m in (1, 11, 19, 29): X60[m] = (1, 0)
    for m in (7, 13, 17, 23): X60[m] = (0, 1)
    for m in (31, 41, 49, 59): X60[m] = (-1, 0)
    for m in (37, 43, 47, 53): X60[m] = (0, -1)
    A = [0]*(Nn + 1); B = [0]*(Nn + 1); n = 1
    while (n*n - 49)//120 <= Nn:
        cA, cB = X60.get(n % 60, (0, 0))
        if cA and (n*n - 1)//120 <= Nn: A[(n*n - 1)//120] += cA
        if cB: B[(n*n - 49)//120] += cB
        n += 1
    r = [u + v for u, v in zip(mul(RR(1), A), mul(RR(0), B))]
    bad = [i for i in range(Nn + 1) if 2*lhs_[i] != r[i]]
    print(f'(b) identity (*) of v55 to q^{Nn}: ' + ('holds exactly' if not bad else f'fails first at q^{bad[0]}'), '; first coefficients', lhs_[:10])

# (c) Theorem 38 of v56 (general y = -q e^{2 pi i c0}), same method: lhs by quadrature along b (L* + i eta),
#     rhs typed in from v56 §1.
def lhs38(x, a, c0, eta):
    b, Q, P, sig = setup(x)
    wt = mp.exp(2j*pi*c0/x); a1 = a - c0
    def f(t):
        s = t*sig + 1j*eta; w = mp.exp(2*pi*s)
        return mp.exp(-1j*pi*x*s*s + 2*pi*a1*s)*qp(-mp.exp(-1j*pi*x)*mp.exp(2*pi*x*s), Q)/qp(-P*w, P*P)/(1 + w/wt)*sig
    return b*mp.quad(f, [-mp.inf, -3, 0, 3, mp.inf])
def rhs38(x, a, c0, K=12, Jm=40):
    b, Q, P, sig = setup(x)
    Qp = lambda al: mp.exp(-2j*pi*x*al); Pp = lambda al: mp.exp(1j*pi*al/x)
    wt = mp.exp(2j*pi*c0/x); a1 = a - c0; z = mp.exp(2j*pi*a); z1 = mp.exp(2j*pi*a1)
    gam = lambda c: (1j*x)**(-0.5)*mp.exp(-1j*pi*c*c/x)
    P2inf = qp(P*P, P*P)
    rho = [(-1)**(k+1)*wt*Pp(k*k + 3*k + 1)/(P2inf*qpn(P*P, P*P, k)*(1 - wt*Pp(2*k + 1))) for k in range(K)]
    Cw = mp.fsum((-1)**k*rho[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a1*(k + 0.5)/x) for k in range(K))
    Ew = mp.fsum(rho[k]*Pp((k + 0.5)**2)*mp.exp(-2j*pi*a1*(k + 0.5)/x)*mp.fsum((-1)**(k - i)*gam(a1 - 0.5 - i) for i in range(1, k + 1)) for k in range(1, K))
    c = [Qp(mp.mpf(j*j)/2)/qpn(Q, Q, j) for j in range(Jm)]
    NQ1 = mp.fsum(Qp(j*j)*z1**(-j)/qpn(Q, Q, j) for j in range(Jm))
    ex = lambda j, m: Qp(mp.mpf(2*j*m + j - 1 - m - m*m)/2)
    Q1 = -Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a1)*mp.fsum((-1)**j*c[j]*(-z1)**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    Q0 = 1j*Qp(mp.mpf(3)/8)*mp.exp(-1j*pi*a)*mp.fsum(c[j]*mp.exp(2j*pi*j*c0)*z**(-m)*ex(j, m) for j in range(Jm) for m in range(j))
    r0 = mp.exp(1j*pi*c0*c0/x + 2j*pi*a1*c0/x)/qp(P*wt, P*P)
    return b*(NQ1*(r0*mu(x, a) + Cw*mu(x, a1 - 0.5) + Ew) + r0*Q0 + Cw*Q1)
if 'c' in sys.argv[1:]:
    for x, a, c0, nm in ((mp.mpc(0.3, -0.8), mp.mpf(0.37), mp.mpc(-0.15, 0.4), 'y = -q^{1/2}'),
                         (mp.mpc(0.3, -0.8), mp.mpc(0.1, 0.2), mp.mpc(0.21, 0.13), 'generic y')):
        kap = mp.im(c0 + x/2)/mp.im(x)
        eta = (max(kap - 1, -0.5) + min(kap, 0.5))/2
        L = lhs38(x, a, c0, eta); R = rhs38(x, a, c0)
        print(f'(c) Theorem 38, {nm}: x = {mp.nstr(x, 3)}, a = {mp.nstr(a, 3)}, c0 = {mp.nstr(c0, 3)}, kappa^ = {mp.nstr(kap, 3)}: |lhs| = {mp.nstr(abs(L), 6)}, |lhs - rhs| = {mp.nstr(abs(L - R), 3)}')
