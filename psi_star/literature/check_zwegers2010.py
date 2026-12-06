"""Zwegers, Maass waveforms arising from sigma and related indefinite theta functions, arXiv:1002.1175v1
(the preprint of 'Mock Maass theta functions', Q. J. Math. 63 (2012)), read 6 Dec 2026 against the quotation
in Bringmann-Lovejoy-Rolen (Theorem 2.5, Lemma 2.4, Proposition 2.6).  Numerical checks (Opus):
 (1) Section 6: the completed function Phi^ of Definition 2.3 for A = diag(3,-2), c1, c2, a = (1/6,0),
     b = (1/6,1/4) equals zeta_12 * Cohen's phi_0 (Theorem 2.6 with phi^{c1} = phi^{c2}), with phi_0 built
     from the coefficients of sigma and sigma*;
 (2) the vector law (6.1): T and S for the three-component vector Phi^, by direct evaluation of Definition 2.3."""
from mpmath import mp, mpf, mpc, sqrt, sinh, cosh, asinh, exp, pi, quad, besselk, e as E, expj
mp.dps = 20
s23 = sqrt(mpf(2)/3)
def Q(v): return (3*v[0]**2 - 2*v[1]**2)/2
def B(v, w): return 3*v[0]*w[0] - 2*v[1]*w[1]
def c(t): return (s23*sinh(t), cosh(t))
t2 = asinh(sqrt(2)); t1 = -t2
def e(z): return expj(2*pi*z)
def Phihat(a, b, tau, R=9):
    x, y = tau.real, tau.imag
    s = mpc(0)
    for n1 in range(-R, R+1):
        for n2 in range(-R, R+1):
            v = (a[0]+n1, a[1]+n2)
            I = quad(lambda t: exp(-pi*y*B(v, c(t))**2), [t1, 0, t2])
            if abs(I) < mpf(10)**-25: continue
            s += e(Q(v)*tau)*e(B(v, b))*I
    return sqrt(y)*s
# sigma, sigma* coefficients
N = 40
def series_coeffs(terms):
    co = [mpf(0)]*N
    for poly in terms:
        for i, cc in enumerate(poly[:N]): co[i] += cc
    return co
def mul(p, r):
    out = [0]*N
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b2 in enumerate(r):
            if i+j < N: out[i+j] += a*b2
    return out
def inv1(pw, sgn):  # 1/(1 + sgn q^pw) as series
    out = [0]*N
    for k in range(0, N, pw): out[k] = (-sgn)**(k//pw)
    return out
S = [0]*N
for n in range(0, 12):
    t = [0]*N
    if n*(n+1)//2 < N: t[n*(n+1)//2] = 1
    for k in range(1, n+1): t = mul(t, inv1(k, 1))
    S = [S[i]+t[i] for i in range(N)]
Ss = [0]*N
for n in range(1, 8):
    t = [0]*N
    if n*n < N: t[n*n] = 2*(-1)**n
    for k in range(1, n+1): t = mul(t, inv1(2*k-1, -1))
    Ss = [Ss[i]+t[i] for i in range(N)]
def phi0(tau):
    x, y = tau.real, tau.imag
    s = mpc(0)
    for m in range(N):
        n = 24*m + 1
        s += S[m]*e(n*x/24)*besselk(0, 2*pi*abs(n)*y/24)
        if m >= 1:
            n = 1 - 24*m
            s += Ss[m]*e(n*x/24)*besselk(0, 2*pi*abs(n)*y/24)
    return sqrt(y)*s
F = lambda a: mpf(a)
a1, b1 = (F(1)/6, F(0)), (F(1)/6, F(1)/4)
def vec(tau):
    return [Phihat(a1, b1, tau), sqrt(2)*Phihat(b1, a1, tau), sqrt(2)*Phihat(b1, b1, tau)]
out = []
for tau in [mpc('0.13', '0.95'), mpc('-0.31', '1.2')]:
    ph = Phihat(a1, b1, tau); co = phi0(tau)
    out.append(f"(1) tau={tau}: Phihat = {mp.nstr(ph,12)}, zeta12*phi0 = {mp.nstr(e(F(1)/12)*co,12)}, diff {mp.nstr(abs(ph - e(F(1)/12)*co),3)}")
tau = mpc('0.21', '0.83')
v, vT, vS = vec(tau), vec(tau+1), vec(-1/tau)
z = lambda k: e(F(1)/k)
rT = [z(24)*v[0], z(48)**5*v[2], z(48)**(-7)*v[1]]
rS = [v[1], v[0], v[2]]
out.append("(2) T-law (6.1): diffs " + ", ".join(mp.nstr(abs(vT[i]-rT[i]),3) for i in range(3)) + "; sizes " + ", ".join(mp.nstr(abs(x),5) for x in v))
out.append("(2) S-law (6.1): diffs " + ", ".join(mp.nstr(abs(vS[i]-rS[i]),3) for i in range(3)))
print("\n".join(out))
