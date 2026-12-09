"""Further check of v54 (Claude Opus, 9 Dec 2026): Lemma P8 and Theorem 36 (with the proved identity f*(1/q) = 2 psi(q)).
Own code (mpmath; nothing from t1_third.py).
 1. Lemma P8: the sine sums c^_1 = -c_0, c^_0 = -c_1, c^_2 = c_2 for all m mod 12 (exactly, as floats to 25 digits),
    and h3(-1/z) = -(-iz)^{3/2} rho3 h3(z) at three z by the series.
 2. (W3), the hypothesis: F3(tau) - (-i tau)^{-1/2} rho3 F3(-1/tau) = N3(tau) at two tau (q-series against quadrature).
 3. Theorem 36: the Eichler integral k3 int_{-tau}^{-tau+i inf} h3(z)(z+tau)^{-1/2} dz by quadrature equals the
    explicit vector (2 Q^{1/24} psi(Q), -2 sum (-1)^n sgn(3n+1) Q^{(3n+1)^2/6}, 2 sum sgn(3n+1) Q^{(3n+1)^2/6}) at two
    tau below the axis, and that vector G satisfies G - c rho3 G(-1/tau) = N3(tau) (N3 by quadrature on 0 -> i inf).
    The termwise constant k3 e^{pi i/4}/sqrt3 = -2; omega° = -P W(P) in the nome P = Q^{1/2} (series identity).
 4. f*(1/q) = 2 psi(q) and the two forms of psi, as exact integer power series to q^120."""
import mpmath as mp
mp.mp.dps = 25
I = mp.mpc(0, 1); pi = mp.pi
ok_all = True
def rep(name, val, tol):
    global ok_all
    ok = val < tol; ok_all &= ok
    print(('ok  ' if ok else 'FAIL') + f' {name}: {mp.nstr(val, 3)}')
V = lambda *a: mp.matrix(list(a))
rho3 = mp.matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
k3 = -2*mp.sqrt(3)*mp.exp(-I*pi/4)
# 1
c1 = lambda a: {1: -1, 7: -1, 5: 1, 11: 1}.get(a % 12, 0)/mp.mpf(6)
c0 = lambda a: {2: 1, 4: 1, 8: -1, 10: -1}.get(a % 12, 0)/mp.mpf(6)
c2 = lambda a: {2: 1, 8: 1, 4: -1, 10: -1}.get(a % 12, 0)/mp.mpf(6)
hat = lambda c, m: 2/mp.sqrt(12)*mp.fsum(c(a)*mp.sin(2*pi*m*a/12) for a in range(1, 6))
rep('1. sine sums: max |c^1 + c0|, |c^0 + c1|, |c^2 - c2| over m mod 12',
    max(max(abs(hat(c1, m) + c0(m)), abs(hat(c0, m) + c1(m)), abs(hat(c2, m) - c2(m))) for m in range(12)), 1e-22)
def th(z, shift, sign, N=60):
    return mp.fsum((sign**n)*(n + shift)*mp.exp(3*pi*I*(n + shift)**2*z) for n in range(-N, N))
g0 = lambda z: th(z, mp.mpf(1)/3, -1)
g1 = lambda z: -th(z, mp.mpf(1)/6, 1)
g2 = lambda z: th(z, mp.mpf(1)/3, 1)
h3 = lambda z: V(g1(z), g0(z), -g2(z))
for z in (mp.mpc(0.3, 0.8), mp.mpc(-0.7, 1.2), mp.mpc(0.1, 0.5)):
    rep(f'1. Lemma P8 at z = {mp.nstr(z, 3)}', mp.norm(h3(-1/z) + (-I*z)**1.5*(rho3*h3(z))), 1e-18)
def h3_iv(v):
    v = mp.mpf(v)
    return h3(I*v) if v >= 1 else -(v**(-1.5))*(rho3*h3(I/v))      # Lemma P8 at z = iv: h3(iv) = -v^{-3/2} rho3 h3(i/v)
def h3any(w):         # Lemma P8 solved for h3(w) when -1/w is higher up
    return h3(w) if mp.im(w) >= mp.im(-1/w) else -(-I*w)**(-1.5)*(rho3*h3(-1/w))
def N3(tau):          # k3 int_0^{i inf}, continued: the path passes to the right of -tau
    if mp.re(tau) >= 0 or mp.im(tau) >= 0:
        return k3*V(*[mp.quad(lambda v: h3_iv(v)[j]*(I*v + tau)**(-0.5)*I, [0, 0.25, 1, 4, mp.inf]) for j in range(3)])
    a = -tau + 0.5
    return k3*V(*[mp.quad(lambda l: h3any(l*a)[j]*(l*a + tau)**(-0.5)*a, [0, 0.5, 1]) +
                  mp.quad(lambda t: h3any(a + I*t)[j]*(a + I*t + tau)**(-0.5)*I, [0, 1, 4, mp.inf]) for j in range(3)])
# 2
def f3(q, M=80):
    s = mp.mpc(0); p = mp.mpc(1)
    for n in range(M):
        s += q**(n*n)/p**2; p *= 1 + q**(n + 1)
    return s
def om(q, M=80):
    s = mp.mpc(0); p = 1 - q
    for n in range(M):
        s += q**(2*n*(n + 1))/p**2; p *= (1 - q**(2*n + 3))
    return s
def F3(tau):
    q = mp.exp(2*pi*I*tau); r = mp.exp(pi*I*tau)
    return V(mp.exp(-2*pi*I*tau/24)*f3(q), 2*mp.exp(2*pi*I*tau/3)*om(r), 2*mp.exp(2*pi*I*tau/3)*om(-r))
for tau in (mp.mpc(0.3, 0.9), mp.mpc(-0.2, 1.1)):
    rep(f'2. (W3) at tau = {mp.nstr(tau, 3)}', mp.norm(F3(tau) - (-I*tau)**(-0.5)*(rho3*F3(-1/tau)) - N3(tau)), 1e-18)
# 3
rep('3. k3 e^{pi i/4}/sqrt3 + 2', abs(k3*mp.exp(I*pi/4)/mp.sqrt(3) + 2), 1e-24)
def psi(Q, M=60): return mp.fsum(Q**(n*(3*n + 1)//2)*(1 - Q**(2*n + 1)) for n in range(M))
sgn = lambda x: 1 if x > 0 else -1
def Gexp(tau):
    Q = mp.exp(-2*pi*I*tau); Qs = lambda e: mp.exp(-2*pi*I*tau*e)
    return V(2*Qs(mp.mpf(1)/24)*psi(Q), -2*mp.fsum((-1)**n*sgn(3*n + 1)*Qs(mp.mpf((3*n + 1)**2)/6) for n in range(-40, 40)),
             2*mp.fsum(sgn(3*n + 1)*Qs(mp.mpf((3*n + 1)**2)/6) for n in range(-40, 40)))
def Eich(tau):
    return k3*V(*[mp.quad(lambda s_: h3any(-tau + I*s_*s_)[j]*(I*s_*s_)**(-0.5)*I*2*s_, [0, 0.6, 1.2, 2.5, mp.inf]) for j in range(3)])
c = lambda u: mp.exp(I*pi/4)*u**(-0.5)
for tau in (mp.mpc(0.4, -0.7), mp.mpc(-0.3, -0.9), mp.mpc(-0.8, -0.4)):
    G = Gexp(tau)
    rep(f'3. Theorem 36 at tau = {mp.nstr(tau, 3)}: |Eichler integral - explicit vector|', mp.norm(Eich(tau) - G), 1e-18)
    rep(f'   law below the axis: |G - c rho3 G(-1/tau) - N3|', mp.norm(G - c(tau)*(rho3*Gexp(-1/tau)) - N3(tau)), 1e-15)
    P = mp.exp(-pi*I*tau)      # nome of omega: q^{1/2} -> Q^{1/2}
    W = lambda X: mp.fsum((-1)**n*sgn(3*n + 1)*X**(n*(3*n + 2)) for n in range(-40, 40))
    rep(f'   omega°: 2 q^{{1/3}} (-P W(P)) = second component', abs(2*mp.exp(2*pi*I*tau/3)*(-P*W(P)) - G[1]), 1e-20)
    rep(f'   omega° at -q^(1/2): 2 q^{{1/3}} (+P W(-P)) = third component', abs(2*mp.exp(2*pi*I*tau/3)*(P*W(-P)) - G[2]), 1e-20)
# 4 exact series
L = 121
def mul(a, b):
    r = [0]*L
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:L - i]): r[i + j] += x*y
    return r
def inv(a):          # a[0] = 1
    r = [0]*L; r[0] = 1
    for n in range(1, L): r[n] = -sum(a[k]*r[n - k] for k in range(1, n + 1))
    return r
def mono(e, c=1):
    r = [0]*L
    if 0 <= e < L: r[e] = c
    return r
add = lambda a, b: [x + y for x, y in zip(a, b)]
pochs = [mono(0)]                                     # (-q;q)_n, n = 0..L
for n in range(L): pochs.append(mul(pochs[-1], add(mono(0), mono(n + 1))))
inv_p = [inv(p) for p in pochs]
psi_a = [0]*L                                         # sum (-1)^n q^{n(n+1)/2}/(-q;q)_n
psi_b = [0]*L                                         # sum q^{n(3n+1)/2}(1 - q^{2n+1})
fsi = mono(0)                                         # f*(1/q) = 1 + sum_{n>=1} (-1)^{n+1} q^{n(n-1)/2}/(-q;q)_n
fst = mono(0)                                         # f*(q) = 1 + sum_{n>=1} (-1)^{n+1} q^n/(-q;q)_n
ff = [0]*L                                            # f(q) = sum q^{n^2}/(-q;q)_n^2
for n in range(L):
    psi_a = add(psi_a, mul(mono(n*(n + 1)//2, (-1)**n), inv_p[n]))
    psi_b = add(psi_b, add(mono(n*(3*n + 1)//2), mono(n*(3*n + 1)//2 + 2*n + 1, -1)))
    ff = add(ff, mul(mono(n*n), mul(inv_p[n], inv_p[n])))
    if n >= 1:
        fsi = add(fsi, mul(mono(n*(n - 1)//2, (-1)**(n + 1)), inv_p[n]))
        fst = add(fst, mul(mono(n, (-1)**(n + 1)), inv_p[n]))
rep('4. the two forms of psi agree to q^120 (number of differing coefficients)', sum(x != y for x, y in zip(psi_a, psi_b)), 0.5)
rep('4. f*(1/q) = 2 psi(q) to q^120 (number of differing coefficients)', sum(x != 2*y for x, y in zip(fsi, psi_a)), 0.5)
rep('4. f* = f inside the disc to q^120 (verified in v54, literature; number of differing coefficients)', sum(x != y for x, y in zip(fst, ff)), 0.5)
print('ALL OK' if ok_all else 'SOME FAILED')
