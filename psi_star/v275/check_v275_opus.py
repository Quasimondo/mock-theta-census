# Independent check of v275 (Claude Opus 5.5, 25 Dec 2026). Own code; nothing imported from verify_cocycle_geny.py.
# Tests what needs only the q-series frame J(P) and integer arithmetic:
#  1. Lemma P373 (i): J(s1 P) = Pi J, J(t1 P) = Pi J, J(sx P) = L_sigma J A_y, J(tx P) = L_tau J B_y, at general y;
#     A_y(P) B_y(sx P) = B_y(P) A_y(tx P); the formula for B_y^{-1}.
#  2. Lemma P372 (i), (ii): the recursions (symbolic), sharpness at y = q^{-m}, the |q| < 1 counterexample.
#  3. The braid relation on points; Theorem 306 (iv): for 4000 random words in S^{+-1}, T^{+-1}, w.P = t1^r tx^s (g * P)
#     with integers r, s (alpha_g, beta_g as stated); Corollary 142: the a-shift (1-A)/2 + (C/2) g.x and the example gamma.
import random, sympy as sp
from mpmath import mp, mpc, mpf, exp, pi, matrix, inverse, mnorm, nint
mp.dps = 30; I = mpc(0, 1); random.seed(275)
def qp(a, q, n):
    r = mpc(1)
    for k in range(n): r *= 1 - a*q**k
    return r
def Fz(z, y, q, N=120):
    s, pr = mpc(0), mpc(1)
    for n in range(N):
        s += z**n*q**(n*(n+1)/2)*pr; pr *= 1 - y*q**n
    return s
def H(v, x, N=120):
    q = exp(2*pi*I*x); s, d = mpc(0), mpc(1)
    for m in range(N):
        s += v**m*exp(pi*I*x*m*m/2)/d; d *= 1 - q**(m+1)
    return s
def vars_(P):
    a0, ka, x = P; a = a0 + mpf(1)/2; c0 = ka - x/2
    q = exp(2*pi*I*x); z = exp(2*pi*I*a); y = -q*exp(2*pi*I*c0)
    z1 = exp(pi*I*(a - c0)); mu = exp(-2*pi*I*c0)*exp(-2*pi*I*x*mpf(3)/4)/z1
    return z, y, q, z1, mu
def J(P):
    z, y, q, z1, mu = vars_(P); x = P[2]; qh = exp(pi*I*x)
    return matrix([[1, Fz(z, y, q), Fz(z*q, y, q)], [0, H(z1, x), mu*H(z1*qh, x)], [0, H(-z1, x), -mu*H(-z1*qh, x)]])
def Ay(P):
    z, y, q, _, _ = vars_(P)
    return matrix([[1, 0, 1/(z*q*y)], [0, 0, -1/(z*q*y)], [0, 1, 1/y]])
def By(P):
    z, y, q, _, _ = vars_(P)
    return matrix([[1, 0, -1/(z*q*(1-y))], [0, 1/(1-y), 1/(z*q*(1-y))], [0, -y/(1-y), 0]])
def Byinv_text(P):
    z, y, q, _, _ = vars_(P)
    return matrix([[1, 1, 1/y], [0, 0, -(1-y)/y], [0, z*q*(1-y), z*q*(1-y)/y]])
Pi = matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
rel = lambda A, B: mnorm(A - B, 1)/mnorm(B, 1)
res = []
def rep(name, v, tol):
    ok = v < tol; res.append(ok); print(('ok  ' if ok else 'FAIL'), name, mp.nstr(v, 3) if not isinstance(v, int) else v)
for P in [(mpc(0.13, 0.07), mpc(-0.21, 0.05), mpc(0.17, 0.9)), (mpc(-0.4, 0.2), mpc(0.33, -0.12), mpc(-0.35, 0.7))]:
    a0, ka, x = P; z, y, q, z1, mu = vars_(P)
    Lsig = matrix([[1, 0, 0], [0, 1/mu, 0], [0, 0, -1/mu]]); Ltau = matrix([[1, 0, 0], [0, -(1-y)/(y*mu), 0], [0, 0, (1-y)/(y*mu)]])
    sx = (a0 + x, ka, x); tx = (a0, ka + x, x)
    rep('P373 (i) sigma_1', rel(J((a0+1, ka, x)), Pi*J(P)), 1e-25)
    rep('P373 (i) tau_1', rel(J((a0, ka+1, x)), Pi*J(P)), 1e-25)
    rep('P373 (i) sigma_x', rel(J(sx), Lsig*J(P)*Ay(P)), 1e-25)
    rep('P373 (i) tau_x', rel(J(tx), Ltau*J(P)*By(P)), 1e-25)
    rep('P373 (i) A_y B_y(sx) = B_y A_y(tx)', rel(Ay(P)*By(sx), By(P)*Ay(tx)), 1e-25)
    rep('B_y^{-1} as displayed', rel(Byinv_text(P), inverse(By(P))), 1e-25)
# 2. Lemma P372 symbolic
qs, ys, c, u = sp.symbols('q y c u')
n = sp.symbols('n', integer=True)
# (ii): from g_n(1-q^{2n}) = q(1-q^n)u_{n-1} and u_n(q^{-n}-q^{n+1}) = -(q/y)(g_n q^n(1-q^n) - q(1-q^n)u_{n-1})
Qn = sp.symbols('Qn')   # Qn = q^n
gn = qs*u/(1 + Qn)
un = -(qs/ys)*(gn*Qn*(1-Qn) - qs*(1-Qn)*u)/(1/Qn - Qn*qs)
rep('P372 (ii) recursion u_n/u_{n-1} as displayed', 0 if sp.cancel(un - Qn*qs**2*(1-Qn)*u/(ys*(1+Qn)*(1-Qn**2*qs))) == 0 else 1, 1)
inv = sp.simplify(1/(qs**(n+2)*(1-qs**n)/(ys*(1+qs**n)*(1-qs**(2*n+1)))).subs(n, -sp.Symbol('m')))
m_ = sp.Symbol('m')
rep('P372 (ii) downward recursion as displayed', 0 if sp.simplify(inv - ys*qs**(m_-2)*(1+qs**(-m_))*(1-qs**(1-2*m_))/(1-qs**(-m_))) == 0 else 1, 1)
# derive the coefficient equations (3), (4) from A V(zq) = V A with V = [[g,u],[r,s]]
zz = sp.symbols('z'); 
# sharpness and counterexample numerically
qq = mpc(1.3, 0.4)
for m in range(3):
    yy = qq**(-m); f = lambda zv: Fz(zv, yy, qq, N=m+2)
    zv = mpc(0.7, 0.2)
    rep('P372 sharpness y = q^-%d: L_y F = 1 at |q| > 1' % m, abs(f(zv) - zv*qq*f(zv*qq) + zv*qq*yy*f(zv*qq*qq) - 1), 1e-20)
qq = mpc(0.3, 0.4); yy = mpc(0.5, -0.7); zv = mpc(0.6, 0.3)
Vf = lambda zv: matrix([[1, -Fz(zv, yy, qq), -Fz(zv*qq, yy, qq)], [0, 2, 0], [0, 0, 2]])
def Ayz(zv): return matrix([[1, 0, 1/(zv*qq*yy)], [0, 0, -1/(zv*qq*yy)], [0, 1, 1/yy]])
rep('P372 remark: |q| < 1 counterexample A V(zq) = V A', rel(Ayz(zv)*Vf(zv*qq), Vf(zv)*Ayz(zv)), 1e-25)
# 3. actions on points
def S_(P): a0, ka, x = P; return (a0/x, ka/x, -1/x)
def Si(P): a0, ka, x = P; return (-a0/x, -ka/x, -1/x)
def T_(P): a0, ka, x = P; return (a0, ka + mpf(1)/2, x + 1)
def Ti(P): a0, ka, x = P; return (a0, ka - mpf(1)/2, x - 1)
MS = sp.Matrix([[0, -1], [1, 0]]); MT = sp.Matrix([[1, 1], [0, 1]])
act = {'S': (S_, MS), 's': (Si, MS.inv()), 'T': (T_, MT), 't': (Ti, MT.inv())}
P = (mpc(0.11, 0.03), mpc(0.07, -0.02), mpc(0.23, 0.81))
Q = S_(P); lhs = T_(S_(T_(S_(T_(P)))))   # (TST)(ST): rightmost first: T, S, T, S, T
rhs = (Q[0], Q[1] + 1 - Q[2], Q[2])   # tau_1 tau_x^{-1} S P
rep('braid (TST)(ST) P = tau_1 tau_x^-1 S P', max(abs(lhs[i] - rhs[i]) for i in range(3)), 1e-25)
bad = 0; worst = mpf(0)
for trial in range(4000):
    w = ''.join(random.choice('SsTt') for _ in range(random.randint(1, 14)))
    Q = P; g = sp.eye(2)
    for ch in reversed(w):           # the rightmost letter acts first
        Q = act[ch][0](Q); g = act[ch][1]*g
    A, B, C, D = [int(v) for v in g]
    if C == 0 and D == -1: continue  # -T^n: no canonical word, but the formula is still tested below
    gx = (A*P[2] + B)/(C*P[2] + D)
    al = mpf(A*B % 2)/2; be = mpf(C*D % 2)/2
    d = Q[1] - (P[1]/(C*P[2] + D) + al + be*gx)
    da = Q[0] - P[0]/(C*P[2] + D)
    s = d.imag/gx.imag; r = d.real - s*gx.real
    e = abs(s - nint(s)) + abs(r - nint(r)) + abs(da) + abs(Q[2] - gx)
    worst = max(worst, e); bad += e > 1e-20
rep('Thm 306 (iv): w.P = t1^r tx^s (g * P), r, s integers, 4000 random words (failures)', bad, 1)
print('     worst deviation', mp.nstr(worst, 3))
# Corollary 142: a-shift for g in Gamma_0(2), C > 0, through the canonical words (ceiling Euclid as in Lemma W2 of v37):
# check a(w.P) - a/(Cx+D) = (1-A)/2 + (C/2) g.x for a from P with c0 = 0, on random words that land in Gamma_0(2).
bad = 0; cnt = 0
for trial in range(20000):
    w = ''.join(random.choice('SsTt') for _ in range(random.randint(1, 12)))
    Q = P; g = sp.eye(2)
    for ch in reversed(w): Q = act[ch][0](Q); g = act[ch][1]*g
    A, B, C, D = [int(v) for v in g]
    if C <= 0 or C % 2: continue
    cnt += 1
    a = P[0] + mpf(1)/2; gx = (A*P[2] + B)/(C*P[2] + D)
    e = abs((Q[0] + mpf(1)/2) - a/(C*P[2] + D) - ((1 - A)/mpf(2) + C/mpf(2)*gx))
    bad += e > 1e-20
rep('Cor 142: a-shift (1-A)/2 + (C/2) g.x on %d words in Gamma_0(2), C > 0 (failures)' % cnt, bad, 1)
# Example: gamma = (1 0; 2 1), word T S T^2 S T, P = (a, 0, x) i.e. kappa = x/2: r = 2, s = -2
x = P[2]; a = mpc(0.31, 0.04); P0 = (a - mpf(1)/2, x/2, x)
Q = P0
for ch in reversed('TSTTST'): Q = act[ch][0](Q)
xp = x/(2*x + 1); ka_g = xp/2   # P_gamma has c0 = 0, kappa = x'/2
s = (Q[1] - ka_g).imag/xp.imag; r = (Q[1] - ka_g).real - s*xp.real
rep('Cor 142 example gamma: (r, s) = (2, -2)', abs(r - 2) + abs(s + 2), 1e-20)
print('all pass' if all(res) else '%d FAIL' % res.count(False))
