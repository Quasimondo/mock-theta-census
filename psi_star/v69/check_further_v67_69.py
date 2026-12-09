"""Further check of v67 (Lemmas P26, P27), v68 (Corollary J) and v69 (Lemmas P29 (b), P30) (Claude Opus, 9 Dec 2026).
The modular functions (Weber's f, f1, f2, theta_3, chi_0, Z, eta, the Rogers-Ramanujan pair, the generators v0, v1, u, u~)
are the definitions of my psi_star/v69/check_v67_69.py, taken from there by name; the rest is typed in here from the text.
Convention r^a = e^{pi i a tau} (R = e^{pi i u} in v67, v68)."""
import os, ast
from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, quad, log, diff, inf, matrix
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'check_v67_69.py')).read()
tree = ast.parse(src)
ns = {}
exec('from mpmath import mp, mpf, mpc, exp, pi, sqrt, fsum, quad, cosh, inf, diff, log, linspace\nmp.dps = 35\nI = mpc(0, 1)', ns)
for node in tree.body:
    if isinstance(node, ast.FunctionDef) and node.name in ('qp', 'ra', 'weber', 'th3', 'chi0', 'Zf', 'frakm', 'eta', 'gh', 'gens'):
        exec(compile(ast.Module([node], []), 'check_v67_69', 'exec'), ns)
exec("s1, s2 = mp.sin(pi/5), mp.sin(2*pi/5)\nS = mp.matrix([[s2, s1], [s1, -s2]])*2/sqrt(5)\nD = lambda F, t: diff(F, t)/(2*pi*I)", ns)
globals().update({k: ns[k] for k in ('qp', 'ra', 'weber', 'th3', 'chi0', 'Zf', 'frakm', 'eta', 'gh', 'gens', 'S', 'I')})
mp.dps = 30
ok_all = True
def rep(name, ok, val=''):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name + (f': {val}' if val != '' else ''), flush=True)
taus = [mpc(0.3, 0.8), mpc(-1.4, 0.6), mpc(2.3, 0.9)]
# ---------- v67 Lemma P26
S0 = lambda u: th3(u)*chi0(u)*weber(u)[0]**4                     # theta3 (f1^8 - f2^8)/f^4
sh = lambda u: ra(mpf(1)/6, u)*S0(u)
e = max(abs(S0(-1/u) + (-I*u)**0.5*S0(u)) for u in taus)
rep('v67 Lemma P26: S0(-1/u) = -(-iu)^{1/2} S0(u) at three u', e < mpf(10)**-25, mp.nstr(e, 3))
orbit = [I, 2 + I, -2 + I, -1/(2 + I), 2 - 1/(2 + I), -1/(-2 + I), 1/(-I + 2) - 2]
vals = [abs(sh(u)) for u in orbit]; ders = [abs(diff(sh, u)) for u in orbit]
rep('v67 Lemma P26: s^h = 0 at seven points of Gamma_theta i, with nonzero derivative (first order)', max(vals) < mpf(10)**-25 and min(ders) > mpf(10)**-6,
    f'max |s^h| {mp.nstr(max(vals), 3)}, min |s^h\'| {mp.nstr(min(ders), 3)}')
# no other zeros in the fundamental domain |Re u| <= 1, |u| >= 1, 0.5 <= Im u <= 4 (grid), and one zero near i by the argument principle
grid = [mpc(x/20, y/20) for x in range(-20, 21) for y in range(10, 81) if abs(mpc(x/20, y/20)) >= 1 and abs(mpc(x/20, y/20) - I) > 0.15]
mn = min(abs(S0(u)) for u in grid)
cnt = quad(lambda t: diff(S0, I + 0.1*exp(I*t))/S0(I + 0.1*exp(I*t))*0.1*I*exp(I*t), [0, pi/2, pi, 3*pi/2, 2*pi])/(2*pi*I)
rep('v67 Lemma P26: no zero of S0 on a grid of the fundamental domain away from i; one simple zero in |u - i| < 0.1', mn > mpf(10)**-3 and abs(cnt - 1) < mpf(10)**-12,
    f'min on the grid {mp.nstr(mn, 3)}, winding number {mp.nstr(cnt.real, 12)}')
# ---------- v67 Lemma P27
eps4, epsp4 = (1, 1, -1, -1), (1, -1, -1, 1)
def s0(t, K=60):
    terms = [t**(m*m)/qp(t*t, t*t, ) if False else None for m in range(0)]
    def pq(a, q, n):
        r = mpc(1)
        for j in range(n): r *= 1 - a*q**j
        return r
    terms = [t**(m*m)/pq(t*t, t*t, m) for m in range(K + 1)]
    tails = [fsum(terms[n + 1:]) for n in range(K)]
    return -fsum(eps4[n % 4]*t**(-(n*(n + 1)//2))*tails[n] for n in range(K - 10))
ok27 = True; worst = []
for rho in (mpf('0.5'), mpf('0.8'), mpf('0.93')):
    ep = log(1/rho)
    b1 = exp(2/ep); b2 = mpf(5)/4*(1 - rho)**-2*exp((1 + pi**2/12)/ep)
    for k in range(8):
        R = rho*exp(2*pi*I*(k + 0.37)/8)
        K = 60 if rho < 0.9 else 160
        a1 = abs(s0(R, K)); a2 = abs(qp(-R, R*R)*frakm(-R, 3000))
        ok27 &= a1 <= b1 and a2 <= b2; worst.append(max(a1/b1, a2/b2))
rep('v67 Lemma P27: |s0(R)| <= e^{2/eps} and |(-R;R^2) m(-R)| <= (5/4)(1 - rho)^{-2} e^{(1 + pi^2/12)/eps}, |R| = 0.5, 0.8, 0.93, eight arguments each',
    ok27, f'largest ratio to the bound {mp.nstr(max(worst), 3)}')
# ---------- v68 Corollary J
def om(q, M=120):
    s = mpc(0); p = 1 - q
    for n in range(M):
        s += q**(2*n*(n + 1))/p**2; p *= (1 - q**(2*n + 3))
    return s
F33 = lambda t: 2*ra(mpf(2)/3, t)*om(-ra(1, t))
k3 = -2*sqrt(3)*exp(-I*pi/4)
def g2(z, N=60): return fsum((n + mpf(1)/3)*exp(3*pi*I*(n + mpf(1)/3)**2*z) for n in range(-N, N))
def g2iv(v):           # g2(iv); g2(z) = (-iz)^{-3/2} g2(-1/z) (Lemma P8 of v54, third component)
    v = mpf(v); return g2(I*v) if v >= 1 else v**(-1.5)*g2(I/v)
N33 = lambda t: -k3*quad(lambda v: g2iv(v)*(I*v + t)**(-0.5)*I, [0, 0.25, 1, 4, inf])
e = max(abs(F33(t) + (-I*t)**(-0.5)*F33(-1/t) - N33(t)) for t in (mpc(0.3, 0.9), mpc(-0.2, 1.1)))
rep('v68 Corollary J: the law F33(tau) = -(-i tau)^{-1/2} F33(-1/tau) + N33(tau), from (W3), at two tau', e < mpf(10)**-20, mp.nstr(e, 3))
yJ = lambda t: th3(t)*chi0(t)*weber(t)[0]**(-16)
e = max(abs(E(Zf(t))*yJ(t) + (-I*t)**(-0.5)*E(Zf(-1/t))*yJ(-1/t)) for t in taus for E in (lambda z: 1, lambda z: z, lambda z: z*z + 1))
e2 = max(abs(yJ(t + 2) - exp(4*pi*I/3)*yJ(t)) for t in taus)
t9 = mpc(0, 9); lead = yJ(t9)/ra(mpf(2)/3, t9)
rep('v68 Corollary J: E(Z) theta3 chi0 f^{-16} satisfies the homogeneous law (E = 1, Z, Z^2 + 1) and is R^{2/3} times a power series (R^{-2/3} y -> 1)',
    e < mpf(10)**-20 and e2 < mpf(10)**-20 and abs(lead - 1) < mpf(10)**-8, f'{mp.nstr(e, 3)}, {mp.nstr(e2, 3)}, R^(-2/3) y at 9i = {mp.nstr(lead, 8)}')
okb = True; worst = []
for rho in (mpf('0.5'), mpf('0.8'), mpf('0.95')):
    ep = log(1/rho)
    for k in range(8):
        R = rho*exp(2*pi*I*(k + 0.37)/8); a = abs(om(-R, 400)); b = exp(2/ep)/(1 - rho)
        okb &= a <= b; worst.append(a/b)
rep('v68 Corollary J: |omega(-R)| <= (1 - |R|)^{-1} e^{2/eps}, |R| = 0.5, 0.8, 0.95', okb, f'largest ratio {mp.nstr(max(worst), 3)}')
# ---------- v69 Lemma P29 (b), Lemma P30
t = mpc(0, 9); v0, v1, u_, ut = gens(t)
c = [v0[0]/ra(-mpf(1)/120, t), v0[1]/ra(-mpf(49)/120, t), v1[0]/ra(-mpf(1)/120, t), v1[1]/ra(-mpf(49)/120, t)]
tgt = [1, -1, mpf(11)/60, mpf(1)/60]
rep('v69 Lemma P29 (b): a1(0) = 1, a2(0) = -1, b1(0) = 11/60, b2(0) = 1/60 (at tau = 9i)', max(abs(a - b) for a, b in zip(c, tgt)) < mpf(10)**-8,
    ', '.join(mp.nstr(x.real, 10) for x in c))
U = -matrix([[exp(22*pi*I/60), 0], [0, exp(-2*pi*I/60)]])*S
Ui = U**-1
okP = True; info = []
for w in (mpc(0, 3), mpc(0.4, 4), mpc(-0.3, 5)):
    tau = 1 - 1/w; qw = lambda a: exp(2*pi*I*a*w)
    kh = exp(-3*pi*I/8)*(-I*w)**0.5*sqrt(2)
    v0, v1, u_, ut = gens(tau)
    x = Ui*u_/kh; y = Ui*ut/kh
    r1 = abs(x[0]/(-18*qw(mpf(11)/60)) - 1); r2 = abs(x[1]/(-6*qw(-mpf(1)/60)) - 1)
    r3 = abs(y[0]/(-24*qw(mpf(11)/60)) - 1); r4 = abs(y[1]/qw(mpf(59)/60))
    qa = abs(qw(1))
    info.append((mp.nstr(w, 2), max(r1, r2, r3)/qa, r4))
A_ = [x[1] for x in info]; B_ = [x[2] for x in info]
okP = max(A_)/min(A_) < 1.05 and max(B_)/min(B_) < 1.05      # the O(q_w) and O(q_w^{59/60}) terms: the ratios are constants
info = [(a, mp.nstr(b, 4), mp.nstr(c, 4)) for a, b, c in info]
rep('v69 Lemma P30: u, u~ at tau = 1 - 1/w against kappa^ U (-18 q^{11/60}, -6 q^{-1/60}) and kappa^ U (-24 q^{11/60}, O(q^{59/60})), w = 3i, 0.4 + 4i, -0.3 + 5i',
    okP, f'(w, relative error / |q_w|, |second comp of u~| / |q_w^(59/60)|), constant in w: {info}')
rat_v = []; rat_d = []
for Y in (2, 4, 6, 8, 10):
    w = mpc(0.3, Y); tau = 1 - 1/w
    v0, v1, u_, ut = gens(tau)
    rat_v.append(max(mp.norm(v0), mp.norm(v1))/(abs(w)**0.5*exp(pi*Y/30)))
    rat_d.append(abs(v0[0]*v1[1] - v0[1]*v1[0])/(abs(w)*exp(-pi*Y/3)))
rep('v69 Lemma P30: |v0|, |v1| / (|w|^{1/2} e^{pi Y/30}) bounded and |det| / (|w| e^{-pi Y/3}) bounded below, Y = 2 ... 10',
    max(rat_v)/min(rat_v) < 3 and max(rat_d)/min(rat_d) < 3 and min(rat_d) > 0.01, f'{[mp.nstr(x, 4) for x in rat_v]}; {[mp.nstr(x, 4) for x in rat_d]}')
print('ALL OK' if ok_all else 'SOME FAILED')
