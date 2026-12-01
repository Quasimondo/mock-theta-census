"""Independent spot check of addendum v84 (Claude Opus, 1 Dec 2026): the parts without integrals. Own code (Appell-Lerch m and
the Borel sums of psi_star/v82/check_v79_82.py, also own code). Checks: (P) S_B(nu) - S_B(nu') is invariant under nu -> nu B, nu -> 1/nu;
Lemma P52 (a), (b), (c); Theorem 85 (b) as an identity, 1/4 Pi^6 J_B = 1/4 s^h f2^8/(f^8 + f1^8), with s^h = -8 eps(-R) (v82, Theorem 80);
the pair's Borel sums: the differences g_{-1} - g_{-R}, g_R - g_{-R} against eps (Theorem 80 / P52 (b)).
Not checked: Theorems 83, 84 (they need the integrals and the law), Theorem 85 (c), the asymptotics at the cusp."""
import io, contextlib, sys
with contextlib.redirect_stdout(io.StringIO()):
    sys.argv = ['x']; exec(open('../v82/check_v79_82.py').read().split("B, s, nu = ")[0])
def S(nu, B, N=80): return fsum(nu*B**n/(1 - nu*B**n)**2 for n in range(-N, N + 1))
B = mpc('0.3', '0.25'); nu1, nu2 = mpc('0.6', '-0.9'), mpc('-1.2', '0.3')
print('(P) S(nu B) - S(nu):', nstr(abs(S(nu1*B, B) - S(nu1, B)), 3), '  S(1/nu) - S(nu):', nstr(abs(S(1/nu1, B) - S(nu1, B)), 3))
JB = qp(B, B)
print('P52 (a) m(1,B,nu) - m(1,B,nu\') = [S(nu\') - S(nu)]/J^3:', nstr(abs(m_AL(1, B, nu1) - m_AL(1, B, nu2) - (S(nu2, B) - S(nu1, B))/JB**3), 3))
u = mpc('0.3', '0.45'); R = mp.exp(mp.pi*1j*u); B2 = R*R; Pi = qp(-R, B2); J2 = qp(B2, B2)   # nome R = e^{pi i u}
eps = lambda nu: (m_AL(1, B2, nu) - frakm(B2))/Pi**2 + Pi**6*J2/8          # Theorem 80 (v82)
for nu in (mpc(-1), R, -R, nu1):
    alt = (S(-1, B2)/2 + S(R, B2)/2 - S(nu, B2))/(Pi**2*J2**3)
    print(f'P52 (b) eps(nu) at nu = {nstr(nu, 4)}:', nstr(abs(eps(nu) - alt), 3))
Q = mpc('0.25', '0.2'); sq = mp.sqrt(Q); JQ = qp(Q, Q); psiQ = qp(Q*Q, Q*Q)/qp(Q, Q*Q)
cQ = JQ**3/(4*psiQ**2); TQ = lambda x: jj(x, Q)/jj(-x, Q)
th = lambda s: fsum(s**(n*n) for n in range(-40, 41)); chat = (th(sq)**4 + th(-sq)**4)/2/(4*JQ**3)
for mu in (sq, -sq, mpc(-1), nu1):
    d = chat - cQ*TQ(-mu)**2
    alt = (S(sq, Q)/2 + S(-sq, Q)/2 - S(mu, Q))/JQ**3
    print(f'P52 (c) delta(mu) at mu = {nstr(mu, 4)}:', nstr(abs(d - alt), 3), ' (delta =', nstr(d, 4), ')')
psiB = qp(B2*B2, B2*B2)/qp(B2, B2*B2); cB = J2**3/(4*psiB**2); TB = lambda x: jj(x, B2)/jj(-x, B2)
print('consistency of the two forms of eps: eps(nu) = Pi^6 J/8 - c_B T_B(-nu)^2/Pi^2 at nu1:', nstr(abs(eps(nu1) - (Pi**6*J2/8 - cB*TB(-nu1)**2/Pi**2)), 3))
sh = -8*eps(-R)
w = 1/(1 - u); p = mp.exp(mp.pi*1j*w)                                      # the cusp variable: u = 1 - 1/w
weber = 16*p*qp(-p*p, p*p)**8/(qp(-p, p*p)**8 + qp(p, p*p)**8)              # f2(w)^8/(f(w)^8 + f1(w)^8)
print(f'Thm 85 (b) at u = {complex(u)}, w = {complex(w):.4f}: 1/4 Pi^6 J_B = 1/4 s^h f2(w)^8/(f(w)^8 + f1(w)^8):', nstr(abs(Pi**6*J2/4 - sh*weber/4), 3), ' (|Pi^6 J/4| =', nstr(abs(Pi**6*J2/4), 3), ')')
d1 = (g(mpc(-1), B2, R, mpc(-1)) - g(mpc(-1), B2, R, -R), g(-1/B2, B2, R, mpc(-1)) - g(-1/B2, B2, R, -R))
d2 = (g(mpc(-1), B2, R, R) - g(mpc(-1), B2, R, -R), g(-1/B2, B2, R, R) - g(-1/B2, B2, R, -R))
G_minus_gfix = tuple((x + y)/2 for x, y in zip(d1, d2))                   # G - g_{-R} if G = (g_{-1} + g_R)/2
print('Thm 85 (a): (g_-1 - G) + (g_R - G) = 0 by construction; the ratio (g_-1 - g_-R)/(g_R - g_-R) per component:',
      nstr(d1[0]/d2[0], 10), nstr(d1[1]/d2[1], 10), '; [eps(-1) - eps(-R)]/[eps(R) - eps(-R)] =', nstr((eps(-1) - eps(-R))/(eps(R) - eps(-R)), 10))
