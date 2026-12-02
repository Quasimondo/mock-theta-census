"""Independent spot check of addendum v92 (Claude Opus, 2 Dec 2026). Own code from the text; nothing from forms.py, m8.py,
structure.py. Numeric (40 digits, Q = 0.3 + 0.2i, zeta = 0.7 + 0.3i, x = 1.3 - 0.4i): Theorem 94 (a); (b) at k = 0, G^(-1) = M/2 with
G^ from the rule of v85; Theorem 95 (i) (at Q1 = 0.1 + 0.1i and 2400 digits, because of cancellation), (ii)-(iv); Theorem 96 (F(1) = M and the functional equation). Exact (integer series to Q^500):
Observation M8, P = -1/2 (Q)_inf sum_{a,b>=1} Q^{ab}/(Q)_{a+b-1}, with P from the cone sum.
Not checked: Theorem 95 (v), Lemma P69 and section 5 (Bailey pairs), F_3 at k = -1."""
from mpmath import mp, mpc, mpf, fsum, nstr, sqrt
mp.dps = 40
Q = mpc('0.3', '0.2'); Q4 = sqrt(sqrt(Q))
def qp(n, q=Q):
    r = mpc(1)
    for i in range(1, n + 1): r *= 1 - q**i
    return r
Qinf = qp(600)
poch = [qp(n) for n in range(400)]
Hi = lambda z: fsum((-z)**m*Q4**(m*m + 2*m)/poch[m] for m in range(150))
t = [fsum((-1)**j*Q**(j*(j + 1)//2)/poch[j] for j in range(k + 1, k + 120)) for k in range(100)]
Tt = lambda z: fsum(z**k*Q4**(-(k*k + 2*k))*t[k] for k in range(100))
C = lambda z: (Hi(-z)*Tt(z) + Hi(z)*Tt(-z))/2
zt = mpc('0.7', '0.3')
dbl = -Qinf*fsum(zt**(2*(a - 1))*Q**(a*b)/poch[a + b - 1] for a in range(1, 80) for b in range(a, 120) if abs(Q)**(a*b) > mpf(10)**-50)
print('Thm 94 (a): C(zeta) against the double sum:', nstr(abs(C(zt) - dbl), 3), f'  (|C| = {nstr(abs(C(zt)), 3)})')
frakM = Qinf*fsum(Q**(a*b)/poch[a + b - 1] for a in range(1, 120) for b in range(1, 120) if abs(Q)**(a*b) > mpf(10)**-50)
frakD = Qinf*fsum(Q**(a*a)/poch[2*a - 1] for a in range(1, 60))
Ghat = (Qinf*(-Q4*Hi(-1)/2 + Q4*Hi(1)/2))/2 - C(1)          # 1/2 [Hi(-1)((Q)Theta_r(1) - Tt(1)) + Hi(1)((Q)Theta_r(-1) - Tt(-1))], Theta_r(+-1) = -+Q^(1/4)/2
print('Thm 94 (b) at k = 0: G^(-1) = M/2:', nstr(abs(Ghat - frakM/2), 3), '  C(1) = -(M + D)/2:', nstr(abs(C(1) + (frakM + frakD)/2), 3))
qinf_part = lambda n: fsum(Q**((n + 1)*N)/poch[N] for N in range(n + 1))
def form_i(nmax=50, dps=2400):           # catastrophic cancellation (|Q|^(-n(n+1)) against a bracket of size |Q|^((n+1)^2)),
    with mp.workdps(dps):                # so this form is run at a smaller Q1 = 0.1 + 0.1i and 2400 digits, against M computed there
        q = mpc('0.1', '0.1'); P = [mpc(1)]
        for i in range(1, 3000): P.append(P[-1]*(1 - q**i))
        qi = P[-1]
        lhs = fsum(q**(-n*(n + 1))*(P[n] - qi*fsum(q**((n + 1)*N)/P[N] for N in range(n + 1))) for n in range(nmax))
    q = mpc('0.1', '0.1')
    M1 = qi*fsum(q**(a*b)/P[a + b - 1] for a in range(1, 60) for b in range(1, 60) if abs(q)**(a*b) > mpf(10)**-50)
    return abs(lhs - M1)
err_i = form_i()
w = lambda m: Qinf*Q**(m*m)/poch[m]**2
Phi = lambda L: fsum(Q**(-n*(n + 1))*poch[n] for n in range(L + 1))
f_ii = fsum(w(m)*Phi(m - 1) for m in range(1, 110))
h = lambda j: (-1)**j*Q**(-(j*(j + 1)//2))/poch[j]
D = lambda j: fsum(Q**(A*(j + 1))/(1 - Q**A) for A in range(j + 1, 400))
f_iii = fsum(h(j)*D(j) for j in range(0, 60))
H = lambda k: fsum(h(j) for j in range(k + 1))
f_iv = fsum(Q**(A*A)*(1 + Q**A)/(1 - Q**A)*H(A - 1) for A in range(1, 60))
print('Thm 95 (i) at Q1, (ii)-(iv) at Q, against M:', [nstr(err_i, 3)] + [nstr(abs(f - frakM), 3) for f in (f_ii, f_iii, f_iv)], ' sum of w_m - 1:', nstr(abs(fsum(w(m) for m in range(0, 60)) - 1), 3))
poch += [qp(n) for n in range(400, 700)]
def F(x): return fsum(x**(a - b)*Q**(a*b)*Qinf/poch[a + b - 1] for a in range(1, 300) for b in range(1, 300) if abs(Q)**(a*b)*abs(x)**(a - b) > mpf(10)**-60)   # converges for |Q| < |x| < 1/|Q|; here 1 < |x| < 1/|Q|^2, so x and xQ both lie inside
def qpinf(y): 
    r = mpc(1)
    for i in range(400): r *= 1 - y*Q**i
    return r
x = mpc('1.3', '-0.4')
rhs = Q*x*x*F(x) + Q*x*Qinf*(1/qpinf(1/x) - 1/qpinf(x*Q))
print('Thm 96: F(1) = M:', nstr(abs(F(mpc(1)) - frakM), 3), '  F(xQ) = Q x^2 F(x) + Q x (Q)[1/(1/x;Q) - 1/(xQ;Q)]:', nstr(abs(F(x*Q) - rhs), 3))
# exact: M8 to Q^N
N = 500
def poly_mul(a, b):
    c = [0]*(N + 1)
    for i, u in enumerate(a):
        if u:
            for j in range(N + 1 - i): c[i + j] += u*b[j]
    return c
inv_poch = [[1] + [0]*N]
for n in range(1, 2*N):
    prev = inv_poch[-1][:]
    if n <= N:
        for k in range(n, N + 1): prev[k] += prev[k - n]
    inv_poch.append(prev)
S = [0]*(N + 1)
for a in range(1, N + 1):
    for b in range(1, N + 1):
        if a*b > N: break
        ip = inv_poch[a + b - 1]
        for k in range(N + 1 - a*b): S[k + a*b] += ip[k]
qinf = [1] + [0]*N
for i in range(1, N + 1):
    for k in range(N, i - 1, -1): qinf[k] -= qinf[k - i]
Mser = poly_mul(qinf, S)
Pser2 = [0]*(N + 1)                       # 2P from the cone sum
for n_ in range(-40, 41):
    for nu in range(-60, 61):
        X, Y = abs(10*n_ + 3), abs(6*nu + 1)
        if X > Y: continue
        e = (3*nu*nu + nu)//2 - (5*n_*n_ + 3*n_)//2
        if 0 <= e <= N: Pser2[e] += (2 if X < Y else 1)*(-1)**((n_ + nu) % 2)
print(f'Observation M8 exactly to Q^{N}: 2P = -M:', Pser2 == [-v for v in Mser])
