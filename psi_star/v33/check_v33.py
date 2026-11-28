# Independent check of addendum-v33 (Claude Opus, own code; S, S^c, frames from ../v31/check_v31*.py). Run after check_v33_exact.py.
# numerical parts: (4) Theorem 24 (i) along the Euclid word, own S, S^c (double precision) and own frames, Delta, C_T (mpmath);
# (5) Proposition T to order 3: Taylor coefficients of Omega_gamma at 0 from a circle, the trivial series by truncated power-series arithmetic.
import os, sys, numpy as np, mpmath as mp, warnings
warnings.filterwarnings('ignore')
D = os.path.dirname(os.path.abspath(__file__)); V31 = os.path.join(D, '..', 'v31') if os.path.exists(os.path.join(D, '..', 'v31')) else D
exec(open(os.path.join(V31, 'check_v31.py')).read().split("def mx(M)")[0])
mpS, mpSc = S, Sc
exec(open(os.path.join(V31, 'check_v31_np.py')).read().split("print('(3)")[0])
sys.path.insert(0, D); from check_v33_exact import word
tomp = lambda M: mp.matrix([[mp.mpc(complex(M[i, j])) for j in range(3)] for i in range(3)])
CT = mp.matrix([[1, 0, 0], [0, (1+1j)/2, (1-1j)/2], [0, (1-1j)/2, (1+1j)/2]]); E = mp.diag([1, 1, -1])
def act(g, P):
    (A, B), (C, Dd) = g; a, x = P; den = C*x + Dd; return (a/den, (A*x + B)/den)
def Delt(P): dl = frames(mp.mpc(P[0]), mp.mpc(P[1]))[2]; return mp.diag([1, dl, dl])
print('(4) Theorem 24 (i): max|J(g.P) - Lambda_g J(P) Omega_g|, Omega_g = prod S(P_j)^-1 S^c(P_j\'), Lambda_g = C_T^{n_k} D_k ... D_1 C_T^{n_0}')
for g in (((3, 2), (4, 3)), ((5, 2), (12, 5)), ((17, 5), (44, 13))):
    W, last = word(g); n0 = last[1]; steps = [(w[0], w[1]) for w in reversed(W)]   # inner to outer: (n_j, m_j), j = 1..k
    for P0 in ((0.3, 0.3+0.25j), (0.25+0.1j, -0.2+0.4j)):
        P = (P0[0], P0[1] + n0); Om = mp.eye(3); Lam = CT**n0
        for nj, mj in steps:
            Pp = act(((-1, 0), (2*mj, -1)), P)
            Om = Om*tomp(np.linalg.inv(S(*P))@Sc(*Pp))
            Lam = mp.diag([1, 1, 1])*(Delt(Pp)**-1*E**mj*Delt(P))*Lam
            Lam = CT**nj*Lam
            P = (Pp[0], Pp[1] + nj)
        gP = act(g, P0); assert abs(complex(gP[1]) - complex(P[1])) < 1e-12 and abs(complex(gP[0]) - complex(P[0])) < 1e-12
        J0 = frames(mp.mpc(P0[0]), mp.mpc(P0[1]))[0]; J1 = frames(mp.mpc(gP[0]), mp.mpc(gP[1]))[0]
        r = J1 - Lam*J0*Om
        print(f'  g = {g}, word T^{n0} then {steps}, (a, x) = {P0}: {mp.nstr(max(abs(r[i, j]) for i in range(3) for j in range(3)),2)}  (|J(g.P)| {mp.nstr(max(abs(J1[i, j]) for i in range(3) for j in range(3)),3)})', flush=True)
print('(5) Proposition T at a = 0.3 + 0.4i, orders 0..3')
K = 4; a = 0.3 + 0.4j; z = np.exp(2j*pi*a)
def smul(A, B): return np.array([sum(A[i]*B[k-i] for i in range(k+1)) for k in range(K)])
def sexp(A):                                   # exp of a series with A[0] arbitrary
    R = np.zeros(K, complex); R[0] = 1; B = A.copy(); B[0] = 0; term = R.copy()
    for m in range(1, K): term = smul(term, B)/m; R = R + term
    return np.exp(A[0])*R
X = np.zeros(K, complex); X[1] = 1
inv12 = np.array([(-2.0)**k for k in range(K)], complex)          # 1/(1+2x)
Xp = smul(X, inv12)                                                 # x' = x/(1+2x)
def Fser(Zs, Y, shift=False, N=70):            # sum_n Z(x)^n prod_{j<=n} (e^{2 pi i j y} + e^{4 pi i j y}) [* e^{2 pi i n y} if shift], all as series in x
    tot = np.zeros(K, complex); Pn = np.zeros(K, complex); Pn[0] = 1; Zn = Pn.copy()
    for nn in range(N):
        if nn:
            Pn = smul(Pn, sexp(2j*pi*nn*Y) + sexp(4j*pi*nn*Y)); Zn = smul(Zn, Zs)
        tot = tot + smul(Zn, smul(Pn, sexp(2j*pi*nn*Y)) if shift else Pn)
    return tot
Zc = np.zeros(K, complex); Zc[0] = z
Zp = z*sexp(-4j*pi*a*Xp)                                            # z' = z e^{-4 pi i a x/(1+2x)}
F_z, F_zq = Fser(Zc, X), Fser(Zc, X, True); F_zp, F_zpqp = Fser(Zp, Xp), Fser(Zp, Xp, True)
def O3(a, x): ap, xp = gam(a, x); return np.linalg.inv(S(a, x + 1))@Sc(ap, xp - 1)
r, N = 0.15, 32; xs = [r*np.exp(2j*pi*(k + 0.5)/N) for k in range(N)]; Os = [O3(a, x) for x in xs]
Oc = [sum(O*x**(-k) for O, x in zip(Os, xs))/N for k in range(K)]
ser = lambda i, j: np.array([Oc[k][i, j] for k in range(K)])
res2 = F_zp - ser(0, 1) - smul(F_z, ser(1, 1)) - smul(F_zq, ser(2, 1))
res3 = F_zpqp - ser(0, 2) - smul(F_z, ser(1, 2)) - smul(F_zq, ser(2, 2))
for k in range(K): print(f'  order {k}: {abs(res2[k]):.1e}  {abs(res3[k]):.1e}   (size of [x^k] F(z\';x\') {abs(F_zp[k]):.3g})')
print(f'  order 0 in closed form: |(1 - 2z) Om12(0) - 1 + Om22(0) + Om32(0)| = {abs((1 - 2*z)*Oc[0][0,1] - 1 + Oc[0][1,1] + Oc[0][2,1]):.1e}')
