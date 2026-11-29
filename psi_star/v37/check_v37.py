# Spot check of addendum v37 (Claude Opus, own code): (1) Lemma W2 exactly; (2) Theorem 29 (i) at two points with the general-y
# frames, W = R S_y and Lambda_S = K^-1 Delta_y of ../v34/check_v34_36.py; (3) Theorem 30 (i) on one pair, with the Gamma_0(2)
# cocycle of ../v33/check_v33.py (y = -q).
import os, sys, random, mpmath as mp
D = os.path.dirname(os.path.abspath(__file__)); R = os.path.join(D, '..')
def mul(A, B): return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]], [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
def word(g):
    """g = T^{n_k} S ... S T^{n_0}; returns [n_k, ..., n_1, n_0]"""
    (A, B), (C, Dd) = g; ns = []
    while C != 0:
        n = -((-A)//C); ns.append(n); A, B, C, Dd = C, Dd, n*C - A, n*Dd - B
    assert A == 1 and Dd == 1, (A, Dd)
    ns.append(B); return ns
print('(1) Lemma W2, exact: g with 1 <= C <= 60, D in [-2C, 2C], two (A, B) each')
from fractions import Fraction as Fr
from math import gcd
cnt = bad = 0; random.seed(2)
for C in range(1, 61):
    for Dd in range(-2*C, 2*C + 1):
        if gcd(C, Dd) != 1: continue
        A0 = pow(Dd, -1, C) if C > 1 else 0; B0 = (A0*Dd - 1)//C
        for k in (0, 3):
            A, B = A0 + k*C, B0 + k*Dd; assert A*Dd - B*C == 1
            ns = word(((A, B), (C, Dd)))
            M = [[1, ns[-1]], [0, 1]]; parts = [M]
            for n in reversed(ns[:-1]): M = mul([[1, n], [0, 1]], mul([[0, -1], [1, 0]], M)); parts.append(M)
            if M != [[A, B], [C, Dd]]: bad += 1
            for j, n in enumerate(reversed(ns[1:-1])):
                if n < 1: bad += 1
            for x in (Fr(-Dd, C) + Fr(1, 10**6), Fr(-Dd, C) + Fr(7, 3), Fr(10**5)):
                for P in parts[:-1]:                     # the partial products g_j at which an S is applied
                    if not (P[0][0]*x + P[0][1] > 0 and P[1][0]*x + P[1][1] > 0): bad += 1
            cnt += 1
print(f'  {cnt} matrices: words reproduce g, n_j >= 1 inside, all partial forms positive at three x > -D/C; failures = {bad}')
print('(2) Theorem 29 (i), 20 digits')
exec(open(os.path.join(R, 'v34', 'check_v34_36.py')).read().split("pts = [")[0])
CT = mp.matrix([[1, 0, 0], [0, (1+1j)/2, (1-1j)/2], [0, (1-1j)/2, (1+1j)/2]])
def W(P): return Rm(P)*Sy(P)
def LamS(P): return Km(P)**-1*Dy(P)
for g, P0 in ((((1, 0), (2, 1)), Pt(0.3+0.05j, 0, 0.3+0.6j)), (((1, 0), (3, 1)), Pt(0.4, 0.07+0.03j, 0.3+0.6j))):
    ns = word(g); P = P0
    for _ in range(ns[-1]): P = Tmap(P)
    Om = mp.eye(3); Lam = CT**ns[-1]
    for n in reversed(ns[:-1]):
        Om = Om*W(P)**-1; Lam = LamS(P)*Lam; P = Smap(P)
        for _ in range(n): P = Tmap(P)
        Lam = CT**n*Lam
    r = frame(P) - Lam*frame(P0)*Om
    print(f'  g = {g}, word {ns}, a = {mp.nstr(P0.a,3)}, kappa = {mp.nstr(P0.kap,3)}, x = {mp.nstr(P0.x,3)}: {mp.nstr(mx(r),2)}  (|Omega| {mp.nstr(mx(Om),3)})', flush=True)
print('(3) Theorem 30 (i), y = -q, Gamma_0(2) words of v33: Omega_{g1 g2}(P) = Omega_{g2}(P) Omega_{g1}(g2 P)')
import numpy as np, warnings; warnings.filterwarnings('ignore')
V31 = os.path.join(R, 'v31'); exec(open(os.path.join(V31, 'check_v31_np.py')).read().split("print('(3)")[0])
sys.path.insert(0, os.path.join(R, 'v33')); from check_v33_exact import word as word2
def act(g, P):
    (A, B), (C, Dd) = g; a, x = P; den = C*x + Dd; return (a/den, (A*x + B)/den)
def Omg(g, P0):
    Wd, last = word2(g); P = (P0[0], P0[1] + last[1]); Om = np.eye(3)
    for nj, mj in [(w[0], w[1]) for w in reversed(Wd)]:
        Pp = act(((-1, 0), (2*mj, -1)), P); Om = Om@np.linalg.inv(S(*P))@Sc(*Pp); P = (Pp[0], Pp[1] + nj)
    return Om
g1, g2 = ((1, -2), (2, -3)), ((7, 5), (4, 3)); g12 = tuple(map(tuple, mul([list(r) for r in g1], [list(r) for r in g2])))
for P0 in ((0.3+0.05j, 0.3+0.25j), (0.3, 0.4-0.15j)):
    lhs = Omg(g12, P0); rhs = Omg(g2, P0)@Omg(g1, act(g2, P0))
    print(f'  g1 g2 = {g12}, P = {P0}: {mx(lhs - rhs)/mx(lhs):.1e} relative  (|Omega| {mx(lhs):.3g})', flush=True)
