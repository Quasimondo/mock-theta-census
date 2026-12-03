"""Independent spot check of addendum v108 (Claude Opus, 3 Dec 2026). Own code from the text; nothing from intertwine.py.
Observation M16: m(z) W1 = W2 m(-1/z) and m(z + 1) = D2 m(z) D1^-1, with the 6 x 2 matrix m built from the theta tables of v106
(Theorems 116, 117: (Q)inf A*, (Q)inf B* as combinations of f(a)), at 45 digits and three z. Controls: W2 transposed in the wrong
order of components (a permutation), and the sign eps_a dropped, must fail. Not checked: the derivation of (dagger) in §2."""
from mpmath import mp, mpf, mpc, exp, pi, cos, sqrt, nstr, matrix, expj
mp.dps = 45
e = lambda t: expj(2*pi*t)
def f(a, z):                                   # sum_s (-1)^s Q^{(35 s^2 + a s)/2}
    return sum((-1)**(s % 2)*e(z*mpf(35*s*s + a*s)/2) for s in range(-30, 31))
def qinf(z):
    q = e(z); r = mpc(1)
    for n in range(1, 400): r *= 1 - q**n
    return r
tabs = {(5, 3): ([(1, 0, 1), (1, 3, 29)], [(-1, 0, 15)]), (5, 1): ([(-1, 1, 15)], [(1, 0, 13), (-1, 2, 27)]),
        (1, 3): ([(-1, 0, 11), (1, 3, 31)], [(1, 1, 25)]), (1, 1): ([(1, 2, 25)], [(-1, -1, 3), (1, 0, 17)]),
        (3, 3): ([(1, 0, 9), (1, 1, 19)], [(-1, -1, 5)]), (3, 1): ([(-1, 0, 5)], [(1, 1, 23), (1, 3, 33)])}
comps2 = [(al, be) for al in (1, 3, 5) for be in (1, 3)]
comps1 = [(3, 1), (1, 1)]
Qk = lambda k, a: mpf(a[0]**2)/(8*(2*k + 3)) - mpf(a[1]**2)/(8*(2*k + 1))
def Wm(k, comps):
    p, pp = 2*k + 3, 2*k + 1
    W = matrix(len(comps), len(comps))
    for i, (a1, b1) in enumerate(comps):
        for j, (a2, b2) in enumerate(comps):
            W[i, j] = 4/sqrt(p*pp)*cos(pi*a1*a2/(2*p))*cos(pi*b1*b2/(2*pp))
    return W
W1, W2 = Wm(1, comps1), Wm(2, comps2)
D = lambda k, comps: mp.diag([e(-Qk(k, a)) for a in comps])
def m(z, eps_on=True):
    qi = qinf(z); M = matrix(6, 2)
    for i, a in enumerate(comps2):
        eps = (-1 if a[0] == 5 else 1) if eps_on else 1
        A = sum(sg*e(z*ex)*f(av, z) for sg, ex, av in tabs[a][0])/qi
        B = sum(sg*e(z*ex)*f(av, z) for sg, ex, av in tabs[a][1])/qi
        M[i, 0] = -eps*e((Qk(1, (3, 1)) - Qk(2, a))*z)*A
        M[i, 1] = -eps*e((Qk(1, (1, 1)) + 1 - Qk(2, a))*z)*B
    return M
print('|W1^2 - 1| =', nstr(mp.norm(W1*W1 - mp.eye(2)), 3), ' |W2^2 - 1| =', nstr(mp.norm(W2*W2 - mp.eye(6)), 3))
perm = [1, 0, 3, 2, 5, 4]
P = matrix(6, 6)
for i, j in enumerate(perm): P[i, j] = 1
for z in [mpc('0.13', '1.05'), mpc('-0.31', '0.92'), mpc('0.47', '0.88')]:
    mz, mi = m(z), m(-1/z)
    S = mp.norm(mz*W1 - W2*mi); T = mp.norm(m(z + 1) - D(2, comps2)*mz*D(1, comps1)**-1)
    c1 = mp.norm(mz*W1 - (P*W2)*mi)
    c2 = mp.norm(m(z, False)*W1 - W2*m(-1/z, False))
    print(f'z = {nstr(z, 3)}: |m(z) W1 - W2 m(-1/z)| = {nstr(S, 3)} (|m| = {nstr(mp.norm(mz), 3)}); |m(z+1) - D2 m D1^-1| = {nstr(T, 3)};'
          f'  controls: rows of W2 permuted {nstr(c1, 3)}, eps dropped {nstr(c2, 3)}')
