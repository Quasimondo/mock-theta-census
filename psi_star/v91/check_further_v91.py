"""Further check of addendum v91 (Claude Opus, 9 Dec 2026): Proposition W, which needs no integrals (the first check,
check_v91.py, left it out), and the two residues of the sums used in the proof of Theorem 93. Own code from the text; nothing
from two_variables.py. 40 digits.
Not checked here: Theorem 93 itself (its residue formula contains the integrals K_y[n_P])."""
from mpmath import mp, mpc, mpf, fsum, nstr, matrix, lu_solve
mp.dps = 40
ok = True
def rep(name, err, scale, tol=mpf(10)**-28):
    global ok
    good = err <= tol*max(1, scale); ok &= good
    print(f'{name}: {nstr(err, 3)}  (size {nstr(scale, 3)})  {"ok" if good else "FAIL"}')
def qp(a, q, n=None):
    r = mpc(1); x = mpc(a); k = 0
    while (n is None and abs(x) > mpf(10)**-50) or (n is not None and k < n):
        r *= 1 - x; x *= q; k += 1
    return r
def jj(x, q): return qp(x, q)*qp(q/x, q)*qp(q, q)
# Proposition W
for Q, E, C in ((mpc('0.3', '0.25'), mpc('1.5', '-0.8'), mpc('0.7', '-0.4')), (mpc('-0.2', '0.4'), mpc('-0.6', '1.3'), mpc('-1.1', '0.3'))):
    K1, K2 = 70, 400                               # k from -K2 to K1
    zk = lambda k: C*Q**k
    basis = []
    for init in ((1, 0), (0, 1)):                   # (r_{-1}, r_0)
        r = {-1: mpc(init[0]), 0: mpc(init[1])}
        for k in range(1, K1 + 1): r[k] = zk(k)*(r[k - 1] + E*r[k - 2])
        for k in range(0, -K2 + 1, -1): r[k - 2] = (r[k]/zk(k) - r[k - 1])/E
        basis.append(r)
    ks = sorted(basis[0])
    S = [fsum(b[k] for k in ks) for b in basis]
    tail = max(abs(basis[0][ks[0]]), abs(basis[1][ks[0]]), abs(basis[0][ks[-1]]), abs(basis[1][ks[-1]]))
    print(f'Prop. W, Q = {nstr(Q, 2)}, |E| = {nstr(abs(E), 3)}: largest end term of the two basis sequences {nstr(tail, 3)} (absolute convergence)')
    rr = {k: S[1]*basis[0][k] - S[0]*basis[1][k] for k in ks}      # sum r_k = 0
    rep('  sum r_k of the combination', abs(fsum(rr.values())), max(abs(v) for v in rr.values()))
    U = lambda z: fsum(rr[k]/(z - zk(k)) for k in ks)
    LE = lambda f, z: f(z) - (z/Q)*f(z/Q) - E*(z/Q**2)*f(z/Q**2)
    for z in (mpc('0.37', '0.61'), mpc('-2.3', '1.4')):
        u = U(z); rep(f'  L_E U at z = {nstr(z, 2)}', abs(LE(U, z)), abs(u))
    # without the condition: L_E U_b = -(1+E) sum r_k for each basis sequence
    Ub = lambda z: fsum(basis[0][k]/(z - zk(k)) for k in ks)
    z = mpc('0.37', '0.61')
    rep('  L_E U for a basis sequence against -(1+E) sum r_k', abs(LE(Ub, z) + (1 + E)*S[0]), abs(S[0]))
# Theorem 93, the residues used in its proof: (mu - 1) f_mu(z) -> n_Q(z)/(-E;Q)_inf at mu = 1 (Theorem 78 sums of (E_{Q,E}))
def phi(xi, B, s, Jn=90): return -fsum(B**(j*(j + 1)//2)*s**j/(qp(B, B, j)*(1 - xi*B**(j - 1))) for j in range(Jn))/qp(-s, B)
def gsum(z, nu, B, s, N=45): return fsum(phi(nu*B**(-n), B, s)/jj(-nu*B**(-n)*z, B) for n in range(-N, N + 1))/z
def nflat(z, B, s): return fsum(s**j*B**(j*j)*z**(-j)/qp(B, B, j) for j in range(70))/jj(-z, B)
for B, s, z in ((mpc('0.3', '0.25'), mpc('0.4', '-0.7'), mpc('0.7', '-0.4')), (mpc('-0.15', '0.35'), mpc('-1.6', '0.5'), mpc('1.07', '0.73'))):
    res = []
    for e in (mpf(10)**-18, mpf(10)**-19):
        mu = 1 + e*mpc('0.6', '0.8')
        res.append((mu - 1)*gsum(z, mu, B, s))
    target = nflat(z, B, s)/qp(-s, B)
    rep(f'Thm 93 proof: Res_(mu=1) of the sum, (B, s) = ({nstr(B, 2)}, {nstr(s, 2)})', abs(res[1] - target), abs(target), mpf(10)**-17)
print('ALL OK' if ok else 'SOME FAILED')
