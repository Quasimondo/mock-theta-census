"""Further check of addendum v39 (Claude Opus, 9 Dec 2026): Proposition T (ii) and the eigenvector in (iii), and Observation T, with the
kernel and kernel-free integrals and the continuation below the axis of my check_v38.py / check_v39.py (exec'd from there).
Proposition T (i) and the trace/determinant of E were already in check_v39.py; they are repeated here at a third tau."""
import os, mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'check_v39.py')).read().split("mx = lambda")[0])
mx = lambda X: max(abs(X[i, j]) for i in range(X.rows) for j in range(X.cols))
V = lambda t: mp.matrix([A1(t), t*A0(t)])
ok = True
for tau in (mp.mpc(0.6, -0.7), mp.mpc(-0.3, -0.9), mp.mpc(1.1, -0.5)):
    N, M = NM(tau); N1, M1 = NM(-1/tau); E_ = M*M1
    Rr, Rt = E(-tau), E(1/tau)
    rho = E(mp.mpf(3)/4)*tau**mp.mpf(-0.5)*E(-tau/6)*E(-1/(6*tau))
    detM = -(1/tau)*E(-4*tau/3)*E(-4/(3*tau))
    eT1 = mx(M*V(Rt) - rho*V(Rr))/mx(V(Rr))
    eT2 = abs(mp.det(M) - detM)/abs(detM)
    eT3 = mx(E_*V(Rr) - V(Rr))/mx(V(Rr))
    eTr = abs(E_[0, 0] + E_[1, 1]) + abs(mp.det(E_) + 1)
    one = mp.eye(2)
    W = N + M*N1
    eO1 = mx((one + E_)*W)/mx(W)
    # w_c = 3/4 N + 1/4 E N + 1/2 M N'; at -1/tau: w_c' = 3/4 N' + 1/4 E' N' + 1/2 M' N(tau), E' = M' M
    Ep = M1*M
    wc = 0.75*N + 0.25*E_*N + 0.5*M*N1
    wcp = 0.75*N1 + 0.25*Ep*N1 + 0.5*M1*N
    eO2 = mx(N + M*wcp - wc)/mx(wc)
    print(f'tau = {mp.nstr(tau, 3)}: Prop. T (i) {mp.nstr(eT1, 2)}, (ii) det M = -x R^(4/3) R~^(-4/3): {mp.nstr(eT2, 2)}, (iii) trace/det {mp.nstr(eTr, 2)}, E V(R) = V(R): {mp.nstr(eT3, 2)};  '
          f'Obs. T: (1 + E)(N + M N\') {mp.nstr(eO1, 2)} (|N + M N\'| = {mp.nstr(mx(W), 3)}), the law for w_c {mp.nstr(eO2, 2)}', flush=True)
    ok &= max(eT1, eT2, eT3, eTr, eO1, eO2) < mp.mpf(10)**-17
print('ALL OK' if ok else 'SOME FAILED')
