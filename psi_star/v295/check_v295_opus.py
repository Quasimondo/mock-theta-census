#!/usr/bin/env python3
"""Independent check of addendum v295 (Claude Opus 5.5, 30 Dec 2026). Not using little_mu.py.
Definitions coded from the addendum's §0 (lmu-hat from the L27 transcription, Zwegers' mu, theta, h).
Tests: (ST) (1.45) for the transcribed lmu-hat; Lemma P422 (a), (b); Theorem 346 at several (X, Y);
Zwegers' law (Z) in the form used (with h by quadrature); Theorem 347 with mu(c) by quadrature, two Y;
Corollary 164; also the step mu(c) = h(1/2 - c)/2 and the identity of step 1 (Theorem 343 at a point)."""
import mpmath as mp
mp.mp.dps = 32
I, pi = mp.mpc(0, 1), mp.pi
ok_all = True
def rep(n, e, tol=mp.mpf(10)**-24):
    global ok_all; ok = e < tol; ok_all &= ok
    print(f"[{'PASS' if ok else 'FAIL'}] {n}  (err {mp.nstr(e,3)})")
def run(x):
    tau = -x; Q = mp.exp(2*pi*I*tau); Qp = lambda a: mp.exp(2*pi*I*tau*a)
    def pinf(a):
        r = mp.mpc(1); k = 0
        while True:
            t = a*Q**k; r *= 1-t; k += 1
            if abs(t) < mp.mpf(10)**-36 and k > 5: return r
    def pfin(a, n):  # (a;Q)_n, all integers n
        if n >= 0:
            r = mp.mpc(1)
            for k in range(n): r *= 1-a*Q**k
            return r
        return 1/pfin(a*Q**n, -n)
    QQ = pinf(Q)
    th = lambda X: pinf(X)*pinf(Q/X)
    def Nf(u):
        s = mp.mpc(0); j = 0
        while True:
            t = Q**(j*j)*u**j/pfin(Q, j); s += t; j += 1
            if abs(t) < mp.mpf(10)**-36 and j > 4: return s
    def sf(u):
        s = mp.mpc(0)
        for j in range(1, 40):
            for m in range(j):
                s += (-1)**(j+m)*u**m*Qp(mp.mpf(j*j+2*j*m-m*m+j-m-1)/2)/pfin(Q, j)
        return s
    def lmu(X, Y, K=40):
        num = sum(pfin(X, n)*(-1)**n*Q**(n*(n-1)//2)*Y**(-n) for n in range(-K, K+1))
        return I*Qp(-mp.mpf(1)/8)*num/(pinf(X)*QQ*th(Q*Y))
    def Aal(X, Y, K=40):
        S = sum((-1)**n*Q**(n*(n+1)//2)*Y**(-n)/(1-Q**(n+1)*X) for n in range(-K, K+1))
        return -I*Qp(-mp.mpf(1)/8)/(Y*QQ*th(1/Y))*S
    def vth(v, t):
        return mp.nsum(lambda k: mp.exp(pi*I*(k+0.5)**2*t+2*pi*I*(k+0.5)*(v+0.5)), [-mp.inf, mp.inf])
    def muZ(U, V, t, K=40):
        qq = mp.exp(2*pi*I*t)
        S = sum((-1)**n*mp.exp(pi*I*(n*n+n)*t+2*pi*I*n*V)/(1-qq**n*mp.exp(2*pi*I*U)) for n in range(-K, K+1))
        return mp.exp(pi*I*U)/vth(V, t)*S
    hf = lambda z, t: mp.quad(lambda s: mp.exp(pi*I*t*s*s-2*pi*z*s)/mp.cosh(pi*s), [-mp.inf, -2, 0, 2, mp.inf])
    mu = lambda c: mp.quad(lambda s: mp.exp(-pi*I*x*s*s+2*pi*c*s)/(1+mp.exp(2*pi*s)), [-mp.inf, -2, 0, 2, mp.inf])
    pts = [(mp.mpc('0.37', '0.21'), mp.mpc('-0.6', '0.45')), (mp.mpc('-1.3', '0.4'), mp.mpc('0.8', '-0.9')),
           (mp.mpc('2.1', '-0.7'), mp.mpc('0.3', '0.25'))]
    tag = f"x={mp.nstr(x,3)}"
    rep(f"{tag} (ST) for transcribed lmu", max(abs(Nf(X*Y)*lmu(X, Y)+X*Y*Nf(X*Y*Q)*lmu(X/Q, Y)-I*Qp(-mp.mpf(1)/8)) for X, Y in pts))
    rep(f"{tag} P422 (a)", max(abs(Aal(Q*X, Y)+Q*X*Y*Aal(X, Y)-I*Qp(-mp.mpf(1)/8)) for X, Y in pts))
    e = 0
    for X, Y in pts:
        V = mp.log(1/Y)/(2*pi*I)            # any branch: e^{2 pi i V} = 1/Y
        c = mp.log(-Q*X*Y)/(-2*pi*I)        # Q X Y = -e^{-2 pi i c}
        U = V+0.5-c
        e = max(e, abs(Aal(X, Y)-I*mp.exp(pi*I*c)*muZ(U, V, tau)))
        # another branch of V (V+1) and of c (c+1): A unchanged, check robustness
        e = max(e, abs(Aal(X, Y)-I*mp.exp(pi*I*(c+1))*muZ(V+1+0.5-(c+1), V+1, tau)))
    rep(f"{tag} P422 (b) (two branches)", e)
    rep(f"{tag} Thm 346", max(abs(QQ*lmu(X, Y)-(I*Qp(mp.mpf(3)/8)*sf(Q*X*Y)+Nf(Q*X*Y)*Aal(X, Y))) for X, Y in pts))
    # the remainder depends on XY only: compare two (X,Y) with the same product
    X1, Y1 = pts[0]; X2, Y2 = X1*mp.mpc('1.7', '0.3'), Y1/mp.mpc('1.7', '0.3')
    D = lambda X, Y: QQ*lmu(X, Y)-Nf(Q*X*Y)*Aal(X, Y)
    rep(f"{tag} Thm 346 remainder depends on XY only", abs(D(X1, Y1)-D(X2, Y2)))
    # (Z) and Theorem 347
    c = mp.mpc('0.23', '-0.17'); u = -mp.exp(-2*pi*I*c)
    ez = e7 = 0
    for Y in (mp.mpc('0.6', '0.5'), mp.mpc('-1.4', '0.3')):
        V = mp.log(1/Y)/(2*pi*I); U = V+0.5-c
        lhsZ = (-I*tau)**-0.5*mp.exp(pi*I*(U-V)**2/tau)*muZ(U/tau, V/tau, -1/tau)+muZ(U, V, tau)
        ez = max(ez, abs(lhsZ-hf(U-V, tau)/(2*I)))
        Mc = Nf(u)*mu(c)+I*Qp(mp.mpf(3)/8)*mp.exp(-pi*I*c)*sf(u)
        rhs = mp.exp(-pi*I*c)*QQ*lmu(u/(Q*Y), Y)+Nf(u)*I*(-I*tau)**-0.5*mp.exp(pi*I*(0.5-c)**2/tau)*muZ(U/tau, V/tau, -1/tau)
        e7 = max(e7, abs(Mc-rhs))
    rep(f"{tag} (Z) Zwegers' law in the form used", ez)
    rep(f"{tag} mu(c) = h(1/2-c)/2", abs(mu(c)-hf(0.5-c, tau)/2))
    rep(f"{tag} Thm 347 (two Y)", e7)
    m = lambda cc: mp.exp(pi*I*cc)*(Nf(-mp.exp(-2*pi*I*cc))*mu(cc)+I*Qp(mp.mpf(3)/8)*mp.exp(-pi*I*cc)*sf(-mp.exp(-2*pi*I*cc)))
    rep(f"{tag} Cor 164", abs(Nf(u)*m(c+x)+u*Nf(u*Q)*m(c)-I*Qp(-mp.mpf(1)/8)*QQ))
for x in (mp.mpc('0.3', '-0.8'), mp.mpc('-0.2', '-0.35')):
    run(x)
print('ALL', 'PASS' if ok_all else 'FAIL')
