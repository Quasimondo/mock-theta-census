#!/usr/bin/env python3
"""Independent check of addendum v296 (Claude Opus 5.5, 30 Dec 2026); second_proof.py not used.
Definitions coded from §0 (as in my check of v295): lmu-hat from Definition 1 (the bilateral sum with
(X;Q)_n for n in Z, not the rewritten form), A, N, s.  Tests at two x:
 P423 (a) at |z|<1 and |z|>1; P423 (b) from the definition of lmu-hat; P423 (c), i = 0..7;
 Theorem 348 at three (X,Y), with the cone sum and N evaluated independently;
 Corollary 165 (a): (ST) at three (X,Y) (left side computed from the definition of lmu-hat);
 Corollary 165 (b): Theorem 343 at three u (as a check of the converse direction's conclusion);
 the exponent identity of the proof of Theorem 348 (exact, integer arithmetic)."""
import mpmath as mp
mp.mp.dps = 32
I, pi = mp.mpc(0, 1), mp.pi
ok_all = True
def rep(n, e, tol=mp.mpf(10)**-24):
    global ok_all; ok = e < tol; ok_all &= ok
    print(f"[{'PASS' if ok else 'FAIL'}] {n}  (err {mp.nstr(e,3)})")
ex = all((i*(i+1)+2*m*i-m*(m+1)) == (i*i+2*i*m-m*m+i-m-1)+1 for i in range(60) for m in range(i))
ex &= all(m*(2*i-m-1) >= 0 for i in range(60) for m in range(i))
print(f"[{'PASS' if ex else 'FAIL'}] exponent identity and m(2i-m-1) >= 0 for 0<=m<i<60"); ok_all &= ex
def run(x):
    tau = -x; Q = mp.exp(2*pi*I*tau); Qp = lambda a: mp.exp(2*pi*I*tau*a)
    tol = mp.mpf(10)**-36
    def pinf(a):
        r = mp.mpc(1); k = 0
        while True:
            t = a*Q**k; r *= 1-t; k += 1
            if abs(t) < tol and k > 5: return r
    def pfin(a, n):
        if n >= 0:
            r = mp.mpc(1)
            for k in range(n): r *= 1-a*Q**k
            return r
        return 1/pfin(a*Q**n, -n)
    QQ = pinf(Q); th = lambda X: pinf(X)*pinf(Q/X)
    def Nf(u):
        s = mp.mpc(0); j = 0
        while True:
            t = Q**(j*j)*u**j/pfin(Q, j); s += t; j += 1
            if abs(t) < tol and j > 4: return s
    def sf(u):
        return sum((-1)**(j+m)*u**m*Qp(mp.mpf(j*j+2*j*m-m*m+j-m-1)/2)/pfin(Q, j) for j in range(1, 40) for m in range(j))
    def lmu(X, Y, K=40):   # Definition 1: sum (X;Q)_n ... / (X;Q)_oo
        num = sum(pfin(X, n)*(-1)**n*Q**(n*(n-1)//2)*Y**(-n) for n in range(-K, K+1))
        return I*Qp(-mp.mpf(1)/8)*num/(pinf(X)*QQ*th(Q*Y))
    def Aal(X, Y, K=40):
        S = sum((-1)**n*Q**(n*(n+1)//2)*Y**(-n)/(1-Q**(n+1)*X) for n in range(-K, K+1))
        return -I*Qp(-mp.mpf(1)/8)/(Y*QQ*th(1/Y))*S
    tag = f"x={mp.nstr(x,3)}"
    c = lambda i: (-1)**i*Q**(i*(i+1)//2)/pfin(Q, i)
    e = 0
    for z in (mp.mpc('0.4', '0.3'), mp.mpc('3.7', '-2.2')/abs(Q)**0.5, mp.mpc('-1.9', '0.6')):
        e = max(e, abs(QQ/pinf(z) - sum(c(i)/(1-z*Q**i) for i in range(60))))
    rep(f"{tag} P423 (a), |z| < 1 and > 1", e)
    pts = [(mp.mpc('0.37', '0.21'), mp.mpc('-0.6', '0.45')), (mp.mpc('-1.3', '0.4'), mp.mpc('0.8', '-0.9')),
           (mp.mpc('2.1', '-0.7')/abs(Q), mp.mpc('0.3', '0.25'))]
    rep(f"{tag} P423 (b)", max(abs(QQ*lmu(X, Y) - sum(c(i)*Aal(X*Q**i, Y) for i in range(50))) for X, Y in pts))
    e = 0
    for X, Y in pts:
        u = Q*X*Y
        for i in range(8):
            rhs = (-u)**i*Q**(i*(i-1)//2)*Aal(X, Y) + I*Qp(-mp.mpf(1)/8)*sum((-u)**m*Q**(m*i-m*(m+1)//2) for m in range(i))
            e = max(e, abs(Aal(X*Q**i, Y)-rhs))
    rep(f"{tag} P423 (c), i = 0..7", e)
    rep(f"{tag} Theorem 348", max(abs(QQ*lmu(X, Y) - (I*Qp(mp.mpf(3)/8)*sf(Q*X*Y) + Nf(Q*X*Y)*Aal(X, Y))) for X, Y in pts))
    rep(f"{tag} Cor 165 (a) = (ST)", max(abs(Nf(X*Y)*lmu(X, Y) + X*Y*Nf(X*Y*Q)*lmu(X/Q, Y) - I*Qp(-mp.mpf(1)/8)) for X, Y in pts))
    rep(f"{tag} Theorem 343 (Cor 165 (b))", max(abs(Nf(u)*Nf(u*Q) + Qp(0.5)*(Nf(u)*sf(u*Q) + u*Nf(u*Q)*sf(u)) - QQ)
                                                for u in (mp.mpc('0.3', '0.7'), mp.mpc('-2.5', '1.1'), mp.mpc(0))))
for x in (mp.mpc('0.3', '-0.8'), mp.mpc('0.3', '-0.25')):
    run(x)
print('ALL', 'PASS' if ok_all else 'FAIL')
