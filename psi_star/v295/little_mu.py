#!/usr/bin/env python3
"""Addendum v295: the little mu-function of Shibukawa-Tsuchimi (arXiv:2603.03693) and the
second solution M(c) of Lemma P419 (v293).  mpmath, 30 digits; run without arguments.

Notation: tau = -x, Q = e^{2 pi i tau}, |Q| < 1; N(u) = sum Q^{j^2} u^j/(Q;Q)_j;
s(u) the cone sum of v293; theta(X) = (X, Q/X; Q)_inf;
lmu(X, Y) = i Q^{-1/8} 1psi2(X; 0, 0; Q; 1/Y) / ((X;Q)_inf (Q;Q)_inf theta(QY))     (their Definition 1);
A(X, Y) = -i Q^{-1/8} / (Y (Q;Q)_inf theta(1/Y)) * sum_n (-1)^n Q^{n(n+1)/2} Y^{-n} / (1 - Q^{n+1} X);
mu(c) the Mordell integral of v55; M(c) = N(u) mu(c) + i Q^{3/8} e^{-pi i c} s(u), u = -e^{-2 pi i c};
muZ(U, V; tau) Zwegers' mu-function.

Checks, each at two values of x (|Q| about 0.007 and about 0.2):
 1  their (1.45) and (1.25) for lmu, as transcribed (a test of the conventions)
 2  Lemma P422: A(X, Y) = i e^{pi i c} muZ(U, V; tau) with e^{2 pi i V} = 1/Y, U = V + 1/2 - c, QXY = u
 3  Lemma P422: A at (QX, Y) plus u A(X, Y) = i Q^{-1/8},  u = QXY
 4  Theorem 346: (Q;Q)_inf lmu(X, Y) = i Q^{3/8} s(QXY) + N(QXY) A(X, Y), at three (X, Y)
 5  Zwegers' Proposition 1.5 (2) in the form  mu(c) = i [muZ(U,V;tau) + g muZ(U/tau, V/tau; -1/tau)]
 6  Theorem 347: M(c) = e^{-pi i c} (Q;Q)_inf lmu(u/(QY), Y) + N(u) i g muZ(U/tau, V/tau; -1/tau), two Y
 7  Corollary 164: N(u) mt(uQ) + u N(uQ) mt(u) = i Q^{-1/8} (Q;Q)_inf for mt = e^{pi i c} M(c)
"""
from mpmath import mp, mpf, mpc, exp, pi, quad, qp, log
import time
mp.dps = 30
t0 = time.time(); results = []
def chk(name, err, tol=mpf(10)**(-22)):
    ok = abs(err) < tol; results.append(ok)
    print(('PASS  ' if ok else 'FAIL  ') + name + '   [' + mp.nstr(abs(err), 3) + ']')
half = mpf(1)/2

def run(x, label):
    tau = -x
    Q = exp(2j*pi*tau)
    Qp = lambda al: exp(2j*pi*tau*al)
    J = 70 if abs(Q) > 0.05 else 40
    QQ = qp(Q, Q)
    N = lambda u: sum(Q**(j*j)*u**j/qp(Q, Q, j) for j in range(J))
    e_ = lambda j: Qp(mpf(j*j)/2)/qp(Q, Q, j)
    s = lambda u: sum((-1)**(j+m)*u**m*e_(j)*Qp(mpf(2*j*m+j-1-m-m*m)/2) for j in range(1, J) for m in range(j))
    def mu(c):
        f = lambda t: exp(-1j*pi*x*t*t + 2*pi*c*t)/(1 + exp(2*pi*t))
        return quad(f, [-60, -20, -8, -3, -1, 0, 1, 3, 8, 20, 60])
    M = lambda c: N(-exp(-2j*pi*c))*mu(c) + 1j*Qp(mpf(3)/8)*exp(-1j*pi*c)*s(-exp(-2j*pi*c))
    theta = lambda X: qp(X, Q)*qp(Q/X, Q)
    def poch(X, n):
        if n >= 0:
            return qp(X, Q, n)
        r = mpf(1)
        for k in range(1, -n+1):
            r *= (1 - X*Q**(-k))
        return 1/r
    R = range(-J, J+1)
    lmu = lambda X, Y: 1j*Qp(-mpf(1)/8)*sum(poch(X, n)*(-1)**n*Qp(mpf(n*(n-1))/2)*Y**(-n) for n in R)/(qp(X, Q)*QQ*theta(Q*Y))
    A = lambda X, Y: -1j*Qp(-mpf(1)/8)/(Y*QQ*theta(1/Y))*sum((-1)**n*Qp(mpf(n*(n+1))/2)*Y**(-n)/(1 - Q**(n+1)*X) for n in R)
    def vth(v, t):
        return sum(exp(1j*pi*(n+half)**2*t + 2j*pi*(n+half)*(v+half)) for n in range(-J, J))
    def muZ(U, V, t):
        return exp(1j*pi*U)/vth(V, t)*sum((-1)**n*exp(1j*pi*(n*n+n)*t + 2j*pi*n*V)/(1 - exp(2j*pi*n*t + 2j*pi*U)) for n in R)
    print('--- ' + label + ':  x = ' + mp.nstr(x, 4) + ',  |Q| = ' + mp.nstr(abs(Q), 3))
    X, Y = mpc('0.6', '0.35'), mpc('-0.45', '0.7'); u0 = X*Y
    chk('1  (1.45): N(xy) lmu(x,y) + xy N(xyQ) lmu(x/Q,y) = i Q^{-1/8}', N(u0)*lmu(X, Y) + u0*N(u0*Q)*lmu(X/Q, Y) - 1j*Qp(-mpf(1)/8))
    chk('1  (1.25): lmu(x,y) = lmu(Qx,y) - xy lmu(x/Q,y)', lmu(X, Y) - lmu(Q*X, Y) + u0*lmu(X/Q, Y))
    c = mpc(mpf(37)/100, mpf(2)/10); u = -exp(-2j*pi*c); z = half - c
    g = (-1j*tau)**(-half)*exp(1j*pi*z*z/tau)
    for Y in (mpc('-0.45', '0.7'), mpc('1.3', '-0.4')):
        X = u/(Q*Y); V = -log(Y)/(2j*pi); U = V + z
        chk('2  A(X,Y) = i e^{pi i c} muZ(U,V;tau),  Y = ' + mp.nstr(Y, 3), A(X, Y) - 1j*exp(1j*pi*c)*muZ(U, V, tau))
        chk('3  A(QX,Y) + u A(X,Y) = i Q^{-1/8}', A(Q*X, Y) + u*A(X, Y) - 1j*Qp(-mpf(1)/8))
        chk('4  Theorem 346 at X = u/(QY)', QQ*lmu(X, Y) - 1j*Qp(mpf(3)/8)*s(u) - N(u)*A(X, Y))
    X, Y = mpc('0.6', '0.35'), mpc('0.2', '-1.1')
    chk('4  Theorem 346 at a third point (X, Y)', QQ*lmu(X, Y) - 1j*Qp(mpf(3)/8)*s(Q*X*Y) - N(Q*X*Y)*A(X, Y))
    Mc = M(c); muc = mu(c)
    for Y in (mpc('-0.45', '0.7'), mpc('1.3', '-0.4')):
        V = -log(Y)/(2j*pi); U = V + z
        dual = 1j*g*muZ(U/tau, V/tau, -1/tau)
        chk('5  Zwegers, Proposition 1.5 (2),  Y = ' + mp.nstr(Y, 3), muc - 1j*muZ(U, V, tau) - dual)
        chk('6  Theorem 347', Mc - exp(-1j*pi*c)*QQ*lmu(u/(Q*Y), Y) - N(u)*dual)
    chk('7  Corollary 164', N(u)*exp(1j*pi*(c+x))*M(c+x) + u*N(u*Q)*exp(1j*pi*c)*Mc - 1j*Qp(-mpf(1)/8)*QQ)

run(mpc(mpf(3)/10, -mpf(8)/10), 'point 1')
run(mpc(mpf(3)/10, -mpf(1)/4), 'point 2')
print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
