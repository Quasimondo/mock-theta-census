#!/usr/bin/env python3
"""Addendum v296: an elementary proof of Theorem 346 of v295 (the little mu-function of
Shibukawa-Tsuchimi is the cone sum s(u) plus N(u) times an Appell-Lerch sum), by partial
fractions of 1/(z;Q)_inf and the first-order recurrence of the Appell-Lerch sum.
mpmath, 30 digits; run without arguments.

Notation as in v295: Q = e^{2 pi i tau}, |Q| < 1; N(u) = sum Q^{j^2} u^j/(Q;Q)_j; s(u) the
cone sum of v293; theta(X) = (X, Q/X; Q)_inf;
lmu(X, Y) = i Q^{-1/8} sum_n (-1)^n Q^{n(n-1)/2} Y^{-n} / (X Q^n; Q)_inf / ((Q;Q)_inf theta(QY));
A(X, Y) = -i Q^{-1/8} / (Y (Q;Q)_inf theta(1/Y)) * sum_n (-1)^n Q^{n(n+1)/2} Y^{-n} / (1 - Q^{n+1} X).

Checks, each at two nomes (|Q| about 0.007 and about 0.2):
 1  Lemma P423 (a), partial fractions: (Q;Q)_inf/(z;Q)_inf = sum_i (-1)^i Q^{i(i+1)/2} / ((Q;Q)_i (1 - z Q^i)), also for |z| > 1
 2  Lemma P423 (b): (Q;Q)_inf lmu(X, Y) = sum_i (-1)^i Q^{i(i+1)/2}/(Q;Q)_i A(X Q^i, Y)
 3  Lemma P423 (c), the solved recurrence: A(X Q^i, Y) = (-u)^i Q^{i(i-1)/2} A(X, Y)
        + i Q^{-1/8} sum_{m<i} (-u)^m Q^{mi - m(m+1)/2},  u = QXY,  i = 1..6
 4  Theorem 348 (= Theorem 346 of v295): (Q;Q)_inf lmu(X, Y) = i Q^{3/8} s(u) + N(u) A(X, Y)
 5  Corollary 165: Theorem 343 of v293, and the relation (1.45) of Shibukawa-Tsuchimi
 6  the limit a -> 0: Definition 1.1 of Shibukawa-Tsuchimi 2023 at alpha = k + 1 with
        e^{2 pi i u} = X Q^k, e^{2 pi i v} = 1/(QY), divided by e^{pi i (k+1)(u-v)}, against lmu(X, Y);
        the difference at k = 10, 20, 40
 7  the finite form (their Corollary 1.5 (1.33)), k = 2, 3, 4, in the form that follows from
        Definition 1.1 by partial fractions of 1/(z;Q)_k:
        mu(u, v; k) = e^{pi i (k-1)(u - v + tau)} sum_{j<k} (-1)^{k-1-j} Q^{(k-1-j)^2/2} / ((Q;Q)_j (Q;Q)_{k-1-j}) muZ(u - j tau, v)
        (the statement (1.33) is printed with e^{-pi i (k-1)(u - v - tau)} in front, their proof on p. 14
        ends with the form above: literature request L29, erratum 27; the printed form is evaluated
        here for comparison and is not a check);
        and its limit k -> infinity against Lemma P423 (b)
"""
from mpmath import mp, mpf, mpc, exp, pi, qp, log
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
    c0 = 1j*Qp(-mpf(1)/8)
    N = lambda u: sum(Q**(j*j)*u**j/qp(Q, Q, j) for j in range(J))
    s = lambda u: sum((-1)**(j+m)*u**m*Qp(mpf(j*j+2*j*m-m*m+j-m-1)/2)/qp(Q, Q, j) for j in range(1, J) for m in range(j))
    theta = lambda X: qp(X, Q)*qp(Q/X, Q)
    R = range(-J, J+1)
    lmu = lambda X, Y: c0*sum((-1)**n*Qp(mpf(n*(n-1))/2)*Y**(-n)/qp(X*Q**n, Q) for n in R)/(QQ*theta(Q*Y))
    A = lambda X, Y: -c0/(Y*QQ*theta(1/Y))*sum((-1)**n*Qp(mpf(n*(n+1))/2)*Y**(-n)/(1 - Q**(n+1)*X) for n in R)
    print('--- ' + label + ':  x = ' + mp.nstr(x, 4) + ',  |Q| = ' + mp.nstr(abs(Q), 3))
    for z in (mpc('0.4', '0.3'), mpc('-7.3', '2.1'), mpc('55', '-140')):
        chk('1  partial fractions of 1/(z;Q)_inf at z = ' + mp.nstr(z, 3),
            (QQ/qp(z, Q) - sum((-1)**i*Qp(mpf(i*(i+1))/2)/(qp(Q, Q, i)*(1 - z*Q**i)) for i in range(J)))*abs(qp(z, Q)))
    pts = [(mpc('0.6', '0.35'), mpc('-0.45', '0.7')), (mpc('-2.3', '0.9'), mpc('1.3', '-0.4')), (mpc('0.6', '0.35'), mpc('0.2', '-1.1'))]
    for X, Y in pts:
        u = Q*X*Y; L = QQ*lmu(X, Y); a0 = A(X, Y)
        chk('2  Lemma P423 at (X, Y) = (' + mp.nstr(X, 3) + ', ' + mp.nstr(Y, 3) + ')',
            L - sum((-1)**i*Qp(mpf(i*(i+1))/2)/qp(Q, Q, i)*A(X*Q**i, Y) for i in range(J)))
        chk('3  the solved recurrence, i = 1..6', max(abs(A(X*Q**i, Y) - (-u)**i*Qp(mpf(i*(i-1))/2)*a0
            - c0*sum((-u)**m*Qp(mpf(2*m*i - m*(m+1))/2) for m in range(i))) for i in range(1, 7)))
        chk('4  Theorem 348', L - 1j*Qp(mpf(3)/8)*s(u) - N(u)*a0)
    X, Y = pts[0]; u = X*Y
    chk('5  Theorem 343: N(u)N(uQ) + Q^{1/2}[N(u)s(uQ) + u N(uQ)s(u)] = (Q;Q)_inf', N(u)*N(u*Q) + Qp(half)*(N(u)*s(u*Q) + u*N(u*Q)*s(u)) - QQ)
    chk('5  (1.45): N(xy) lmu(x,y) + xy N(xyQ) lmu(x/Q,y) = i Q^{-1/8}', N(u)*lmu(X, Y) + u*N(u*Q)*lmu(X/Q, Y) - c0)
    # 6: Shibukawa-Tsuchimi 2023, Definition 1.1, alpha = k + 1
    def vth(v):
        return sum(exp(1j*pi*(n+half)**2*tau + 2j*pi*(n+half)*(v+half)) for n in range(-J, J))
    def muZ(U, V):
        return exp(1j*pi*U)/vth(V)*sum((-1)**n*exp(1j*pi*(n*n+n)*tau + 2j*pi*n*V)/(1 - exp(2j*pi*n*tau + 2j*pi*U)) for n in R)
    def muST(U, V, al):   # Definition 1.1
        xx = exp(2j*pi*U)
        return exp(1j*pi*al*(U-V))/vth(V)*sum((-1)**n*exp(2j*pi*(n+half)*V)*Qp(mpf(n*(n+1))/2)*qp(xx*Q**(n+1), Q)/qp(xx*Qp(n-al+1), Q) for n in R)
    X, Y = pts[0]
    V = -log(Q*Y)/(2j*pi); U0 = log(X)/(2j*pi)
    target = exp(1j*pi*V)*QQ*theta(Q*Y)*lmu(X, Y)/c0/vth(V)
    d = []
    for k in (10, 20, 40):
        Uk = U0 + k*tau
        d.append(abs(muST(Uk, V, k+1)*exp(-1j*pi*(k+1)*(Uk-V)) - target))
    print('      6  differences at k = 10, 20, 40: ' + ', '.join(mp.nstr(t, 3) for t in d) + ';  |Q|^10 = ' + mp.nstr(abs(Q)**10, 3))
    chk('6  the limit a -> 0 of Definition 1.1 is lmu (difference at k = 40, and decreasing)', d[2] if d[0] > d[1] >= d[2] or d[1] < mpf(10)**(-24) else 1)
    U, V2 = mpc('0.23', '0.11'), mpc('-0.31', '0.07')
    fin = lambda k, sg: exp(sg*1j*pi*(k-1)*(U-V2+sg*tau))*sum((-1)**(k-1-j)*Qp(mpf((k-1-j)**2)/2)/(qp(Q, Q, j)*qp(Q, Q, k-1-j))*muZ(U-j*tau, V2) for j in range(k))
    chk('7  the finite form of Lemma P423 (b), k = 2, 3, 4', max(abs(muST(U, V2, k) - fin(k, 1)) for k in (2, 3, 4)))
    print('      7  for comparison, with e^{-pi i (k-1)(u-v-tau)} in front, k = 2, 3, 4: ' + ', '.join(mp.nstr(abs(muST(U, V2, k) - fin(k, -1)), 3) for k in (2, 3, 4)))
    # limit form of (1.33): with e^{2 pi i u_1} = QX and e^{2 pi i V} = 1/Y, muZ(u_1 + i tau, V) = -i e^{-pi i c_i} A(X Q^i, Y) (Lemma P422 (b))
    V = -log(Y)/(2j*pi); U1 = log(Q*X)/(2j*pi)
    lhs = sum((-1)**i*Qp(mpf(i*i)/2)/qp(Q, Q, i)*muZ(U1 + i*tau, V) for i in range(J))
    # e^{pi i (U - V)} = i e^{-pi i c}: A = i e^{pi i c} muZ = - e^{pi i (V - U)} muZ, and e^{pi i (U1 + i tau - V)} = e^{pi i (U1 - V)} Q^{i/2}
    chk('7  the limit of the finite form is Lemma P423 (b)', lhs*(-exp(1j*pi*(V - U1))) - QQ*lmu(X, Y))

run(mpc(mpf(3)/10, -mpf(8)/10), 'point 1')
run(mpc(mpf(3)/10, -mpf(1)/4), 'point 2')
print('%d checks, %d passed; %.0f s' % (len(results), sum(results), time.time() - t0))
