"""Addendum v102, Lemma P81 and Theorem 110 (c): L as a contour integral.

  L[g] = -(Q)_inf^2 * (1/2 pi i) * integral over |t| = r of theta(t^2)/theta(t)^2 * g(t) dt,   |Q| < r < 1,
  theta(x) = (x;Q)_inf (Q/x;Q)_inf    (Kronecker's double series for theta(xy)/(theta(x) theta(y)) at x = y = t).

A. u_k = -(1/2) Q^{-k} (Q)_inf^3 (1/2 pi i) int t^k theta(t^2)/(theta(t)^2 (t;Q)_inf) dt, k = -4..4,
   against the cone sums u_0 = -P_1, u_{-1} = -Q P_3 and the recurrence u_k = 1 - Q^{k-1} u_{k-1} + Q^{k-2} u_{k-2}.
B. k = 2: -Q^{Q(a)} N^-_a = -(1/2)(Q)_inf^3 (1/2 pi i) int theta(t^2)/theta(t)^2 * K_{2,l}(t) dt,
   K_{2,l}(t) = sum_m (-1)^m Q^{m(m+1)/2 + chi(m+1)} t^{-m-chi} (Q/t;Q)_m / ((Q;Q)_{2m+chi} (t Q^{m+chi};Q)_inf),  chi = l - 1,
   against the cone sum of k = 2, component (5, 5 - 2l).
C. The same for F_3(2, l): Q^{Q(a)} N^-_a for the component (1, 5 - 2l) with
   K3_{2,l}(t) = -sum_m Q^{e} (1/(Q)_c) t^{-c-1} (t Q^{1-m};Q)_c/(t;Q)_inf,  c = 2m + chi - 1, e = m c - m^2.

D. The residues: (1/2 pi i) int over a small circle around t = Q^{n+1} of
       Phi_j(t) = -(1/2) Q^{-j} (Q)_inf^3 t^j theta(t^2)/(theta(t)^2 (t;Q)_inf)
   equals Q^{jn} Q^{-n(n+1)} (Q;Q)_n, the n-th term of the divergent series sum_n Q^{jn} Q^{-n(n+1)} (Q;Q)_n.
E. Kronecker's identity at x = y = t:
       sum_{a,B >= 0} Q^{aB} t^{a+B} - sum_{a,B >= 1} Q^{aB} t^{-a-B} = (Q)_inf^2 theta(t^2)/theta(t)^2,  |Q| < |t| < 1.

python3 contour.py        (about one minute; mpmath, 30 digits)
"""
from mpmath import mp, mpf, mpc, qp, exp, pi, sqrt, fabs
mp.dps = 30
N = 160

def theta(x, Q): return qp(x, Q)*qp(Q/x, Q)
def contour(f, r):
    tot = mpc(0)
    for j in range(N):
        t = r*exp(2j*pi*(j + mpf(1)/2)/N)
        tot += f(t)*t
    return tot/N
def cone(k, al, be, Q):
    p, pp = 2*k + 3, 2*k + 1
    Qa = mpf(al*al)/(8*p) - mpf(be*be)/(8*pp); tot = mpc(0); R = 14
    for v in range(-R, R + 1):
        Y = 2*pp*v + be
        for n in range(-R, R + 1):
            X = 2*p*n + al
            if abs(X) > abs(Y): continue
            e = (Y*Y*p - X*X*pp + al*al*pp - be*be*p)//(8*p*pp)
            assert (Y*Y*p - X*X*pp + al*al*pp - be*be*p) % (8*p*pp) == 0
            if e > 150: continue
            tot += (1 if abs(X) < abs(Y) else mpf(1)/2)*(-1)**((n + v) % 2)*Q**e
    return tot

for Q in (mpc('0.25', '0.15'), mpc('-0.2', '0.3')):
    r = sqrt(abs(Q)); qi = qp(Q, Q)
    print("Q = %s, r = %s, %d points" % (mp.nstr(Q, 5), mp.nstr(r, 5), N))
    P1 = cone(1, 3, 1, Q); P3 = cone(1, 1, 1, Q)
    u = {0: -P1, -1: -Q*P3}
    u[1] = 1 - u[0] + u[-1]/Q
    for k in range(2, 5): u[k] = 1 - Q**(k - 1)*u[k - 1] + Q**(k - 2)*u[k - 2]
    for k in range(0, -3, -1): u[k - 2] = Q**(2 - k)*(u[k] - 1) + Q*u[k - 1]
    worst = 0
    for k in range(-4, 5):
        val = -Q**(-k)*qi**3/2*contour(lambda t: t**k*theta(t*t, Q)/(theta(t, Q)**2*qp(t, Q)), r)
        worst = max(worst, fabs(val - u[k]))
    print("   A. u_k, k = -4..4: max |integral - u_k| = %s" % mp.nstr(worst, 3))
    for l in (1, 2):
        chi = l - 1
        def K(t):
            s = mpc(0)
            for m in range(0, 16):
                s += (-1)**m*Q**(m*(m + 1)//2 + chi*(m + 1))*t**(-m - chi)*qp(Q/t, Q, m)/(qp(Q, Q, 2*m + chi)*qp(t*Q**(m + chi), Q))
            return s
        val = -qi**3/2*contour(lambda t: theta(t*t, Q)/theta(t, Q)**2*K(t), r)
        ref = -cone(2, 5, 5 - 2*l, Q)
        print("   B. F_1(2,%d): |integral - (-Q^{Q(a)} N^-)| = %s   (value %s)" % (l, mp.nstr(fabs(val - ref), 3), mp.nstr(ref, 12)))
    for l in (1, 2):
        chi = l - 1
        def K3(t):
            s = mpc(0)
            for m in range(0, 16):
                c = 2*m + chi - 1
                if c < 0: continue
                s -= Q**(m*c - m*m)/qp(Q, Q, c)*t**(-c - 1)*qp(t*Q**(1 - m), Q, c)/qp(t, Q)
            return s
        val = -qi**3/2*contour(lambda t: theta(t*t, Q)/theta(t, Q)**2*K3(t), r)
        ref = cone(2, 1, 5 - 2*l, Q)
        print("   C. F_3(2,%d): |integral - Q^{Q(a)} N^-| = %s   (value %s)" % (l, mp.nstr(fabs(val - ref), 3), mp.nstr(ref, 12)))
    worst = 0
    for j in (0, -2, 3):
        for n in range(0, 4):
            c = Q**(n + 1); rho = abs(c)*abs(1 - abs(Q))/3
            tot = mpc(0); M = 200
            for i in range(M):
                w = rho*exp(2j*pi*(i + mpf(1)/2)/M); t = c + w
                tot += -Q**(-j)*qi**3/2*t**j*theta(t*t, Q)/(theta(t, Q)**2*qp(t, Q))*w
            worst = max(worst, fabs(tot/M - Q**(j*n)*Q**(-n*(n + 1))*qp(Q, Q, n))/fabs(Q**(j*n)*Q**(-n*(n + 1))))
    print("   D. residues at t = Q^{n+1}, n = 0..3, j = 0, -2, 3: max relative error %s" % mp.nstr(worst, 3))
    worst = 0
    for t in (r*exp(mpc(0, 1)), r*mpf('1.2')*exp(mpc(0, -2))):
        s1 = 2/(1 - t) - 1 + sum(Q**(a*B)*t**(a + B) for a in range(1, 150) for B in range(1, 150) if a*B <= 150)
        s2 = sum(Q**(a*B)*t**(-a - B) for a in range(1, 150) for B in range(1, 150) if a*B <= 150)
        worst = max(worst, fabs(s1 - s2 - qi**2*theta(t*t, Q)/theta(t, Q)**2))
    print("   E. Kronecker's identity at two points: max error %s" % mp.nstr(worst, 3))
