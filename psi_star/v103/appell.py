"""Addendum v103, section 3 item 1: the Appell-Lerch form of Kronecker's quotient at x = y = t,
    (Q)_inf^2 theta(t^2)/theta(t)^2 = sum_{s in Z} Q^{s^2} t^{2s} (1 + t Q^s)/(1 - t Q^s),   theta(x) = (x;Q)_inf (Q/x;Q)_inf,
valid for all t outside the poles (the series converges absolutely).   python3 appell.py   (seconds)
"""
from mpmath import mp, mpc, qp, fabs
mp.dps = 30
worst = 0
for Q in (mpc('0.25', '0.15'), mpc('-0.2', '0.3')):
    for t in (mpc('0.6', '0.3'), mpc('1.7', '-0.4'), mpc('0.05', '0.02'), mpc('-3', '1')):
        th = lambda x: qp(x, Q)*qp(Q/x, Q)
        lhs = qp(Q, Q)**2*th(t*t)/th(t)**2
        rhs = sum(Q**(s*s)*t**(2*s)*(1 + t*Q**s)/(1 - t*Q**s) for s in range(-40, 41))
        worst = max(worst, fabs(lhs - rhs)/fabs(lhs))
print("Appell-Lerch form, 2 values of Q, 4 values of t: max relative error %s" % mp.nstr(worst, 3))
