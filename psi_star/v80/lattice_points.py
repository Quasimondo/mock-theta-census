#!/usr/bin/env python3
"""Addendum v80: the other side defined by the integrals at all lattice points z = -q^k against F° (v79).

  python3 lattice_points.py        (mpmath, 22 digits for the integrals; 2 minutes)

For Im x < 0 and a = 1/2 + k x (z = e^{2 pi i a} = -q^k, T = 1 for every k):
    Psi°_k(x) = c_a J(a/b) - c_a I((a-1)/b) G_1(-P) + c_a P^{-1} I(a/b) G_2(-P),   G the canonical solution of the pair (v58, v72),
with J, I by Theorem 37 of v55 (psi_star/v55/k1_below.py) and c_a, G as in psi_star/v72/cusp1.py.
Against G_{-k} for Psi* = hatPsi (Theorem 76 (a), Theorem 75), i.e. F°(-Q^{-k}) of v79:
    G_{-k} = -(-1)^k Q^{k(k+1)/2} hatPsi_k/(2(-Q;Q)).
"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "v72"))
_argv = sys.argv; sys.argv = [_argv[0], "none"]
import cusp1
from cusp1 import Pt
sys.argv = _argv
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, qp, matrix
from k1_below import Below
I = mpc(0, 1); H = mpf(1)/2

def hatpsi(Q, ks, dps=260):
    """hatPsi_k = Psi_k - (m - c^) nu_k from the definitions (high precision: the sums at negative k cancel)"""
    old = mp.dps; mp.dps = dps
    Q = mpc(Q)
    def al(n):
        if n >= 0: return sum((-1)**m*Q**(-mpf(m*(m + 1))/2) for m in range(n + 1))
        if n == -1: return mpc(0)
        return al(-n - 2)
    ipc = [1/qp(Q, Q, j) for j in range(0, 90)]
    def N(i, wt): return sum((-1)**j*Q**(j*j + i*j)*wt(j)*ipc[j] for j in range(0, 60 + abs(i)))
    J1 = qp(Q, Q); psi = qp(Q*Q, Q*Q)/qp(Q, Q*Q)
    mm = (1 + 4*sum(Q**(n*(n + 1)//2)/(1 + Q**n) for n in range(1, 80)))/(4*psi)
    s = sqrt(Q); chat = J1*(qp(s, Q)**8 + qp(-s, Q)**8)/8
    out = {k: N(k, lambda j: al(j + k - 1)) - (mm - chat)*N(k, lambda j: 1) for k in ks}
    mq = qp(-Q, Q)
    res = {k: -(-1)**k*Q**(mpf(k*(k + 1))/2)*out[k]/(2*mq) for k in ks}
    mp.dps = old
    return {k: mpc(v) for k, v in res.items()}

ks = range(-3, 5)
print("the other side by the integrals at z = -q^k (a = 1/2 + k x) against F°(-q^k) = G_{-k}[hatPsi]; relative differences")
for x in (mpc('0.3', '-0.6'), mpc('-0.4', '-0.7')):
    p = Pt(x); B = Below(x); P = p.P; Q = p.Q
    Pf = p.Qp(mpf(1)/6)*p.Pp(mpf(1)/24)/(sqrt(2)*p.b)
    ref = hatpsi(Q, ks)
    line = []
    for k in ks:
        a = H + k*x
        c = I*Pf*exp(-pi*I*a)
        val = c*B.J_formula(a) - c*B.I_formula(a - 1)*p.G[0] + c*B.I_formula(a)/P*p.G[1]
        line.append("k = %2d: %s (|value| = %s)" % (k, nstr(abs(val - ref[k])/abs(ref[k]), 2), nstr(abs(ref[k]), 3)))
    print("  x = %s, |Q| = %s:" % (nstr(x, 3), nstr(abs(Q), 3)))
    for t in line: print("     " + t)
