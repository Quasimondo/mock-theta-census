"""Addendum v110, section 3: one direction on the lattice; the residues of G_2 in closed form; the correction for k = 2 as a product of series.

 1. Ghat_d for one direction d does not take the lattice values u_{-m} at z = -Q^{-m}; the mean over d and 1/d does (Theorem 87 (b) of v86)
 2. Res_y G_2 at c_b + i((m + 1/2) b + n/b)  =  (Q)_inf Q^{t(t+1)/4} omega(Q^{3/4 - t/2}) / (2 pi b j(-1; Q^{1/2})),  t = m + 1
 3. (C2): the correction of Theorem 121 for k = 2 and 0 < d1, d2 < 1/2 equals
        pref * sum_{t >= 1} A_t * D_{(-1)^t},   A_t = Q^{t^2/2 + t/4} (i Y0)^t omega(Q^{3/4 - t/2}) / (Q^{3/2}; Q)_{t-1},
        D_(+-) = sum_{n >= 0} Qd^{n(n+1)/4} (+- Yd)^n / (-Qd; Qd)_n,     Y0 = e^{-2 pi u b},  Yd = e^{-2 pi u/b},
        pref = i (Q)_inf (Q^{3/2}; Q)_inf Qd^{-1/16} e^{-pi u/b} / (2 b j(-1; Q^{1/2}) (-Qd; Qd)_inf)

python3 factor.py        (mpmath, 30 digits; a few seconds; uses the classes of family.py)
"""
import os, mpmath as mp
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "family.py")).read().split("\nok = True\n")[0]
ns = {}; exec(src, ns)
Setup, I, H, Zcorr = ns["Setup"], ns["I"], ns["H"], ns["Zcorr"]
ok = True
for x, u in ((mp.mpc(0.9, 0.5), mp.mpc(0.2, 0.1)), (mp.mpc(0.3, 0.8), mp.mpc(-0.15, 0.25))):
    S = Setup(x); us = S.lattice_values(6); Q = S.Q; Qd = S.Qd; b = S.b; lqd = -2*mp.pi*I/x
    print("x = %s, u = %s" % (mp.nstr(x, 3), mp.nstr(u, 3)))
    ld = mp.log(mp.mpc(0.4, 0.9)); o1 = []; o2 = []
    for m in (0, 1, 2):
        g1 = S.Gd_direct(-Q**(-m), ld); g2 = S.Gd_direct(-Q**(-m), -ld)
        o1.append(abs(g1 - us[m])); o2.append(abs((g1 + g2)/2 - us[m]))
    ok = ok and min(o1) > mp.mpf(10)**(-6) and max(o2) < mp.mpf(10)**(-25)
    print("   1. d = 0.4 + 0.9i, m = 0, 1, 2: |Ghat_d(-Q^(-m)) - u_(-m)| = %s;  for the mean over d, 1/d: at most %s" % (", ".join(mp.nstr(v, 3) for v in o1), mp.nstr(max(o2), 3)))
    def om(Y): return sum(mp.exp(S.lq*mp.mpf(s*s)/4)*Y**s/mp.qp(Q, Q, s) for s in range(60))
    jm1 = S.dircoef(I*mp.pi)[1]
    e = max(abs(S.resy(2, m) - S.J*mp.exp(S.lq*mp.mpf((m + 1)*(m + 2))/4)*om(mp.exp(S.lq*(mp.mpf(3)/4 - mp.mpf(m + 1)/2)))/(2*mp.pi*b*jm1)) for m in range(-2, 6))
    ok = ok and e < mp.mpf(10)**(-25); print("   2. the residue of G_2, m = -2, ..., 5: %s" % mp.nstr(e, 3))
    Y0 = mp.exp(-2*mp.pi*u*b); Yd = mp.exp(-2*mp.pi*u/b)
    D = {sg: sum(mp.exp(lqd*mp.mpf(n*(n + 1))/4)*(sg*Yd)**n/mp.qp(-Qd, Qd, n) for n in range(45)) for sg in (1, -1)}
    tot = mp.mpc(0)
    for t in range(1, 32):
        A = mp.exp(S.lq*(mp.mpf(t*t)/2 + mp.mpf(t)/4))*(I*Y0)**t*om(mp.exp(S.lq*(mp.mpf(3)/4 - mp.mpf(t)/2)))/mp.qp(mp.exp(3*S.lq/2), Q, t - 1)
        tot += A*D[(-1)**t]
    c2 = I*S.J*mp.qp(mp.exp(3*S.lq/2), Q)/(2*b*jm1*mp.qp(-Qd, Qd))*mp.exp(-lqd/16)*mp.exp(-mp.pi*u/b)*tot
    e = abs(c2 - Zcorr(S, u, 2, H/2, H/2)); ok = ok and e < mp.mpf(10)**(-25)
    print("   3. (C2) = %s; against the sum over the lattice: %s" % (mp.nstr(c2, 12), mp.nstr(e, 3)))
print("as stated" if ok else "FAILURE")
