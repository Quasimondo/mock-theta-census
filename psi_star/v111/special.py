"""Addendum v111: the special points of the integral of v110; the corrections there.

Notation of v110 (x in the upper half plane, b^2 = x, Q = e(x), Qd = e(-1/x), p = Qd^(1/2)).  Special points
    u_{j,N} = i(1 - 4N)/(4b) + i(2j + 1)b/4:    Y = i Q^(1/4) e^(-2 pi u b) = Q^(-j/2),   Yd = -i Qd^(1/4) e^(-2 pi u/b) = (-1)^(j+1) Qd^(1/2-N).
 1. Lemma P92: omega(Y) = omega(YQ) + Q^(1/4) Y omega(Y Q^(1/2));  the determinant  omega(a0)omega(-a1) - omega(-a0)omega(a1) = -2 eps Qd^(-1/4);
    the rule term at u_{1,0}, u_{1,1} gives back the sums of k = 2 (alpha = 5), and with Rogers' series the rules R_{2,1}, R_{2,2},
    which are compared with the negative cone sums of k = 2 (Observation M11)
 2. the relation (*) in the language of the integral: R(u_{1,N})/pref = -N^-_(5,3) Z(u_{-1,N})/pref - Q^(-1/4) N^-_(5,1) Z(u_{0,N})/pref
 3. Lemma P93: the corrections C_k at u_{j,N} (sum over the poles of G_k, as in family.py of v110) against
    (series in Q) x (tenth order mock theta functions and false theta functions at Qd, p, -p)
 4. Theorem 121 of v110 at the special point u_{1,0}: the integral against rule term + correction, k = 1, 2, 3

python3 special.py        (mpmath, 30 digits; about 8 minutes; uses the classes of ../v110/family.py)
"""
import os, time, mpmath as mp
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "v110", "family.py")).read().split("\nok = True\n")[0]
ns = {}; exec(src, ns)
Setup, I, H, OM, Zcorr, Zphi, Zgamma = ns["Setup"], ns["I"], ns["H"], ns["OM"], ns["Zcorr"], ns["Zphi"], ns["Zgamma"]
mp.mp.dps = 30
ok = True; T0 = time.time()
def cone(Q, al, be, k=2):
    p, pp = 2*k + 3, 2*k + 1; tot = mp.mpc(0)
    for n in range(-10, 11):
        X = 2*p*n + al
        for nu in range(-16, 17):
            Y = 2*pp*nu + be
            if abs(X) <= abs(Y):
                e = (p*Y*Y - pp*X*X + pp*al*al - p*be*be)//(8*p*pp)
                tot += (H if abs(X) == abs(Y) else 1)*(-1)**(n + nu)*Q**e
    return tot
for x in (mp.mpc(0.9, 0.5), mp.mpc(0.3, 0.8)):
    S = Setup(x); us = S.lattice_values(40); Q = S.Q; Qd = S.Qd; b = S.b; lq = S.lq; lqd = -2*mp.pi*I/x; p = mp.exp(lqd/2)
    print("x = %s" % mp.nstr(x, 3))
    usp = lambda j, N: I*(1 - 4*N)/(4*b) + I*(2*j + 1)*b/4
    pref = lambda u: -I*b*mp.exp(-mp.pi*I*S.cb**2/2 + 2*mp.pi*I*u*S.cb)*S.J/S.Jd
    def om(lY, lqq, sg=1): return sum(sg**s*mp.exp(lqq*mp.mpf(s*s)/4 + s*lY)/mp.qp(mp.exp(lqq), mp.exp(lqq), s) for s in range(70))
    # ---- 1
    lY = mp.log(mp.mpc(0.7, 0.4))
    e1 = abs(om(lY, lq) - om(lY + lq, lq) - mp.exp(lq/4 + lY)*om(lY + lq/2, lq))
    dets = []
    for eps in (1, -1):
        a0 = lambda sg: om(lqd/2, lqd, sg*eps); a1 = lambda sg: om(-lqd/2, lqd, sg*eps)
        dets.append(abs(a0(1)*a1(-1) - a0(-1)*a1(1) + 2*eps*mp.exp(-lqd/4)))
    up = sum(mp.exp(lq*(i*i - i))*us[2*i]/mp.qp(Q, Q, 2*i) for i in range(18)); um = sum(mp.exp(lq*i*i)*us[2*i + 1]/mp.qp(Q, Q, 2*i + 1) for i in range(18))
    r0, r1 = Zphi(S, usp(1, 0), us, M=22)/pref(usp(1, 0)), Zphi(S, usp(1, 1), us, M=22)/pref(usp(1, 1))
    a0p, a0m, a1p, a1m = om(lqd/2, lqd, 1), om(lqd/2, lqd, -1), om(-lqd/2, lqd, 1), om(-lqd/2, lqd, -1)
    det = -2*mp.exp(-lqd/4)
    EE = (a1m*r0 - a0m*r1)/det; OO = (-a1p*r0 + a0p*r1)/det
    e2 = max(abs(EE - up), abs(OO - mp.exp(-lq/4)*um))
    z00 = sum(Q**(j*j)/mp.qp(Q, Q, 2*j) for j in range(25)); z01 = sum(Q**(j*j + j)/mp.qp(Q, Q, 2*j + 1) for j in range(25))
    z10 = sum(Q**(j*j + j)/mp.qp(Q, Q, 2*j) for j in range(25)); z11 = sum(Q**(j*j + 2*j)/mp.qp(Q, Q, 2*j + 1) for j in range(25))
    N3, N1 = cone(Q, 5, 3), cone(Q, 5, 1)
    R21 = z00*EE - z01*mp.exp(lq/4)*OO; R22 = z10*mp.exp(lq/4)*OO - Q*z11*EE
    e3 = max(abs(R21 + N3), abs(R22 + N1))
    def EO(lY):
        t = [mp.exp(lq*mp.mpf(m*m)/4 + m*lY)*us[m]/mp.qp(Q, Q, m) for m in range(38)]
        return sum(t[0::2]), sum(t[1::2])
    wp = sum(mp.exp(lq*(i*i - 2*i))*us[2*i]/mp.qp(Q, Q, 2*i) for i in range(18)); wm = sum(mp.exp(lq*(i*i - i))*us[2*i + 1]/mp.qp(Q, Q, 2*i + 1) for i in range(18))
    vp = sum(mp.exp(lq*(i - 1)*(i - 2))*us[2*i]/mp.qp(Q, Q, 2*i - 1) for i in range(1, 18)); vm = sum(mp.exp(lq*(i - 1)**2)*us[2*i + 1]/mp.qp(Q, Q, 2*i) for i in range(18))
    (E1, O1), (E2, O2), (E3, O3) = EO(-lq/2), EO(-lq), EO(-3*lq/2)
    e3b = max(abs(E1 - up), abs(O1 - mp.exp(-lq/4)*um), abs(E2 - wp), abs(O2 - mp.exp(-3*lq/4)*wm), abs(mp.exp(lq/4)*vp - mp.exp(9*lq/4)*(E3 - E1)), abs(vm - mp.exp(9*lq/4)*(O3 - O1)))
    ok = ok and max(e1, e2, e3, e3b, *dets) < mp.mpf(10)**(-24)
    print("   1. the equation of omega: %s; the two determinants: %s; the sums of k = 2 recovered from the rule term at u_(1,0), u_(1,1): %s;" % (mp.nstr(e1, 3), mp.nstr(max(dets), 3), mp.nstr(e2, 3)))
    print("      the rules built from them against the cone sums (M11): %s   (|N^-_(5,3)| = %s)" % (mp.nstr(e3, 3), mp.nstr(abs(N3), 4)))
    print("      the six sums of k = 2 as values of Lambda[E], Lambda[O] at Y = Q^(-1/2), Q^(-1), Q^(-3/2) (Lemma P92 (iv)): %s" % mp.nstr(e3b, 3))
    # ---- 2
    e4 = 0
    for N in (0, 1):
        lhs = Zphi(S, usp(1, N), us, M=22)/pref(usp(1, N))
        rhs = -N3*Zphi(S, usp(-1, N), None, M=22)/pref(usp(-1, N)) - mp.exp(-lq/4)*N1*Zphi(S, usp(0, N), None, M=22)/pref(usp(0, N))
        e4 = max(e4, abs(lhs - rhs))
    ok = ok and e4 < mp.mpf(10)**(-24); print("   2. (*) in the language of the integral, N = 0, 1: %s" % mp.nstr(e4, 3), flush=True)
    # ---- 3: the series in Qd
    def mser(expo, den, sign, base, L=60): return sum(sign(n)*base**expo(n)/den(n) for n in range(L))
    X = mser(lambda n: n*n, lambda n: mp.qp(-Qd, Qd, 2*n), lambda n: (-1)**n, Qd)
    chi = mser(lambda n: (n + 1)**2, lambda n: mp.qp(-Qd, Qd, 2*n + 1), lambda n: (-1)**n, Qd)
    def psi(P): return sum(P**((n + 1)*(n + 2)//2)/mp.qp(P, P*P, n + 1) for n in range(60))
    def phi(P): return sum(P**(n*(n + 1)//2)/mp.qp(P, P*P, n + 1) for n in range(60))
    X1 = sum(Qd**(n*(5*n + 1)//2) for n in range(0, 12)) - sum(Qd**(n*(5*n - 1)//2) for n in range(1, 12))            # false theta (Observation M19)
    chi1 = sum(Qd**(n*(5*n + 3)//2) for n in range(0, 12)) - sum(Qd**(n*(5*n - 3)//2) for n in range(1, 12))
    def psif(P): return sum((-1)**n*(P**(5*n*n - 6*n + 2) + P**(5*n*n - 4*n + 1)) for n in range(1, 12))
    def phif(P): return sum((-1)**(n + 1)*(P**(5*n*n + 2*n) + P**(5*n*n + 8*n + 3)) for n in range(0, 12))
    jm1 = S.dircoef(I*mp.pi)[1]
    def omQ(lY): return sum(mp.exp(lq*mp.mpf(s*s)/4 + s*lY)/mp.qp(Q, Q, s) for s in range(70))
    e5 = 0; sizes = []
    for j in (1, 2):
        for N in (0, 1):
            u = usp(j, N); Y0 = mp.exp(-2*mp.pi*u*b); Yd0 = mp.exp(-2*mp.pi*u/b); eps = (-1)**j
            # k = 2
            A = [mp.exp(lq*(mp.mpf(t*t)/2 + mp.mpf(t)/4))*(I*Y0)**t*omQ(lq*(mp.mpf(3)/4 - mp.mpf(t)/2))/mp.qp(mp.exp(3*lq/2), Q, t - 1) for t in range(1, 34)]
            sA = sum(A); sAalt = sum((-1)**(t + 1)*A[t] for t in range(len(A)))                # sum over t >= 1 of (-1)^t A_t
            De, Do = (X1, mp.exp(-lqd/4)*chi) if N == 0 else (2 - chi1 - X1, mp.exp(-lqd/4)*(X - chi))
            c2 = I*S.J*mp.qp(mp.exp(3*lq/2), Q)/(2*b*jm1*mp.qp(-Qd, Qd))*mp.exp(-lqd/16)*mp.exp(-mp.pi*u/b)
            C2 = c2*(sA*De - I*eps*sAalt*Do)
            # k = 3
            f_plus, f_minus = (psi(p), psif(p)) if N == 0 else ((1 + phi(p) + psi(p))/p, (psif(p) - 1 - phif(p))/p)
            tot = mp.mpc(0)
            for m in range(0, 30):
                w = S.resy(3, m)*mp.exp(lq*(m + H)**2/4)*mp.exp(-2*mp.pi*u*b*(m + H))/mp.qp(-Q, Q, m)        # Y0^(m+1/2), with the branch of u
                tot += w*(f_plus if (m + 1 + j) % 2 == 0 else f_minus)
            C3 = 2*mp.pi*I*mp.qp(-Q, Q)/mp.qp(p, Qd)*tot
            # k = 1 (N = 0 only)
            C1 = None
            if N == 0:
                kap = psif(-p); Fp = (psi(-p) + I*kap)/(1 + I); Fm = (psi(-p) - I*kap)/(1 - I)          # Phi_-(+-i p^(1/2))
                tot = mp.mpc(0)
                for t in range(1, 31):
                    w = S.resy(1, t - 1)*mp.exp(lq*mp.mpf(t*t)/4)*Y0**t/mp.qp(-mp.exp(3*lq/2), Q, t - 1)
                    tot += w*(Fm if (t + j) % 2 == 0 else Fp)                                              # W = (-1)^(t+j) (-i) p^(1/2)
                C1 = 2*mp.pi*I*mp.qp(-mp.exp(3*lq/2), Q)/mp.qp(-p, Qd)*tot
            for k, val in ((2, C2), (3, C3), (1, C1)):
                if val is None: continue
                ref = Zcorr(S, u, k, H/2, H/2, M=30)
                e5 = max(e5, abs(val - ref)/abs(ref)); sizes.append(abs(ref))
    ok = ok and e5 < mp.mpf(10)**(-22)
    print("   3. the corrections at u_(j,N), j = 1, 2, N = 0, 1 (k = 1: N = 0), against the sums over the poles: relative difference at most %s (sizes %s to %s)" % (mp.nstr(e5, 3), mp.nstr(min(sizes), 3), mp.nstr(max(sizes), 3)), flush=True)
    # ---- 4
    if x == mp.mpc(0.9, 0.5):
        u = usp(1, 0); rule = Zphi(S, u, us, M=22)
        print("   4. Theorem 121 at u_(1,0) = %s, Gamma(1/4, 1/4): rule term %s" % (mp.nstr(u, 6), mp.nstr(rule, 10)))
        for k in (1, 2, 3):
            t = time.time(); zi = Zgamma(S, u, k, H/2, H/2); co = Zcorr(S, u, k, H/2, H/2, M=30); e = abs(zi - rule - co)
            ok = ok and e < mp.mpf(10)**(-17)*max(1, abs(zi))
            print("      k = %d: integral %s; correction %s; integral - rule - correction: %s   (%.0f s)" % (k, mp.nstr(zi, 10), mp.nstr(co, 10), mp.nstr(e, 3), time.time() - t), flush=True)
print("as stated" if ok else "FAILURE", "(%.0f s)" % (time.time() - T0))
