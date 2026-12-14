"""Independent check of addendum v86 (Claude Opus, 14 Dec 2026). Own code: ../v88/check_lib_v88.py (Appell-Lerch sums m(x, B, d),
Hi, t_n, Tt, Theta_d, the three solutions G^(k); the integrals I, J0 below the axis by quadrature with the product for 1/Phi_b).
Nothing from law_q.py or the stress-test scripts. Parts (run with the part names as arguments; default all):
 m   (m1)-(m3) at Q = 0.21 + 0.13i; Theorem 87 (a), (b), (c) for d = -1, 0.4 + 0.9i, i Q^{1/4}; the equation of G_d at general z;
     the three solutions agree on the lattice z = -Q^k and differ off it.
 M4  Observation M4 below the axis: G1 = L[G1], G2 = L[G3], G3 = L[G2] with L of §0 item 4 typed in from the text; B0'(1/2) by
     Cauchy's formula on a circle of radius 0.04 around c0 = 1/2 (16 points) instead of a difference quotient; controls.
 M5  x -> x + 1 (log Q -> log Q - 2 pi i): G1 <-> G2, G3 fixed.
 M6  radial limits Q = e^{-eps}: G2 -> 1, growth of G1, G3 (against the table of §4); Q = -e^{-eps} at z = 0.7 - 0.4i.
 z1  §5: max |G(1; q)| and max |G(-1; q)| on circles, radial values at eps = 0.0025 against the finite sums (double precision)."""
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v88'))
from check_lib_v88 import *
t0 = time.time(); ok = True
def report(name, val, tol):
    global ok
    good = val < tol; ok &= good
    print(f'{name}: {mp.nstr(val, 3)}  {"ok" if good else "FAIL"}', flush=True)
parts = sys.argv[1:] or ['m', 'M4', 'M5', 'M6', 'z1']
if 'm' in parts:
    mp.mp.dps = 32
    B = mp.mpc(0.21, 0.13)
    worst = 0
    for xx, d in ((mp.mpc(0.7, -0.4), mp.mpc(0.4, 0.9)), (mp.mpc(-1.3, 0.2), mp.mpc(-0.6, 0.35)), (mp.mpc(0.2, 1.1), mp.mpc(2.1, -0.5))):
        worst = max(worst, abs(mAL(B*xx, B, d) - 1 + xx*mAL(xx, B, d)), abs(mAL(xx, B, d) - mAL(1/xx, B, 1/d)/xx), abs(mAL(xx, B, B*d) - mAL(xx, B, d)))
    report('m. (m1), (m2), (m3) with B = 0.21 + 0.13i at three (x, d)', worst, 1e-28)
    S = Side(logQ=mp.log(mp.mpc(0.21, 0.13)), N=70, R=50)
    Q = S.Q; q4 = S.Qp(mp.mpf(1)/4)
    for d in (mp.mpc(-1), mp.mpc(0.4, 0.9), 1j*q4):
        wa = wb = wc = we = 0
        for ze in (mp.mpc(0.7, -0.4), mp.mpc(1.1, 0.6), mp.mpc(-0.3, 0.9)):
            wa = max(wa, abs(S.Th(ze, d) - ze*S.Qp(-mp.mpf(3)/4)*S.Th(ze*S.Qp(-mp.mpf(1)/2), d) - 1))
            wb = max(wb, abs(S.Th(ze, d) + q4/ze + S.Th(1/ze, 1/d)/ze**2))
            nahm = mp.fsum((-ze)**j*S.Qp(mp.mpf(j*j)/4)/S.poch[j]*mAL(-ze*S.Qp(-mp.mpf(2*j + 1)/4), S.Qp(mp.mpf(1)/2), d, S.R) for j in range(S.N))
            wc = max(wc, abs(S.Tthat(ze, d) - nahm))
            z = -ze**2
            we = max(we, abs(S.Gd(z, d) - 1 - (z/Q)*S.Gd(z/Q, d) + (z/Q**2)*S.Gd(z/Q**2, d)))
        report(f'm. Theorem 87 (a) d = {mp.nstr(d, 3)}', wa, 1e-27)
        report(f'   Theorem 87 (b)', wb, 1e-27)
        report(f'   Theorem 87 (c) (Nahm sum with Appell-Lerch weights)', wc, 1e-25)
        report(f'   equation G_d(z) = 1 + (z/Q) G_d(z/Q) - (z/Q^2) G_d(z/Q^2) at three z', we, 1e-25)
    for k in (-1, 0, 1, 2):
        z = -Q**k; g = [S.G(z, j) for j in (1, 2, 3)]
        report(f'm. lattice z = -Q^{k}: |G1 - G2|, |G2 - G3| (|G| = {mp.nstr(abs(g[0]), 4)})', max(abs(g[0] - g[1]), abs(g[1] - g[2])), 1e-25)
    z = mp.mpc(0.7, -0.4); g = [S.G(z, j) for j in (1, 2, 3)]
    print(f'   off the lattice (z = 0.7 - 0.4i): |G1 - G2| = {mp.nstr(abs(g[0] - g[1]), 3)}, |G2 - G3| = {mp.nstr(abs(g[1] - g[2]), 3)}')
    for k in (1, 2, 3):
        dd = S.sets()[k][0]; pol = -S.Qp(-mp.mpf(1)/2)/dd**2          # a pole of G_d: z in -d^{-2} Q^{Z + 1/2}
        print(f'   G^({k}) near its pole set: |G({mp.nstr(pol, 3)} (1 + 1e-8))| = {mp.nstr(abs(S.G(pol*(1 + mp.mpf(10)**-8), k)), 3)}')
if 'M4' in parts:
    mp.mp.dps = 22
    def B0(x, c0, a):
        p = Pt(x, c0); a1 = a - c0; T = p.T(a)
        return p.J0(a1, eta=0) - p.wt*p.I(a1 - 1, eta=0) + p.wt*T/p.P*p.I(a1, eta=0)
    def B0prime(x, a, r=mp.mpf('0.04'), N=16):
        vals = [B0(x, mp.mpf(0.5) + r*mp.expj(2*pi*k/N), a) for k in range(N)]
        return mp.fsum(v*mp.expj(-2*pi*k/N) for k, v in enumerate(vals))/(N*r)
    def Lop(x, a, g, Bp):
        b = mp.sqrt(x); P = mp.exp(1j*pi/x); Q = mp.exp(-2j*pi*x); T = mp.exp(1j*pi*(2*a - 1)/x)
        p = Pt(x, mp.mpf(0.5)); a1 = a - mp.mpf(0.5)
        nu = -(1/(2*pi*b))*qp(P**2, P**2)*mp.exp(-1j*pi*a + 1j*pi/(4*x) - 1j*pi*a/x)/(mp.exp(1j*pi*x/4)*qp(Q, Q))
        return nu*(Bp + (2j*pi/x)*(-T/P*p.I(a1 - 1, eta=0)*g(-T/P**2) + T**2/P**4*p.I(a1, eta=0)*g(-T/P**4)))
    pts = [(mp.mpc(0.3, -0.6), mp.mpc(0.37, 0.1)), (mp.mpc(0.3, -0.6), mp.mpc(0.45, 0.2)), (mp.mpc(0.3, -0.6), mp.mpf(0.5)),
           (mp.mpc(-0.4, -0.7), mp.mpc(0.6, -0.05)), (mp.mpc(-0.4, -0.7), mp.mpf(0.5) + mp.mpc(-0.4, -0.7))]
    for x, a in pts:
        S = Side(x); D = Side(-1/x)                                      # the dual side at the nome P^2 = e^{-2 pi i (-1/x)}
        Bp = B0prime(x, a); z = mp.exp(2j*pi*a)
        Gl = {k: S.G(z, k) for k in (1, 2, 3)}
        Lr = {k: Lop(x, a, (lambda w, k=k: D.G(w, k)), Bp) for k in (1, 2, 3)}
        lat = abs(Gl[1] - Gl[2]) < 1e-15
        report(f'M4 x = {mp.nstr(x, 2)}, a = {mp.nstr(a, 3)}: |B0(1/2)| = {mp.nstr(abs(B0(x, mp.mpf(0.5), a)), 2)}; |G| = {mp.nstr(abs(Gl[1]), 3)}, {mp.nstr(abs(Gl[2]), 3)}, {mp.nstr(abs(Gl[3]), 3)}; controls G2 - L[G2]: {mp.nstr(abs(Gl[2] - Lr[2]), 2)}, G1 - L[G2]: {mp.nstr(abs(Gl[1] - Lr[2]), 2)}; max of |G1 - L[G1]|, |G2 - L[G3]|, |G3 - L[G2]|',
               max(abs(Gl[1] - Lr[1]), abs(Gl[2] - Lr[3]), abs(Gl[3] - Lr[2])), 1e-16)
        if not lat and min(abs(Gl[2] - Lr[2]), abs(Gl[1] - Lr[2])) < 1e-3: ok = False; print('  control did not fail: FAIL')
if 'M5' in parts:
    mp.mp.dps = 32
    for x in (mp.mpc(0.3, -0.6), mp.mpc(-0.4, -0.7)):
        S0 = Side(x, N=70, R=50); S1 = Side(logQ=-2j*pi*(x + 1), N=70, R=50)
        for z in (mp.mpc(0.7, -0.4), mp.mpc(1.07, 0.73)):
            A = {k: S0.G(z, k) for k in (1, 2, 3)}; Bv = {k: S1.G(z, k) for k in (1, 2, 3)}
            good = max(abs(Bv[1] - A[2]), abs(Bv[2] - A[1]), abs(Bv[3] - A[3]))
            other = min(abs(Bv[1] - A[1]), abs(Bv[2] - A[2]), abs(Bv[1] - A[3]), abs(Bv[3] - A[1]), abs(Bv[2] - A[3]), abs(Bv[3] - A[2]))
            report(f'M5 x = {mp.nstr(x, 2)}, z = {mp.nstr(z, 3)}: smallest of the six other differences {mp.nstr(other, 3)}; G1(x+1) - G2(x), G2(x+1) - G1(x), G3(x+1) - G3(x)', good, 1e-28)
if 'M6' in parts:
    seq = {}
    for eps in (mp.mpf(1)/40, mp.mpf(1)/80, mp.mpf(1)/120):
        big = float(pi**2/(6*eps)/mp.log(10))                            # 1/(Q;Q)_n is up to about 10^big
        mp.mp.dps = int(2*big) + 40
        N = int(mp.sqrt(4*(mp.mp.dps*2.31 + big*2.31)/eps)) + 10
        S = Side(logQ=-eps, N=N, R=N)
        for z in (mp.mpc(0.7, -0.4), mp.expj(0.6), mp.mpc(2, 0.5), mp.mpc(-0.5, 0.3)):
            g = [S.G(z, k) for k in (1, 2, 3)]; seq.setdefault(complex(z), []).append(g[1])
            print(f'M6 Q = e^-eps, eps = 1/{int(mp.nint(1/eps))}, z = {mp.nstr(z, 3)}: |G2 - 1| = {mp.nstr(abs(g[1] - 1), 3)}, |G1| = {mp.nstr(abs(g[0]), 3)}, |G3| = {mp.nstr(abs(g[2]), 3)}, |G1 - G3| = {mp.nstr(abs(g[0] - g[2]), 3)}', flush=True)
    for z, (g40, g80, g120) in seq.items():                          # G2 = 1 + c1 eps + c2 eps^2 + ...: extrapolate to eps = 0
        lim = g40/2 - 4*g80 + 9*g120/2                                  # the quadratic through (1/40, 1/80, 1/120) at 0
        report(f'M6 z = {mp.nstr(mp.mpc(z), 3)}: |G2 - 1| at eps = 1/40, 1/80, 1/120: {mp.nstr(abs(g40 - 1), 2)}, {mp.nstr(abs(g80 - 1), 2)}, {mp.nstr(abs(g120 - 1), 2)}; quadratic extrapolation to eps = 0, |lim - 1|', abs(lim - 1), 1e-3)
    for eps in (mp.mpf(1)/40, mp.mpf(1)/80):
        big = float(pi**2/(24*eps)/mp.log(10)) + 5
        mp.mp.dps = int(2*big) + 40
        N = int(mp.sqrt(4*(mp.mp.dps*2.31 + big*2.31)/eps)) + 10
        S = Side(logQ=1j*pi - eps, N=N, R=N); z = mp.mpc(0.7, -0.4)
        g = [S.G(z, k) for k in (1, 2, 3)]
        print(f'M6 Q = -e^-eps, eps = 1/{int(mp.nint(1/eps))}, z = 0.7 - 0.4i: G1, G2, G3 = {mp.nstr(g[0], 8)}, {mp.nstr(g[1], 8)}, {mp.nstr(g[2], 8)} (the member at q = -1: 1 - 2z = -0.4 + 0.8i)', flush=True)
if 'z1' in parts:
    import numpy as np
    def Gser(z, q):
        out = np.ones_like(q); term = np.ones_like(q); n = 0
        while True:
            n += 1; term = term*z*q**n*(1 - q**n)
            out += term
            if np.max(np.abs(term)) < 1e-18 and n > 20: return out
    rows = {0.02: (17.0, 0.091, 8.4), 0.01: (49.9, 0.049, 12.6), 0.005: (316, 0.028, 17.9)}
    for eps, (m1, ang, mm1) in rows.items():
        th = 2*np.pi*np.arange(4001)/4001; q = np.exp(-eps + 1j*th)
        g1 = np.abs(Gser(1, q)); gm = np.abs(Gser(-1, q)); i = int(np.argmax(g1))
        ang_i = min(th[i], 2*np.pi - th[i])/(2*np.pi)
        good = abs(g1.max() - m1) < 0.06*m1 and abs(ang_i - ang) < 0.003 and abs(gm.max() - mm1) < 0.06*mm1
        ok &= good
        print(f'z1 eps = {eps}: max |G(1;q)| = {g1.max():.4g} at |arg q|/2pi = {ang_i:.4f} (text {m1}, {ang}); max |G(-1;q)| = {gm.max():.4g} (text {mm1})  {"ok" if good else "FAIL"}')
    eps = 0.0025
    for zeta, fin in ((1, 1), (-1, -1), (np.exp(2j*np.pi/3), 4 + 1.732j), (np.exp(2j*np.pi/5), 9.354 + 2.992j), (np.exp(4j*np.pi/5), 2.646 + 5.792j)):
        v = Gser(1, np.array([zeta*np.exp(-eps)]))[0]
        n = 1; tot = 1; term = 1                               # the finite sum at the root of unity
        while abs(term) > 0 and n < 100:
            term = term*zeta**n*(1 - zeta**n); tot += term; n += 1
            if abs(term) < 1e-12: break
        print(f'z1 radial value at q = zeta e^-0.0025, zeta = {np.round(zeta, 4)}: {v:.4f}; finite sum {tot:.4f} (text {fin})')
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
