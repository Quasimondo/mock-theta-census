"""Independent check of addendum v226 (Claude Opus, 14 Dec 2026). Own code: G(s; q) summed directly in Arb balls (python-flint);
beta_j from my own recipe_ball of psi_star/v214/check_v214.py (exact recipe (S) in balls; nothing from large_orders.py or stokes.py);
e1, o1, e2 from their definitions (even and odd n of G(i; p), even n of G(ip; p)).
 1. Observation M93 at |tau| = 1/40, 1/50 and log|p| = -9.2, -4.6, -3.2 (J* <= 60 is the range of my beta_j; |tau| = 1/60 needs
    J* = 62 and is not computed): |F_i - e1(p)| and |F_{-i} + o1(p)| against the last term of the cut series.
 2. The candidates of §1: |F_i - O(-p)|, |F_i - e2(p)| (= |p|^3?), |F_{-i} + o2(p)| at the largest |p|.
 3. §2 (a), (c) of the first version (now in §1 and §3) as identities between the measured quantities: O(-q) = (1+i)/2 S+ O(-p);
    e1(q) = S+ G(-i; p)/2, o1(q) = S+ G(i; p)/2.
 4. Observation M94 (added to v226 after parts 1-3 were run):
    (a) K- = o1 G(i) + e1 G(-i) against the cut series S- and K+ = e2 G(i) + o2 G(-i) against S+ at the points of part 1 and at
        log|p| = -2.5; |K-/S- - A1(p) O(-p)| with A1 = e1 - i o1;
    (b) K+ and K- against Pade-Borel sums of S+ and S- from my 60 beta_j (Pade [29/29] and [26/26], rays psi = 35, 45, 55 degrees;
        the text used beta_j to j = 110), at four of the nine points of the table;
    (c) the order p^0 at |tau| = 1/30 (arg 30, 45 degrees) and 1/40 (45 degrees): (G(i) - S+)/S- small, G(-i)/S- = 1;
    §3: e1 e2 - o1 o2 = 1 at the points of (a), which with M94 gives (G(i), G(-i)) = W^T (S+, S-)."""
import os, sys, io, contextlib, time
from flint import arb, acb, ctx
t0 = time.time()
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v214', 'check_v214.py')).read()
cut = src.index("t = time.time(); al = recipe_ball")
ns = {'__name__': 'v214'}; cwd = os.getcwd(); os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'v214'))
with contextlib.redirect_stdout(io.StringIO()): exec(src[:cut], ns)
os.chdir(cwd)
ctx.prec = 400
beta = ns['recipe_ball'](acb(arb(-1)/2, -arb(3).sqrt()/2), 60)
print(f'beta_j, j < 60, from my recipe_ball: beta_1 = {beta[1].str(12, radius=False)} (v216: -17 sqrt3 i/216 = {(-17*arb(3).sqrt()/216).str(12)} i)')
ok = True
def tau_of(invt, logp):
    r = arb(1)/invt; th = (-arb(logp)*r/arb.pi()**2).acos()     # logp is a decimal: exact float -> arb
    return acb(r*th.cos(), r*th.sin()), th
def Gs(s, invt, logp, prec):
    old = ctx.prec; ctx.prec = prec
    q = (-tau_of(invt, logp)[0]).exp()
    tot = acb(1); t = acb(1); m = 0; tiny = arb(2)**(-prec + 40); peak = arb(1)
    while True:
        m += 1; qm = q**m
        t = t*s*qm/(1 - qm*qm); tot += t
        a = abs(t)
        if a > peak: peak = a
        if m > 50 and a < tiny*peak: break
    ctx.prec = old; return tot
def dual_parts(p, N=60):
    e1 = acb(0); o1 = acb(0); e2 = acb(0); o2 = acb(0); poch = acb(1); i = acb(0, 1)
    for n in range(N):
        if n: poch *= 1 - p**(2*n)
        base = p**(n*(n + 1)//2)/poch
        t1 = i**n*base; t2 = (i*p)**n*base
        if n % 2 == 0: e1 += t1; e2 += t2
        else: o1 += t1; o2 += t2
    return e1, o1, e2, o2
pi = arb.pi()
m94 = []
for invt in (40, 50):
    for logp in (-9.2, -4.6, -3.2, -2.5):
        ctx.prec = 300
        V = acb(arb(1)/2, arb(3).sqrt()/2).polylog(2).imag          # Cl2(pi/3) = Im Li2(e^{i pi/3})
        tau, th = tau_of(invt, logp)
        q = (-tau).exp(); p = (-pi**2/tau).exp()
        terms = [abs(beta[j]*tau**j) for j in range(60)]
        Js = min(range(5, 60), key=lambda j: float(terms[j].mid()))
        S = (arb(2)/arb(3).sqrt()).sqrt()*(acb(0, 1)*V/(2*tau)).exp()*sum((beta[j]*tau**j for j in range(Js)), acb(0))
        last = terms[Js]/abs(sum((beta[j]*tau**j for j in range(Js)), acb(0)))
        grow = float((pi**2/(12*tau.real)).mid())/0.6931 + 400
        prec = int(grow) + 300
        Gi = Gs(acb(0, 1), invt, logp, prec); Gm = Gs(acb(0, -1), invt, logp, prec)
        ctx.prec = 300
        e1, o1, e2, o2 = dual_parts(p)
        Fi = Gi/S; Fm = Gm/S
        d1 = abs(Fi - e1); d2 = abs(Fm + o1)
        good = float(d1.mid()) < 50*float(last.mid()) and float(d2.mid()) < 50*float(last.mid()) and float(Gi.rad()) < 1e-30*float(abs(Gi).mid())
        ok &= good
        print(f'1/|tau| = {invt}, log|p| = {logp}: theta = {th.str(6, radius=False)}, |p| = {abs(p).str(3, radius=False)}, J* = {Js}, last term {last.str(2, radius=False)}, prec {prec} bits: '
              f'|F_i - e1| = {d1.str(2, radius=False)}, |F_-i + o1| = {d2.str(2, radius=False)} ({float(d1.mid())/float(last.mid()):.1f}, {float(d2.mid())/float(last.mid()):.1f} x last); |F_i - 1| = {abs(Fi - 1).str(2, radius=False)}, |F_-i| = {abs(Fm).str(2, radius=False)}  {"ok" if good else "FAIL"}', flush=True)
        # §2 (a), (c)
        Oq = (1 + acb(0, 1))/2*Gi + (1 - acb(0, 1))/2*Gm
        a_ = abs(Oq/S - (1 + acb(0, 1))/2*(e1 + acb(0, 1)*o1))
        c1 = abs(((Gi + Gm)/2)/S - (e1 - o1)/2); c2 = abs(((Gi - Gm)/2)/S - (e1 + o1)/2)
        print(f'    §2 (a) |O(-q)/S+ - (1+i)/2 O(-p)| = {a_.str(2, radius=False)};  §2 (c) |e1(q)/S+ - G(-i;p)/2| = {c1.str(2, radius=False)}, |o1(q)/S+ - G(i;p)/2| = {c2.str(2, radius=False)}')
        # M94 (a)
        Sm = (arb(2)/arb(3).sqrt()).sqrt()*(-acb(0, 1)*V/(2*tau)).exp()*sum((beta[j].conjugate()*tau**j for j in range(Js)), acb(0))
        Km = o1*Gi + e1*Gm; Kp = e2*Gi + o2*Gm
        A1 = e1 - acb(0, 1)*o1
        dm = abs(Km/Sm - 1); dp = abs(Kp/S - 1)
        good = float(dm.mid()) < 5*float(last.mid()) and float(dp.mid()) < 50*float(last.mid()); ok &= good
        m94.append((invt, logp, dm, dp))
        print(f'    M94 (a): |K-/S- - 1| = {dm.str(2, radius=False)} ({float(dm.mid())/float(last.mid()):.2f} x last term), |K-/G(i;q)| = {abs(Km/Gi).str(2, radius=False)}, |K-/S- - A1 O(-p)| = {abs(Km/Sm - A1*(e1 + acb(0, 1)*o1)).str(2, radius=False)} (|p|^2 = {(abs(p)**2).str(2, radius=False)}), |K+/S+ - 1| = {dp.str(2, radius=False)};  e1 e2 - o1 o2 - 1 = {abs(e1*e2 - o1*o2 - 1).str(2, radius=False)}  {"ok" if good else "FAIL"}', flush=True)
        if logp == -3.2:
            print(f'    §1 candidates: |F_i - O(-p)| = {abs(Fi - (e1 + acb(0, 1)*o1)).str(3, radius=False)}, |F_i - e2| = {abs(Fi - e2).str(3, radius=False)} (|p|^3 = {(abs(p)**3).str(3, radius=False)}), |F_-i + o2| = {abs(Fm + o2).str(3, radius=False)}')
# M94 (b): Pade-Borel sums with mpmath
import mpmath as mp
mp.mp.dps = 60
bm = [mp.mpc(mp.mpf(b.real.mid().str(70, radius=False)), mp.mpf(b.imag.mid().str(70, radius=False))) for b in beta]
Vm = mp.clsin(2, mp.pi/3); pref = mp.sqrt(2/mp.sqrt(3))
def borel_sum(coef, tau, psi, M):
    bc = [coef[j + 1]/mp.factorial(j) for j in range(2*M + 1)]          # B(zeta) = sum_{j>=1} c_j zeta^{j-1}/(j-1)!
    pn, pd = mp.pade(bc, M, M)
    w = mp.expj(psi)
    f = lambda r: mp.exp(-r*w/tau)*mp.polyval(pn[::-1], r*w)/mp.polyval(pd[::-1], r*w)*w
    return coef[0] + mp.quad(f, [0, abs(tau), 4*abs(tau), 16*abs(tau), mp.inf])
def Gm_(s_, tau):
    q = mp.exp(-tau); tot = mp.mpc(1); t = mp.mpc(1); m = 0; peak = 1
    while True:
        m += 1; t *= s_*q**m/(1 - q**(2*m)); tot += t; peak = max(peak, abs(t))
        if m > 30 and abs(t) < peak*mp.mpf(10)**(-mp.mp.dps - 5): return tot
def parts_m(p, N=60):
    e1 = o1 = e2 = o2 = mp.mpc(0); poch = mp.mpc(1)
    for n in range(N):
        if n: poch *= 1 - p**(2*n)
        base = p**(n*(n + 1)//2)/poch; t1 = 1j**n*base; t2 = (1j*p)**n*base
        if n % 2 == 0: e1 += t1; e2 += t2
        else: o1 += t1; o2 += t2
    return e1, o1, e2, o2
bconj = [mp.conj(b) for b in bm]
for r, deg in ((mp.mpf('0.1'), 60), (mp.mpf('0.15'), 80), (mp.mpf('0.2'), 85), (mp.mpf('0.3'), 87)):
    tau = r*mp.expj(mp.radians(deg)); p = mp.exp(-mp.pi**2/tau)
    mp.mp.dps = 60 + int(float(mp.pi**2/(12*mp.re(tau)))/2.3)
    Gi, Gmm = Gm_(1j, tau), Gm_(-1j, tau)
    mp.mp.dps = 60
    e1, o1, e2, o2 = parts_m(p)
    Kp = e2*Gi + o2*Gmm; Km = o1*Gi + e1*Gmm
    SBp = []; SBm = []
    for M, psi in ((29, 45), (26, 45), (29, 35), (29, 55)):
        SBp.append(pref*mp.exp(1j*Vm/(2*tau))*borel_sum(bm, tau, mp.radians(psi), M))
        SBm.append(pref*mp.exp(-1j*Vm/(2*tau))*borel_sum(bconj, tau, mp.radians(psi), M))
    spp = max(abs(x/SBp[0] - 1) for x in SBp); spm = max(abs(x/SBm[0] - 1) for x in SBm)
    dp = abs(Kp/SBp[0] - 1); dm = abs(Km/SBm[0] - 1)
    good = dp < 100*spp + mp.mpf(10)**-40 and dm < 100*spm + mp.mpf(10)**-40; ok &= good
    print(f'M94 (b) |tau| = {r}, arg {deg} deg: |p| = {mp.nstr(abs(p), 2)}, |S-/S+| = {mp.nstr(abs(SBm[0]/SBp[0]), 2)}; spread of my Pade-Borel sums {mp.nstr(spp, 2)} (S+), {mp.nstr(spm, 2)} (S-); |K+/S+B - 1| = {mp.nstr(dp, 2)}, |(K+ - S+B)/K-| = {mp.nstr(abs((Kp - SBp[0])/Km), 2)}, |K-/S-B - 1| = {mp.nstr(dm, 2)}  {"ok" if good else "FAIL"}', flush=True)
# M94 (c): the order p^0 at moderate directions
for invt, deg in ((30, 30), (30, 45), (40, 45)):
    ctx.prec = 300
    def tauc(): return acb(arb(1)/invt*arb(deg*arb.pi()/180).cos(), arb(1)/invt*arb(deg*arb.pi()/180).sin())
    tau = tauc()
    terms = [abs(beta[j]*tau**j) for j in range(60)]
    Js = min(range(5, 60), key=lambda j: float(terms[j].mid()))
    Sp = (arb(2)/arb(3).sqrt()).sqrt()*(acb(0, 1)*V/(2*tau)).exp()*sum((beta[j]*tau**j for j in range(Js)), acb(0))
    Sm = (arb(2)/arb(3).sqrt()).sqrt()*(-acb(0, 1)*V/(2*tau)).exp()*sum((beta[j].conjugate()*tau**j for j in range(Js)), acb(0))
    prec = int(float((pi**2/(12*tau.real)).mid())/0.6931) + 500
    old = ctx.prec; ctx.prec = prec; tq = tauc(); q = (-tq).exp()
    def Gq(s_):
        tot = acb(1); t = acb(1); m = 0; peak = arb(1)
        while True:
            m += 1; qm = q**m; t = t*s_*qm/(1 - qm*qm); tot += t
            if abs(t) > peak: peak = abs(t)
            if m > 50 and abs(t) < peak*arb(2)**(-prec + 40): return tot
    Gi, Gmm = Gq(acb(0, 1)), Gq(acb(0, -1)); ctx.prec = old
    lastrel = terms[Js]/abs(sum((beta[j]*tau**j for j in range(Js)), acb(0)))
    a1 = abs((Gi - Sp)/Sm); a2 = abs(Gmm/Sm - 1)
    good = float(a2.mid()) < 1e-12 and float(a1.mid()) < 1e-3; ok &= good
    print(f'M94 (c) |tau| = 1/{invt}, arg {deg} deg: |S-/S+| = {abs(Sm/Sp).str(2, radius=False)}, last term {lastrel.str(2, radius=False)}; |(G(i) - S+)/S-| = {a1.str(2, radius=False)}, |G(-i)/S- - 1| = {a2.str(2, radius=False)}  {"ok" if good else "FAIL"}', flush=True)
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
