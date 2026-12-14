"""Independent check of addendum v226 (Claude Opus, 14 Dec 2026). Own code: G(s; q) summed directly in Arb balls (python-flint);
beta_j from my own recipe_ball of psi_star/v214/check_v214.py (exact recipe (S) in balls; nothing from large_orders.py or stokes.py);
e1, o1, e2 from their definitions (even and odd n of G(i; p), even n of G(ip; p)).
 1. Observation M93 at |tau| = 1/40, 1/50 and log|p| = -9.2, -4.6, -3.2 (J* <= 60 is the range of my beta_j; |tau| = 1/60 needs
    J* = 62 and is not computed): |F_i - e1(p)| and |F_{-i} + o1(p)| against the last term of the cut series.
 2. The candidates of §1: |F_i - O(-p)|, |F_i - e2(p)| (= |p|^3?), |F_{-i} + o2(p)| at the largest |p|.
 3. §2 (a), (c) as identities between the measured quantities: O(-q) = (1+i)/2 S+ O(-p); e1(q) = S+ G(-i; p)/2, o1(q) = S+ G(i; p)/2."""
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
for invt in (40, 50):
    for logp in (-9.2, -4.6, -3.2):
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
        if logp == -3.2:
            print(f'    §1 candidates: |F_i - O(-p)| = {abs(Fi - (e1 + acb(0, 1)*o1)).str(3, radius=False)}, |F_i - e2| = {abs(Fi - e2).str(3, radius=False)} (|p|^3 = {(abs(p)**3).str(3, radius=False)}), |F_-i + o2| = {abs(Fm + o2).str(3, radius=False)}')
print(f'{"ALL OK" if ok else "SOME FAILED"}  ({time.time() - t0:.0f} s)')
