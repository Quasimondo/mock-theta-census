"""Addendum v190, §5 Remark 3: two numerical probes for the step that is NOT done (Conjecture 1 with the Bessel series M).
   Nothing here is used in a proof.   Phi_1(u) = -u^2/2 + Li_2(e^{iu})/2, saddle u = iL, L = log((1+sqrt 5)/2), Phi_1(iL) = A0 = pi^2/20.
   (1) On the line Im u = L: sup_v (Re Phi_1 + s Im Phi_1)/(1 + s^2) for 1 <= |s| <= sqrt 15, against V/4.
   (2) The variable S with Phi_1(u) = A0 - S^2/2, S ~ sqrt(beta) (u - iL): its value at u -> 0 (the nearest singular point),
       and the preimage of the circle |S| = 0.75.
   (3) The expansion in tau of the amplitude at u = iy: the terms B_2k (2 tau)^{2k-1} Li_{2-2k}(e^{-y})/(2k)!, y = 0.011
       (the lowest point of the curve of (2)), 0.05, 0.48 (the saddle).
python3 probe.py     20 seconds; mpmath, numpy"""
import numpy as np
from mpmath import mp, mpf, mpc, log, sqrt, pi, polylog, exp, clsin, findroot, nstr, fabs, bernoulli, factorial
mp.dps=20
phi=(1+sqrt(5))/2; L=log(phi); A0=pi**2/20; V=clsin(2,pi/3)
def Phi(u): return -u*u/2+polylog(2,exp(1j*u))/2
worst=mpf(0); at=None
for s in np.linspace(1,float(sqrt(15)),30):
    for sg in (1,-1):
        for v in np.linspace(-6.5,6.5,521):
            f=Phi(1j*L+mpf(float(v))); x=(f.real+sg*mpf(float(s))*f.imag)/(1+mpf(float(s))**2)
            if x>worst: worst=x; at=(sg*s,v)
print('(1) sup = %s at s = %.3f, v = %.3f;  A0/2 = %s;  V/4 = %s'%(nstr(worst,8),at[0],at[1],nstr(A0/2,8),nstr(V/4,8)))
def S(u):
    d=u-1j*L
    return d*sqrt(2*(A0-Phi(u))/(d*d))
print('(2) S(iy) for y = 0.3, 0.1, 0.03, 0.01, 0.001: %s;   sqrt(2 (pi^2/12 - A0)) = %s'%(', '.join(nstr(S(mpc(0,y)),6) for y in ('0.3','0.1','0.03','0.01','0.001')),nstr(sqrt(2*(pi**2/12-A0)),6)))
u=1j*L+mpf('0.3'); pts=[]
for r in np.linspace(0.4,0.75,8): u=findroot(lambda x: S(x)-mpf(float(r)),u)
for th in np.linspace(0,2*np.pi,241):
    u=findroot(lambda x: S(x)-mpf('0.75')*exp(1j*mpf(float(th))),u); pts.append(u)
print('    preimage of |S| = 0.75 (240 points, by continuation): min Im u = %s, min |1 - e^{iu}| = %s, closed: %s'%(nstr(min(p.imag for p in pts),4),nstr(min(fabs(1-exp(1j*p)) for p in pts),4),fabs(pts[0]-pts[-1])<mpf(10)**(-12)))
print('    0.75^2/2 = %s against A0 - V/4 = %s'%(nstr(mpf('0.75')**2/2,5),nstr(A0-V/4,5)))
print('(3) the terms k = 1, ..., 8 of the expansion of the amplitude in tau, at tau = 0.01, and the ratio of the last two against (tau/(pi y))^2 * 14 * 13:')
for y in (mpf('0.011'),mpf('0.05'),mpf('0.48')):
    w=exp(-y); tau=mpf('0.01'); r=[fabs(bernoulli(2*k)*(2*tau)**(2*k-1)/factorial(2*k)*polylog(2-2*k,w)) for k in range(1,9)]
    print('    y = %s: %s;  %s against %s'%(nstr(y,3),', '.join(nstr(x,3) for x in r),nstr(r[7]/r[6],5),nstr((tau/(pi*y))**2*182,5)))
