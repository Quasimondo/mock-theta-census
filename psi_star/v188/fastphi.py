"""Addendum v188: the limit values of a census function at e(h/N) by one discrete Fourier transform of length N.
   The inner sum of the finite double sum (Theorem 156 of v165 for N odd, Theorem 184 of v179 for N even; notation of v184)
   depends on the outer index r only through zeta^{b r s}, so all N inner sums are one transform.
python3 fastphi.py     a few seconds; python-flint; reads ../../census2/cands2.json, imports ../v184/partner.py; checks against the direct double sum"""
import sys, os
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','v184'))
from flint import acb, arb, ctx
KEYS=('a','b','c','d','e','s1','s2')
def fastphi(x,h,N,digits=80):
    """the limit value at e(h/N), ball arithmetic; the working precision is 0.48 N + 3.4 digits + 150 bits"""
    a,b,c,d,e,s1,s2=[x[k] for k in KEYS]
    h%=N; ctx.prec=int(0.48*N+3.4*digits)+150
    zp=[(acb(0,2*h*k)*acb.pi()/N).exp() for k in range(N)]
    t=(h*b)%N                                   # zeta^{b r s} = e(t r s/N)
    if N%2==1:
        P=[acb(1)]
        for r in range(1,N): P.append(P[-1]*(1+zp[r]))
        u=[s2**s*zp[((c*s*s+e*s)//2)%N]/P[s] for s in range(N)]
        D=acb.dft(u)                            # D[k] = sum_s u_s e(-sk/N)
        tot=acb(0)
        for r in range(N): tot+=s1**r*zp[((a*r*r+d*r)//2)%N]/P[r]*D[(-t*r)%N]
        v=tot/((1-arb(s1)/2)*(1-arb(s2)/2))
    else:
        M=N//2; P=[acb(1)]
        for j in range(1,M): P.append(P[-1]*(1+zp[j]))
        u=[acb(0)]*N
        for jp in range(1,M+1): u[jp]=s2**jp*zp[(((c-1)*jp*jp-(e-1)*jp)//2)%N]*P[jp-1]
        D=acb.dft(u); tot=acb(0)
        for j in range(1,M+1): tot+=s1**j*zp[(((a-1)*j*j-(d-1)*j)//2)%N]*P[j-1]*D[(-t*j)%N]
        v=4*tot
    assert v.rad()<abs(v).mid()*arb(10)**(-digits)
    return v
def strs(v,digits):
    return v.real.str(digits+5,radius=False),v.imag.str(digits+5,radius=False)
if __name__=='__main__':
    from partner import cands, phi
    worst=0
    for fid in (3711,437,681):
        x=cands[fid]
        for N,h in ((41,-1),(99,5),(100,-1),(34,7)):
            v=phi(x,h,N); w=fastphi(x,h,N)
            worst=max(worst,float((v-w).abs_upper()/v.abs_lower()))
    print('largest relative difference between the transform and the direct double sum (three functions, four roots): %.1e'%worst)
    print('all checks passed: %s'%(worst<1e-50))
