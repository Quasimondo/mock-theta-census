# S18 (f): sum_{m>0} m*(-2/m)*exp(pi i m^2 w/8)  vs  eta(tau)^3 = sum_{n>=0} (-1)^n (2n+1) q^{(2n+1)^2/8} at tau=(w+1)/2
# Kang-Swisher (4.3) p.2160 gives eta^3 = sum (-1)^n(2n+1) q^{(2n+1)^2/8}. Also checks KS (4.1) bilateral = project's (AL).
from mpmath import mp, mpc, exp, pi, nsum, inf, mpf
mp.dps=30
def kron_m2(m):
    m%=8; return {1:1,3:1,5:-1,7:-1}.get(m,0)
def theta(w): return nsum(lambda m: m*kron_m2(int(m))*exp(pi*1j*m*m*w/8),[1,inf])
def eta3(tau):
    q=exp(2j*pi*tau); return nsum(lambda n: (-1)**int(n)*(2*n+1)*exp(2j*pi*tau*(2*n+1)**2/8),[0,inf])
for w in [mpc(0.3,0.7), mpc(-0.2,1.1)]:
    a=theta(w); b=exp(-1j*pi/8)*eta3((w+1)/2)
    print('w',w,'diff',abs(a-b))
# (AL) vs KS (4.1), and vs mu series
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=(1-a*q**k)
    return p
def mu(q): return nsum(lambda n:(-1)**int(n)*q**(n*n)*poch(q,q*q,int(n))/poch(-q*q,q*q,int(n))**2,[0,200])
def inf_(a,q): return poch(a,q,400)
for q in [mpf('0.3'), mpc(0.2,0.35)]:
    pre=inf_(q,q*q)/inf_(q*q,q*q)
    ks=2*pre*nsum(lambda n: q**(2*n*n+n)/(1+q**(2*n)),[-inf,inf])
    al=pre*(1+4*nsum(lambda k: q**(2*k*k+k)/(1+q**(2*k)),[1,inf]))
    print('q',q,'|KS41-mu|',abs(ks-mu(q)),'|AL-mu|',abs(al-mu(q)))
