# Two Lambert forms of mu(q) both attributed to Andrews-Berndt, Lost Notebook II, Entry 12.2.1:
# (i) Lovejoy-Osburn arXiv:1304.1905 p.5: mu(q) = 2 (q;q^2)/(q^2;q^2) sum_{n in Z} q^{2n^2+n}/(1+q^{2n})
# (ii) Hikami math-ph/0604007 (15), p.3: mu = h2(q) = (q)_inf/(q^2;q^2)^2 sum_{n in Z} q^{n(n+1)/2}/(1+q^n) + 1/2 (q)^5/(q^2;q^2)^4
# Also T2 (3.9) of Lovejoy-Osburn: sum (-1;q^2)_n (q;q^2)_n q^{n^2+n}/((q^2;q^2)_n (-q)_{2n}) = 2(-q^2;q^2)/(q^2;q^2) sum (-1)^n q^{2n^2+n}/(1+q^{2n})
from mpmath import mp, mpf, mpc, nsum, inf
mp.dps=30
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=(1-a*q**k)
    return p
def mu(q): return nsum(lambda n:(-1)**int(n)*q**(n*n)*poch(q,q*q,int(n))/poch(-q*q,q*q,int(n))**2,[0,150])
I=lambda a,q: poch(a,q,600)
for q in [mpf('0.45'), mpc(0.15,0.5)]:
    i=2*I(q,q*q)/I(q*q,q*q)*nsum(lambda n:q**(2*n*n+n)/(1+q**(2*n)),[-inf,inf])
    ii=I(q,q)/I(q*q,q*q)**2*nsum(lambda n:q**(n*(n+1)/2)/(1+q**n),[-inf,inf])+I(q,q)**5/(2*I(q*q,q*q)**4)
    T2=nsum(lambda n: poch(-1,q*q,int(n))*poch(q,q*q,int(n))*q**(n*n+n)/(poch(q*q,q*q,int(n))*poch(-q,q,2*int(n))),[0,150])
    T2r=2*I(-q*q,q*q)/I(q*q,q*q)*nsum(lambda n:(-1)**int(n)*q**(2*n*n+n)/(1+q**(2*n)),[-inf,inf])
    print(q,'|i-mu|',abs(i-mu(q)),'|ii-mu|',abs(ii-mu(q)),'|T2 (3.9)|',abs(T2-T2r))
