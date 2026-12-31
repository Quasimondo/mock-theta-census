# Alfes-Ono-Swaminathan arXiv:2607.13159v2, Theorem 1.1 (1.7), p. 3: numerical check
from mpmath import mp, mpf, mpc, qp
mp.dps=30
def G(d,y,q): return qp(y**d*q**d,q**d)/qp(y*q,q)
def X(j,d,x,q,N=80): return sum(q**(n*n+j*n)*G(d,x*q**n,q) for n in range(N))
for (m,x,q) in [(2,mpf('0.37'),mpf('0.3')),(3,mpc('0.2','0.5'),mpc('0.1','0.35')),(2,mp.e**(2j*mp.pi/5),mpf('0.4'))]:
    d=2*m+1; C=sum(x**r for r in range(d))
    for j in (-1,0,2):
        lhs=sum(x**r*X(j+r-2,d,x,q) for r in range(d))-q**(j-1)*X(j,d,x,q)
        print(m,j,mp.nstr(abs(lhs-C*G(d,x,q)),3))
