# L20: McIntosh, The H and K family (CJM 64 (2012)) (2.3)/(2.7), (3.1) vs v288 Lemma P409 (1), (2)
from mpmath import mp, mpf, mpc
mp.dps=30
def poch(a,q,n):
    p=mpf(1)
    for k in range(n): p*=(1-a*q**k)
    return p
def pinf(a,q): return poch(a,q,600)
q=mpf('0.35'); x=mpc('0.6','0.5')
def gMc(x):   # McIntosh's H = v288's g2
    return sum(q**(n*(n+1)//2)*poch(-q,q,n)/(poch(x,q,n+1)*poch(q/x,q,n+1)) for n in range(200))
def Hv(x):    # v288's H
    return sum(q**(n*(n-1)//2)*poch(-q,q,n)/(poch(x*q,q,n)*poch(q/x,q,n)) for n in range(200))
th4=pinf(q,q)/pinf(-q,q)
U2=sum((-1)**n*q**(n*(n+1))/(1-x*q**n) for n in range(-60,61))
print("McIntosh (2.7) H=U2/theta4 [= v288 P409 (1)]:", abs(gMc(x)-U2/th4))
psi=pinf(q*q,q*q)**2/pinf(q,q)
j=lambda z,Q: pinf(z,Q)*pinf(Q/z,Q)*pinf(Q,Q)
print("McIntosh (3.1):", abs(gMc(x)+gMc(-x)-2*psi**2/j(x*x,q*q)))
print("v288 H = (1-x^2) g2 + 1 - x ?", abs(Hv(x)-((1-x*x)*gMc(x)+1-x)))
rhs=2+2*pinf(-q,q)*pinf(q*q,q*q)**2/(pinf(q,q)*pinf(x*x*q*q,q*q)*pinf(q*q/(x*x),q*q))
print("v288 P409 (2):", abs(Hv(x)+Hv(-x)-rhs))
