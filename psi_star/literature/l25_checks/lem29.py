from mpmath import *
mp.dps=20
p=5
def JS(P,a,t): return (1/t)*quad(lambda u: exp(-P*u*u/t)*sinh((P-a)*u)/sinh(P*u),[0,1,3,inf])
def Lj(j,t):
    s=sign(6*j-p)
    return s*JS(12*p,abs(12*j-2*p),t)+JS(12*p,14*p-12*j,t)+JS(12*p,12*j+2*p,t)+JS(12*p,10*p-12*j,t)
def eps(j,n):
    a=[6*j-p,7*p-6*j,6*j+p,5*p-6*j]; r=0
    for x in a:
        if n%(24*p)==x%(24*p): r+=1
        if n%(24*p)==(-x)%(24*p): r-=1
    return r
def Theta(j,z,N=80):
    return sum(n*eps(j,n)*exp(2j*pi*z*n*n/(24*p)) for n in range(1,N))  # (1/2)sum over Z = sum n>0
for j in (1,2):
  for y in (mpf('0.7'),mpf('1.3')):
    tau=1j*y; t=-pi*1j*tau
    rhs=-1j/(2*sqrt(3*p))*quad(lambda v: Theta(j,1j*v)/sqrt(-1j*(1j*v+tau))*1j,[0,0.2,1,inf])
    Lnorm=sqrt(48*p*t/pi)*Lj(j,t)
    print(j,y,nstr(Lnorm,12),nstr(rhs,12))
print('--- with (40) for v<1')
s5=sqrt(5); M=[[2/s5*(-1)**(1+1+1)*sin(6*pi/5),0],[0,0]]
def Mjk(j,k): return 2/sqrt(p)*(-1)**(j+k+floor(mpf(p+3)/6))*sin(6*j*k*pi/p)
def Th(j,v):
    if v>=1: return Theta(j,1j*v)
    return v**(-1.5)*sum(Mjk(j,k)*Theta(k,1j/v) for k in (1,2))
for j in (1,2):
  for y in (mpf('0.7'),mpf('1.3')):
    tau=1j*y; t=pi*y
    rhs=-1j/(2*sqrt(3*p))*quad(lambda v: Th(j,v)/sqrt(-1j*(1j*v+tau))*1j,[0,0.1,1,inf])
    print(j,y,nstr(sqrt(48*p*t/pi)*Lj(j,t),12),nstr(rhs,12))
