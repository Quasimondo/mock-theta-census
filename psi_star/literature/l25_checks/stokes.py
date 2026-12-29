from mpmath import *
mp.dps=25
phi=mpf('0.3')
def Llat(r,A):
    # L(r,a) at a=-A+i0 (upper lateral), via y=i z, z on ray e^{-i phi}
    e=exp(-1j*phi)
    f=lambda s: exp(-3*(s*e)**2/(2*A))*(cos((3*r-2)*s*e)+cos((3*r-1)*s*e))/cos(1.5*s*e)*e
    I=quad(f,[0,2,5,10,inf])
    return (1/(-A))*1j*I
def check_rotation(r,A):
    # sanity: compare with direct integral at a = A e^{i(pi-eps)}
    eps=mpf('0.2'); a=A*exp(1j*(pi-eps))
    th=(pi-eps)/2; e=exp(1j*th)  # y = e^{i th} s keeps gaussian decaying? use y=e^{i th}s
    g=lambda s: exp(-3*(s*e)**2/(2*a))*(cosh((3*r-2)*s*e)+cosh((3*r-1)*s*e))/cosh(1.5*s*e)*e
    return (1/a)*quad(g,[0,2,5,10,inf])
def A_(x,N=200):
    s=0
    for n in range(1,N):
        m=n%60
        c=1 if m in (1,11,19,29) else (-1 if m in (31,41,49,59) else 0)
        if c: s+=c*x**(mpf(n*n-1)/120)
    return s
def B_(x,N=200):
    s=0
    for n in range(1,N):
        m=n%60
        c=1 if m in (7,13,17,23) else (-1 if m in (37,43,47,53) else 0)
        if c: s+=c*x**(mpf(n*n-49)/120)
    return s
for T in [mpf('0.9'),mpf('1.6')]:
    t=-T
    # 2609 normalisation: Lvec = sqrt(60 t/pi) (L(1/5,10t), L(2/5,10t)), t=-T+i0 -> sqrt = i sqrt(60T/pi)
    L1=Llat(mpf(1)/5,10*T); L2=Llat(mpf(2)/5,10*T)
    pref=1j*sqrt(60*T/pi)
    V=[pref*L1,pref*L2]
    Q=exp(2*T); Q1=exp(2*pi**2/T)
    s5=sqrt(5); M=[[2/s5*sin(pi/5),2/s5*sin(2*pi/5)],[2/s5*sin(2*pi/5),-2/s5*sin(pi/5)]]
    F=[Q**(-mpf(1)/120)*A_(1/Q), Q**(-mpf(49)/120)*B_(1/Q)]
    F1=[Q1**(-mpf(1)/120)*A_(1/Q1), Q1**(-mpf(49)/120)*B_(1/Q1)]
    R=[F[j]+1j*sqrt(pi/T)*(M[j][0]*F1[0]+M[j][1]*F1[1]) for j in range(2)]
    print('T',T,'2609 (44): V-R =',[nstr(V[j]-R[j],5) for j in range(2)],' |V|',[nstr(abs(v),6) for v in V])
    # 2604 (14): Lvec = sqrt(135 alpha/pi)(...) = (3/2) V ; RHS Q^{1/120} X0(1/Q) with X0 as in (15)
    global X0, X1
    def X0(Qb):  # Qb = Q, returns X0(1/Q) per (15) literally
        return Qb**(mpf(1)/120)*nsum(lambda k: (-1)**k*(Qb**(-(14-(2*k+1)*15)**2/mpf(120))+Qb**(-(14+(2*k+1)*15)**2/mpf(120))+Qb**(-(4-(2*k+1)*15)**2/mpf(120))+Qb**(-(4+(2*k+1)*15)**2/mpf(120))),[0,inf])
    def X1(Qb):
        return Qb**(mpf(49)/120)*nsum(lambda k: (-1)**k*(Qb**(-(8-(2*k+1)*15)**2/mpf(120))+Qb**(-(8+(2*k+1)*15)**2/mpf(120))+Qb**(-(2-(2*k+1)*15)**2/mpf(120))+Qb**(-(2+(2*k+1)*15)**2/mpf(120))),[0,inf])
    G=[Q**(mpf(1)/120)*X0(Q), Q**(mpf(49)/120)*X1(Q)]
    G1=[Q1**(mpf(1)/120)*X0(Q1), Q1**(mpf(49)/120)*X1(Q1)]
    R2=[G[j]+1j*sqrt(pi/T)*(M[j][0]*G1[0]+M[j][1]*G1[1]) for j in range(2)]
    W=[1.5*v for v in V]
    print('   2604 (14) literal: W-R2 =',[nstr(W[j]-R2[j],5) for j in range(2)])
    print('   ratios Re W / first terms:', nstr(W[0].real/G[0],8), nstr(W[0].real/F[0],8), ' F/G', nstr(F[0]/G[0],8))
print('rotation sanity', nstr(Llat(mpf(1)/5,mpf(9))-check_rotation(mpf(1)/5,mpf(9)),5))
print('--- imag part tests')
for T in [mpf('0.9'),mpf('1.6')]:
    L1=Llat(mpf(1)/5,10*T); L2=Llat(mpf(2)/5,10*T); pref=1j*sqrt(60*T/pi); V=[pref*L1,pref*L2]
    Q1=exp(2*pi**2/T); s5=sqrt(5)
    M=[[2/s5*sin(pi/5),2/s5*sin(2*pi/5)],[2/s5*sin(2*pi/5),-2/s5*sin(pi/5)]]
    F1=[Q1**(-mpf(1)/120)*A_(1/Q1), Q1**(-mpf(49)/120)*B_(1/Q1)]
    MF=[M[j][0]*F1[0]+M[j][1]*F1[1] for j in range(2)]
    print(T,[nstr(V[j].imag/(sqrt(pi/T)*MF[j]),10) for j in range(2)])
print('--- 2604 component 2 and series identity')
for T in [mpf('0.9'),mpf('1.6')]:
    Q=exp(2*T)
    L2=Llat(mpf(2)/5,10*T); W1=1.5*1j*sqrt(60*T/pi)*L2
    print(T, nstr(W1.real/(Q**(-mpf(49)/120)*B_(1/Q)),12),
      nstr(X0(Q)/Q**(mpf(1)/120)/(Q**(-mpf(1)/120)*A_(1/Q)),12), nstr(X1(Q)/Q**(mpf(49)/120)/(Q**(-mpf(49)/120)*B_(1/Q)),12))
