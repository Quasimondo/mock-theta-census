# hexagon:2612.06784 Thm 1.2: inverse formula and det for m=1,3,5; identity (1.9) for m=1 (b*_B=0 and 1) as series in t=q^(1/28)
import itertools, numpy as np, sympy as sp
R=sp.Rational
def Dlift(B,a,v):
    B,a,v=sp.nsimplify(B),sp.nsimplify(a),sp.nsimplify(v)
    return sp.Matrix([[B+v*v/a, v, -v],[v, a, 1-a],[-v, 1-a, a]])
for m in (1,3,5):
    M=Dlift(R(1,2),8*m,2*m); Mi=Dlift(2,R(8*m,15*m-1),R(-4*m,15*m-1))
    print('m',m,'M =',M.tolist(),' det',M.det(),'=(15m-1)/2:',M.det()==R(15*m-1,2),' M*Mi==I:',M*Mi==sp.eye(3), ' M^-1==Mi:', M.inv()==Mi)
# (1.9), m=1
M=Dlift(R(1,2),8,2); Mi=M.inv(); den=28; Qd=(Mi*14)   # integer matrix: 14*M^-1
assert all(x.q==1 for x in Qd)
QN=8; K=den*QN
def mul(a,b): return np.convolve(a,b)[:K]
def invpoch(n):
    s=np.zeros(K,dtype=object); s[0]=1
    for j in range(1,n+1):
        g=np.zeros(K,dtype=object); g[::den*j]=1; s=mul(s,g)
    return s
IP=[invpoch(n) for n in range(25)]
qinf=invpoch(QN+1)
psi=np.zeros(K,dtype=object)
for k in range(40):
    e=4*k*(k+1)//2*1  # q^{k(k+1)/2 * 1/7} = t^{28*k(k+1)/14} = t^{2k(k+1)}
    e=2*k*(k+1)
    if e<K: psi[e]+=1
def RR(shift):  # sum q^{k^2+shift k}/(q)_k
    s=np.zeros(K,dtype=object)
    for k in range(10):
        e=den*(k*k+shift*k)
        if e<K: s[e:]+=IP[k][:K-e]
    return s
for bB,name,ser in ((0,'G',RR(0)),(1,'H',RR(1))):
    b=[R(bB)-R(1,14),R(2,14),R(-2,14)]
    S=np.zeros(K,dtype=object)
    for n in itertools.product(range(25),repeat=3):
        nv=sp.Matrix(n); e=(nv.T*Mi*nv)[0]/2+sum(x*y for x,y in zip(b,n)); e=e*den
        assert e.q==1; e=int(e)
        if 0<=e<K:
            t=mul(mul(IP[n[0]],IP[n[1]]),IP[n[2]]); S[e:]+=t[:K-e]
        elif e<0: print('negative exponent',n,e)
    rhs=mul(mul(psi,ser),qinf)
    print('(1.9) m=1 with',name,': equal up to q^%d:'%QN, bool(np.all(S==rhs)), ' first nonzero t-exps:', list(np.nonzero(S)[0][:6]))
