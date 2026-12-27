# L20: BFR Thm 4.2 (4.6), (4.7) and the Remark after it, vs v288 Lemma P408 (2):
#   g22(w;1/q) - g21(w;1/q) = (-q;q)_inf / (w, q/w; q)_inf
from mpmath import mp, mpf, mpc, nprod, nsum, inf
mp.dps=30
def poch(a,q,n=None):
    p=mpf(1); k=0
    while (n is None and k<400) or (n is not None and k<n):
        p*=(1-a*q**k); k+=1
    return p
def psi1(w,q): return sum((-1)**n*w**(2*n+1)*q**(n*(n+1)//2) for n in range(0,80))  # placeholder, see below
def psi3(w,q): return sum((-1)**(n+1)*w**(2*n+1)*q**(n*n) for n in range(0,60))
def psi4(w,q): return sum(w**(3*n-2)*q**((3*n*n-n)//2)*(1-w*q**n) for n in range(1,60))
def S4(w,q): return poch(-q,q)/(poch(w*q,q)*poch(1/w,q))*psi4(w,q)
q=mpf('0.3'); w=mpc('0.7','0.4')
theta=psi3(1/w,q)+w**-2*psi3(w,q)+1/w
jac=sum((-1)**(n+1)*w**(2*n-1)*q**(n*n) for n in range(-60,61))
print("Remark (theta sum):", abs(theta-jac))
prod=poch(-q,q)/(poch(w,q)*poch(q/w,q))
# S1 needs psi1; instead use the Remark psi4 = 1/w - 1/w^2 + w^-3 psi1(-w) to express psi1:
def psi1_from(w,q): # psi1(v) with v=-w  ->  psi1(v) = w^3 (psi4(w) - 1/w + 1/w^2)
    return w**3*(psi4(w,q)-1/w+w**-2)
v=-1/w   # S1(-1/w) needs psi1(-1/w) = psi1_from(1/w)
S1=poch(-q,q)/(poch(-1/v,q)*poch(-v*q,q))*(psi1_from(1/w,q)/v+1)
print("theta + S1(-1/w) - S4(w) - product:", abs(theta+S1-S4(w,q)-prod))
print("theta alone - product:", abs(theta-prod))
# independent check of BFR's Remark psi4 = 1/w - 1/w^2 + w^-3 psi1(-w), with psi1 from its definition (3.1), q -> q^24 so exponents integral
def chi12(n): return {1:1,11:1,5:-1,7:-1}.get(n%12,0)
Q=mpf('0.95')  # Q = q^(1/24)
def psi1_def(w):
    return -w - w**2*sum(chi12(n)*w**((n-1)//2)*Q**(n*n-1) for n in range(1,400) if chi12(n))
qq=Q**24
print("BFR Remark psi4 vs psi1 (3.1):", abs(psi4(w,qq)-(1/w-w**-2+w**-3*psi1_def(-w))))
