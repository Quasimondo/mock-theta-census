# S10 (c): compare v277's identity (3) with Cohen's exercise as quoted by Lovejoy (1.13):
#   (1/2) sigma*(q^{-1}) = sum_{n>=0} (-q;q)_n   (q primitive even root of unity)
# with sigma(q) = -sigma*(q^{-1}) this says sigma(zeta) = -2 sum_n (-zeta;zeta)_n.
import cmath
def poch(a,q,n):
    p=1
    for k in range(n): p*=(1-a*q**k)
    return p
def sigma(z):  # terminating form 2 sum (-1)^n (z;z)_n
    N=1
    while abs(z**N-1)>1e-9: N+=1
    return 2*sum((-1)**n*poch(z,z,n) for n in range(N))
worst13=0; worst3=0
for M in range(1,13):
    N=2*M
    for h in range(1,N):
        if __import__('math').gcd(h,N)!=1: continue
        z=cmath.exp(2j*cmath.pi*h/N)
        s=sigma(z)
        rhs13=-2*sum(poch(-z,z,n) for n in range(N+2))   # terms vanish for n>=M+1? (-z;z)_n contains 1+z^M=0
        worst13=max(worst13,abs(s-rhs13))
        rhs3=2*sum((-1)**m*poch(z,z,m) for m in range(M))+2*(-1)**M*poch(z,z,M)*sum((-1)**i*poch(-z,z,i) for i in range(M))
        worst3=max(worst3,abs(s-rhs3))
print("Cohen/Lovejoy (1.13), all even orders <= 24: max error", worst13)
print("v277 (3), all even orders <= 24: max error", worst3)
