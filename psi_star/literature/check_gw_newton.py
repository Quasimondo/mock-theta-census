# Check: F(z)=sum z^n q^{n(n+1)/2}(y;q)_n satisfies F(z)-zqF(zq)+zqyF(zq^2)=1,
# and the homogenised operator L3=(1-s) - t q s (1-q s)(1-y s) (s: z->qz) kills F.
from mpmath import mp, mpf, qp
mp.dps=40
q=mpf('0.37'); y=mpf('-0.81')+0.2j; z=mpf('0.6')-0.3j
def F(z): return sum(z**n*q**(n*(n+1)//2)*qp(y,q,n) for n in range(200))
L=lambda f,z: f(z)-z*q*f(z*q)+z*q*y*f(z*q*q)
print('L F - 1 =', abs(L(F,z)-1))
# L3 f(z) = f(z)-f(qz) - z q [ f(qz) - (q+y) f(q^2 z) + q y f(q^3 z) ]
L3=lambda f,z: f(z)-f(q*z) - z*q*(f(q*z)-(q+y)*f(q*q*z)+q*y*f(q**3*z))
print('L3 F =', abs(L3(F,z)))
# Newton polygon of L3: points (power of sigma j, t-valuation of its coefficient)
pts=[(0,0),(1,0),(2,1),(3,1)]
# lower hull: (0,0)-(1,0) slope 0, then (1,0)-(3,1) slope 1/2; (2,1) lies above that edge
on_edge=0+0.5*(2-1)
print('Newton polygon L3:', pts, '; at j=2 the edge (1,0)-(3,1) has height', on_edge, '< 1, so (2,1) is above it')
print('edges: slope 0 (length 1), slope 1/2 (length 2) -> not the slope-free rectangle of GW (11), Figure 1')
# homogeneous L0 = 1 - t q s (1 - y s): points (0,0),(1,1),(2,1): one edge of slope 1/2
print('Newton polygon L0: [(0,0),(1,1),(2,1)] -> one edge (0,0)-(2,1) of slope 1/2')
