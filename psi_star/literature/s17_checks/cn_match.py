# Ciolan-Neiss A_m (p. 12, from Lemma 8 closed forms p. 10) vs v234's N (Theorem 245):
# same trace (1) and determinant (-a^m) at q = zeta, with their a = our parameter x.
from mpmath import mp, mpc, exp, pi, mpf
mp.dps = 30
a = mpc('0.4285714', '0.2')
for m in [3, 5, 7, 9, 11]:
    zeta = exp(2j*pi/m)
    def qb(n, k):
        r = mpc(1)
        for j in range(k): r *= (zeta**(n-j)-1)/(zeta**(j+1)-1)
        return r
    def Pc(n): return 1 if n == -1 else (0 if n == -2 else 1 + sum(qb(n+1-k, k)*zeta**(k*k)*a**k for k in range(1, (n+1)//2+1)))
    def Qc(n): return 1 + sum(qb(n+2-k, k)*zeta**(k*(k-1))*a**k for k in range(1, n//2+2))
    A = [[a*zeta**(m-1)*Pc(m-3), Pc(m-2)], [a*zeta**(m-1)*Qc(m-3), Qc(m-2)]]
    def ours(Pm1, P0):
        s = {-1: Pm1, 0: P0}
        for k in range(1, m+1): s[k] = s[k-1] + a*zeta**(k-1)*s[k-2]
        return s
    S = ours(0, 1); T = ours(1, 0)
    N = [[S[m], T[m]], [S[m-1], T[m-1]]]
    tr = lambda M: M[0][0]+M[1][1]; det = lambda M: M[0][0]*M[1][1]-M[0][1]*M[1][0]
    print(m, 'CN: |tr-1|=%.1e |det+a^m|=%.1e   v234 N: |tr-1|=%.1e |det+a^m|=%.1e' % (abs(tr(A)-1), abs(det(A)+a**m), abs(tr(N)-1), abs(det(N)+a**m)))
