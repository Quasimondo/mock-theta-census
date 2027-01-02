# Lost Notebook V, Ch. 8 (tenth order I), as read on page images (130 dpi): Theorems 8.3.1-8.3.4 (pp. 163-168),
# (8.3.19), Lemma 8.3.4 (8.3.8), Entries 8.4.1-8.4.4 (p. 170). Numerical check with mpmath; sg(r) = 1 (r >= 0), -1 (r < 0).
from mpmath import mp, mpf, mpc, exp, pi, nsum, inf, cbrt
mp.dps = 40
def poch(a, q, n):
    p = mpf(1) if not isinstance(a, mpc) else mpc(1)
    for k in range(n): p *= (1 - a*q**k)
    return p
N = 60
def phi10(q): return sum(q**(n*(n+1)//2)/poch(q, q**2, n+1) for n in range(N))
def psi10(q): return sum(q**((n*(n+1))//2)/poch(q, q**2, n) for n in range(1, N))
def X10(q): return sum((-1)**n*q**(n*n)/poch(-q, q, 2*n) for n in range(N))
def chi10(q): return sum((-1)**(n-1)*q**(n*n)/poch(-q, q, 2*n-1) for n in range(1, N))
def vphi(q): return sum((-1)**n*q**(n*n) for n in range(-N, N+1)) if False else sum(q**(n*n) for n in range(-N, N+1))
def psiR(q): return sum(q**(r*(r+1)//2) for r in range(0, 2*N))
def hecke(q, f, sign):
    s = 0
    for r in range(-25, 25):
        for t in range(-25, 25):
            if (r >= 0) != (t >= 0): continue
            sg = 1 if r >= 0 else -1
            s += sg * sign(r, t) * q**f(r, t)
    return s
import sys
q = mpf(sys.argv[1] if len(sys.argv) > 1 else '0.13')
res = {}
res['8.3.9'] = phi10(q) - hecke(q, lambda r,s: (r+s)**2+r*s+r+s, lambda r,s: (-1)**(r+s)) / vphi(-q)
res['8.3.12'] = psi10(q) - hecke(q, lambda r,s: (r+s)**2+r*s+3*(r+s)+2, lambda r,s: (-1)**(r+s+1)) / vphi(-q)
res['8.3.13'] = chi10(q) - hecke(q, lambda r,s: 2*r*r+6*r*s+2*s*s+3*r+3*s+1, lambda r,s: 1) / psiR(q)
res['8.3.19'] = chi10(q) - (-q*hecke(q, lambda r,s: 2*(r+s)**2+2*r*s-3*(r+s), lambda r,s: 1)/psiR(q) + 2)
res['8.3.22'] = X10(q) - hecke(q, lambda r,s: 2*(r+s)**2+2*r*s+r+s, lambda r,s: 1) / psiR(q)
L = 0
for n in range(30):
    L += 2*sum(q**(10*n*n+16*n+6-2*j*j-2*j)*(1-q**(8*n+8)) for j in range(n+1))
    L += sum(q**(10*n*n+6*n+1-2*j*j)*(1-q**(8*n+4)) for j in range(-n, n+1))
res['8.3.8'] = chi10(q) - L/psiR(q)
# Entries with q -> q^3, t = q^{1/3}
w = exp(2j*pi/3); t = cbrt(q); q3 = q  # we evaluate at Q = t^3 = q, i.e. the entries with q replaced: use Q = q
Q = q; T = cbrt(Q)
def th(f, sign, lo=-40, hi=40): return sum(sign(n)*f(n) for n in range(lo, hi))
qq2 = poch(Q, Q**2, 200)
th4 = sum((-1)**n*Q**(n*n) for n in range(-40, 41))
A = sum((-1)**n*T**(n*n) for n in range(-40, 41))   # q^{n^2/3}
B3 = sum((-1)**m*Q**(m*(5*m+3)//2) for m in range(-40, 41))
B1 = sum((-1)**m*Q**(m*(5*m+1)//2) for m in range(-40, 41))
res['8.4.1'] = T**2*phi10(Q**3) - (psi10(w*T) - psi10(w**2*T))/(w - w**2) + T*A*B3/(qq2*th4)
res['8.4.2'] = psi10(Q**3)/T**2 + (w*phi10(w*T) - w**2*phi10(w**2*T))/(w - w**2) - A*B1/(qq2*th4)
mq2 = poch(-Q, Q**2, 200)
C = sum(T**(n*(n+1)//2) for n in range(-40, 41))   # q^{n(n+1)/6}
D5_1 = sum((-1)**m*Q**(m*(5*m+1)) for m in range(-40, 41))
D5_3 = sum((-1)**m*Q**(m*(5*m+3)) for m in range(-40, 41))
E1 = sum(Q**(n*(n+1)) for n in range(-40, 41))
E2 = sum(Q**(n*(n+1)//2) for n in range(-40, 41))
res['8.4.3'] = X10(Q**3) - (w*chi10(w*T) - w**2*chi10(w**2*T))/(w - w**2) - C*D5_1/(mq2*E1)
res['8.4.4'] = chi10(Q**3) + T**2*(X10(w*T) - X10(w**2*T))/(w - w**2) + Q*C*D5_3/(mq2*E2)
for k, v in res.items(): print(f'{k:8s} |LHS-RHS| = {mp.nstr(abs(v), 5)}')
# Zwegers arXiv:0905.1133 p. 2, (1.3), third and fourth lines: denominators sum_Z q^{n(n+1)/2} * (-q; q)_inf
mq = poch(-Q, Q, 300)
res2 = {}
res2['Zw(1.3)c'] = X10(Q**3) - (w*chi10(w*T) - w**2*chi10(w**2*T))/(w - w**2) - C*D5_1/(mq*E2)
res2['Zw(1.3)d'] = chi10(Q**3) + T**2*(X10(w*T) - X10(w**2*T))/(w - w**2) + Q*C*D5_3/(mq*E2)
res2['8.4.3 vs Zw denominators'] = mq2*E1 - mq*E2
res2['8.4.4 vs Zw denominators'] = mq2*E2 - mq*E2
for k, v in res2.items(): print(f'{k:26s} |diff| = {mp.nstr(abs(v), 5)}')
# Proof of Theorem 8.4.3 (p. 175): RHS of (8.4.3) times 4 psi(w T) psi(w^2 T) psi(q^3) should give 4 (q^2;q^2) psi(q)^2 sum (-1)^n q^{5n^2+n}
def psiC(z): return sum(z**(r*(r+1)//2) for r in range(0, 120))
M = 4*psiC(w*T)*psiC(w**2*T)*psiC(Q**3)
target = 4*poch(Q**2, Q**2, 300)*psiC(Q)**2*D5_1
print('(8.4.22) RHS from printed (8.4.3):', mp.nstr(abs(M*C*D5_1/(mq2*E1) - target), 5))
print('(8.4.22) RHS from Zwegers form   :', mp.nstr(abs(M*C*D5_1/(mq*E2) - target), 5))
# Same for (8.4.4) -> (8.4.25) (p. 177): 4 (q^2;q^2) psi(q)^2 sum (-1)^n q^{5n^2+3n}; RHS of (8.4.4) carries the factor -q
target4 = 4*poch(Q**2, Q**2, 300)*psiC(Q)**2*D5_3
print('(8.4.25) RHS from printed (8.4.4):', mp.nstr(abs(M*C*D5_3/(mq2*E2) - target4), 5))
print('(8.4.25) RHS from Zwegers form   :', mp.nstr(abs(M*C*D5_3/(mq*E2) - target4), 5))
