# Claude Opus, 16 Dec 2026: the reindexed Lean forms of Lemma P231 (D) (v207, n <= 5, exact) and Theorem 218 for G0, G1 (v208, below x^40) against the definitions. Output: three lines "True".
from sympy import symbols, expand, series, binomial as B, Poly
x=symbols('x'); D=40
def qp(a,n):
    r=1
    for i in range(n): r*=(1-a*x**i)
    return r
def gb(n,k):
    if k<0 or k>n: return 0
    return expand(qp(x,n)/ (qp(x,k)*qp(x,n-k))).simplify() if False else __import__('sympy').cancel(qp(x,n)/(qp(x,k)*qp(x,n-k)))
def sg(d): return (-1)**d*x**(d*(d-1)//2)
def U(n): return expand(sum(sg(n-1-j)*gb(n+j,2*j+1)*qp(x,j) for j in range(n)))
ok=True
for n in range(0,6):
    a=U(2*n); b=expand(-2*sum(x**(3*n*n-(2*n+j*j+j)) for j in range(n)))
    c=U(2*n+1); d=expand(x**(3*n*n+n)+2*sum(x**(3*n*n+n-(j+1)**2) for j in range(n)))
    ok&= expand(a-b)==0 and expand(c-d)==0
print('P231 D', ok)
def tr(e): return series(e,x,0,D).removeO()
G0=tr(sum((-1)**(m+1)*x**B(m+2,2)*qp(x,m)*qp(x,m+1)/qp(x,2*m+2) for m in range(8)))
R0=tr(sum(-x**((m+1)**2)+(-1)**m*x**(B(m+2,2)+2*m)*U(m) for m in range(9)))
print('T218 G0', expand(G0-R0)==0)
G1=tr(sum((-1)**(m+1)*x**B(m+2,2)*qp(x,m)**2/qp(x,2*m+1) for m in range(8)))
R1=tr(sum((-1)**(m+1)*x**B(m+2,2)*(1+x**(m+1))*U(m+1) for m in range(8)))
print('T218 G1', expand(G1-R1)==0)
