# Zagier p. 664: sigma(e^{-t}) = 2 - 2t + 5t^2 - 55/3 t^3 + 1073/12 t^4 - 32671/60 t^5 + 286333/72 t^6 - ...
# from (8): sigma(q) = 1 + sum_n (-1)^n q^{n+1} (1-q)...(1-q^n), q = e^{-t}; term n is O(t^n).
import sympy as sp
t=sp.symbols('t'); K=7
q=sp.exp(-t); s=1
for n in range(K+1):
    term=(-1)**n*q**(n+1)
    for k in range(1,n+1): term*=(1-q**k)
    s+=term
print(sp.series(s,t,0,K).removeO().expand())
# also the sample values printed after Zagier's Lemma (p. 663): sigma(1)=2, sigma(-1)=-2, sigma(omega)=2 omega+6, sigma(+-i)=-+2i-4
import cmath
def sig(q,N=60):
    s=1;P=1
    for n in range(N): s+=(-1)**n*q**(n+1)*P; P*=(1-q**(n+1))
    return s
def sigs(q,N=60):
    s=0;P=1
    for n in range(N): s+=q**(n+1)*P; P*=(1-q**(2*(n+1)))
    return -2*s
w=cmath.exp(2j*cmath.pi/3)
for q,claim in [(1,2),(-1,-2),(w,2*w+6),(1j,-2j-4),(-1j,2j-4)]:
    print(q, abs(sig(q)-claim)<1e-12, abs(-sigs(1/q)-claim)<1e-12)
