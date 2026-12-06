# The Bailey dual of the c-part relative to a = Q^s (Claude Opus, 6 Dec 2026; a proposal of another model, ChatGPT).
# beta_n = Q^{-n} c_{2n}/(Q)_{2n}, c from the relation of v103 (c_0 = c_1 = 0, c_{n+2} = Q^{n+2}(c_n - 1) + Q c_{n+1});
# alpha_n(a) defined by beta_n = sum_{r<=n} alpha_r/((Q)_{n-r}(aQ)_{n+r}). s = 0 is v105 §6 item 1.
# Printed: number of terms and largest |coefficient| of alpha_n, n = 0..NMAX-1; for a = Q also with the usual
# factor (1 - aQ^{2n})/(1 - a) = (1 - Q^{2n+1})/(1 - Q) divided out. A sparse alpha would be the criterion.
import sympy as sp, sys
Q = sp.symbols('Q')
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
c = [0, 0]
for n in range(0, 2*NMAX): c.append(sp.expand(Q**(n + 2)*(c[n] - 1) + Q*c[n + 1]))
def poch(x, n): return sp.prod([1 - x*Q**j for j in range(n)])
def stat(x):
    p = sp.Poly(sp.expand(x), Q); cs = [abs(t) for t in p.coeffs() if t]
    return f'{len(cs)}/{max(cs)}' if cs else '0'
for s, nm in ((0, NMAX), (1, NMAX), (2, NMAX), (3, min(NMAX, 7))):
    a = Q**s; al = []
    for n in range(nm):
        v = Q**(-n)*c[2*n]/poch(Q, 2*n) - sum(al[r]/(poch(Q, n - r)*poch(a*Q, n + r)) for r in range(n))
        al.append(sp.cancel(v*poch(a*Q, 2*n)))
    print(f'a = Q^{s}: alpha_n (terms/max): ' + ', '.join(stat(x) for x in al), flush=True)
    if s == 1:
        red = [sp.cancel(x*(1 - Q)/(1 - Q**(2*n + 1))) for n, x in enumerate(al)]
        print('   with (1 - Q^(2n+1))/(1 - Q) divided out: ' + ', '.join(stat(x) for x in red))
        print('   alpha_1..3 =', [sp.factor(x) for x in al[1:4]])
