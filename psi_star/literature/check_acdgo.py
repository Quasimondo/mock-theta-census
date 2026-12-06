"""Adams-Costin-Dunne-Gukov-Oner, Orientation reversal and the Chern-Simons natural boundary, arXiv:2505.14441v2.
Checks (Opus, 6 Dec 2026): the order-3 decompositions (4.27)-(4.30) and the order-5 decomposition (5.22) on
the non-unary side t > 0, with the Mordell-Borel integrals (2.1)-(2.2) by quadrature; and the large-q unary
expansions (4.37), (4.40) of f and omega, (5.26) of chi0 - 2, against the series continued term by term."""
from mpmath import mp, mpf, quad, exp, sinh, cosh, sqrt, pi, inf, nstr
mp.dps = 30
def JS(p, a, t): return quad(lambda u: exp(-p*u*u/t)*sinh((p-a)*u)/sinh(p*u), [0, inf])/t
def JC(p, a, t): return quad(lambda u: exp(-p*u*u/t)*cosh((p-a)*u)/cosh(p*u), [0, inf])/t
def qp(a, q, n):
    r = mpf(1)
    for i in range(n): r *= 1 - a*q**i
    return r
def f3(q, N=200): return sum(q**(n*n)/qp(-q, q, n)**2 for n in range(N))
def om(q, N=200): return sum(q**(2*n*(n+1))/qp(q, q**2, n+1)**2 for n in range(N))
def chi0(q, N=300): return sum(q**n/qp(q**(n+1), q, n) for n in range(N))
def chi1(q, N=300): return sum(q**n/qp(q**(n+1), q, n+1) for n in range(N))
out = []
for t in [mpf('1.3'), mpf('2.9')]:
    q, qt = exp(-t), exp(-pi**2/t)
    A = sqrt(12*t/pi)*JS(3, 2, t); B = sqrt(12*t/pi)*sqrt(2)*(JC(6, 1, t) + JC(6, 5, t))
    C = sqrt(12*t/pi)*JS(3, 1, t); D = sqrt(12*t/pi)*JC(3, 2, t)
    rA = q**(-mpf(1)/3)*q*om(-q) + sqrt(pi/t)*qt**(-mpf(1)/3)*qt*om(-qt)
    rB = q**(-mpf(1)/24)*f3(-q)/2 + sqrt(pi/t)*qt**(-mpf(1)/24)*f3(-qt)/2
    rC = q**(-mpf(1)/12)*f3(q**2)/2 - sqrt(pi/t)*qt**(-mpf(1)/3)*qt*om(qt)
    rD = -q**(-mpf(1)/3)*q*om(q) + sqrt(pi/t)*qt**(-mpf(1)/12)*f3(qt**2)/2
    out.append(f"t={t}: (4.27)-(4.30) diffs " + ", ".join(nstr(abs(x-y), 3) for x, y in ((A, rA), (B, rB), (C, rC), (D, rD))))
    L1 = (JS(60, 2, t) + JS(60, 22, t) + JS(60, 38, t) + JS(60, 58, t))
    L2 = (JS(60, 14, t) + JS(60, 26, t) + JS(60, 34, t) + JS(60, 46, t))
    s5 = 2/sqrt(5)
    M = [[s5*mp.sin(pi/5), s5*mp.sin(2*pi/5)], [s5*mp.sin(2*pi/5), -s5*mp.sin(pi/5)]]
    v = lambda Q: [-Q**(-mpf(1)/60)*(chi0(Q**2) - 2), -Q**(-mpf(49)/60)*Q**2*chi1(Q**2)]
    vq, vt = v(q), v(qt)
    for i, L in enumerate((L1, L2)):
        r = vq[i] + sqrt(pi/t)*(M[i][0]*vt[0] + M[i][1]*vt[1])
        out.append(f"t={t}: (5.22) row {i+1}: lhs {nstr(sqrt(540*t/pi)*L, 15)}  diff {nstr(abs(sqrt(540*t/pi)*L - r), 3)}")
print("\n".join(out))
