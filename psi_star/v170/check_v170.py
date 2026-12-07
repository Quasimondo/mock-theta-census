"""Independent check of addendum v170, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from schur_poly.py.
Exact arithmetic in Q(zeta_N) = Q[x]/(Phi_N), zeta = x^h, for all primitive roots of even order N <= 60; floats for Lambda_e.
  1. Lemma P164 (a): S_N = T = [[D_(N+1), D_N], [e_(N+1), e_N]] with D, e from the recurrence; det T = -1; trace T = 1
     (e_N = 1 - D_(N+1)); (c) the table of D_(N+1), e_(N+1) by N mod 10; and D_(N+1), e_(N+1) from the two Gaussian-binomial
     sums of Lemma P88 (v107), with [N; c] at zeta computed exactly (0 for 0 < c < N).
  2. Lemma P164 (b) numerically: T p0 = phi p0 for p0 = (-Lambda0, Lambda2), T(conj zeta)(Lambda2, Lambda0) = -(1/phi)(...).
     Remark 2: T = J M^(-1) J with M of v169.
  3. Theorem 164: (i) rho(zeta) = Lambda2/Lambda0 from the definition of Lambda_e equals the four closed forms; |rho| =
     phi^(-(N/5)). (ii) for 5 | N: D_N = 0 and e_(N+1) = 0 exactly, delta = 2 cos(pi h/5), and the zero of Lambda2 or Lambda0.
  4. Corollary 37: for 5 not dividing N the continued fraction evaluated directly (depth 6000) equals (D_(N+1) + 1/phi)/e_(N+1),
     the four closed forms, and Schur's formula; for 5 | N, f_(N-2) = 0 (h = +-1 mod 5) or e_(N+1) = 0, f_(N-1) = infinity
     (h = +-2 mod 5) exactly.
"""
import math, cmath
import numpy as np
from flint import fmpq_poly, fmpz_poly
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
PHI = (1 + 5**0.5)/2
leg = lambda n: {1: 1, 4: 1, 2: -1, 3: -1}[n % 5]
roots = [(h, N) for N in range(2, 61, 2) for h in range(1, N) if math.gcd(h, N) == 1]
def Lam(z, N, e):
    x = PHI**(-1/N); s = 0; den = 1
    for c in range(N):
        if c: den *= 1 + z*x*z**(c - 1)
        s += z**(c*c + e*c//2)*x**(2*c + e/2)/den
    return s
cf_err = 0; ok1 = len(roots) == 373; ok88 = True; okc = True; ok2 = True; ok3 = True; ok5 = True; ok4 = True; okr2 = True
for h, N in roots:
    cyc = fmpq_poly(fmpz_poly.cyclotomic(N).coeffs())
    red = lambda p: p % cyc
    zpow = lambda k: red(fmpq_poly([0]*(h*k % N) + [1]))
    D = [fmpq_poly(0), fmpq_poly([1])]; e = [fmpq_poly([1]), fmpq_poly(0)]
    for k in range(0, N + 2):
        D.append(red(D[k + 1] + zpow(k)*D[k])); e.append(red(e[k + 1] + zpow(k)*e[k]))
    # S_N by multiplying the A_k
    S = [[fmpq_poly([1]), fmpq_poly(0)], [fmpq_poly(0), fmpq_poly([1])]]
    for k in range(N):
        a = zpow(k + 1)
        S = [[red(S[0][0] + S[0][1]), red(S[0][0]*a)], [red(S[1][0] + S[1][1]), red(S[1][0]*a)]]
    ok1 &= S[0][0] == D[N + 1] and S[0][1] == D[N] and S[1][0] == e[N + 1] and S[1][1] == e[N]
    ok1 &= red(S[0][0]*S[1][1] - S[0][1]*S[1][0]) == fmpq_poly([-1]) and red(S[0][0] + S[1][1]) == fmpq_poly([1])
    # Lemma P88 with [N; c] at zeta
    def gbz(n, c):
        if c < 0 or c > n: return fmpq_poly(0)
        if c == 0 or c == n: return fmpq_poly([1])          # (the product formula is 0/0 at c = n)
        num = fmpq_poly([1]); den = fmpq_poly([1])
        for i in range(c):
            num = red(num*(1 - zpow(n - i))); den = red(den*(1 - zpow(i + 1)))
        if num == 0: return fmpq_poly(0)
        # den is invertible in the field; compare num == g*den by trying 0/1 (the only possible values claimed) or solve
        inv = den.xgcd(cyc)[1] if hasattr(den, 'xgcd') else None
        return red(num*inv)
    Dg = sum((red(((-1)**(n % 2))*zpow((n*(5*n + 1)//2) % N)*gbz(N, (N - 5*n)//2)) for n in range(-N, N + 1)), fmpq_poly(0))
    eg = sum((red(((-1)**(n % 2))*zpow((n*(5*n - 3)//2) % N)*gbz(N, (N - 5*n)//2 + 1)) for n in range(-N, N + 1)), fmpq_poly(0))
    if not (red(Dg) == D[N + 1] and red(eg) == e[N + 1] and all(gbz(N, c) == 0 for c in range(1, N))): ok88 = False; print('   P88 differs at', h, N)
    r = N % 10
    okc0 = okc
    if r == 2: okc &= D[N + 1] == 0 and e[N + 1] == zpow((N - 2)//10)
    if r == 8: okc &= D[N + 1] == 0 and e[N + 1] == zpow(-(N + 2)//10 % N)
    if r == 6: okc &= D[N + 1] == fmpq_poly([1]) and e[N + 1] == zpow((N - 1)//5)
    if r == 4: okc &= D[N + 1] == fmpq_poly([1]) and e[N + 1] == zpow(-(N + 1)//5 % N)
    if r == 0: okc &= e[N + 1] == 0 and D[N + 1] == red(zpow(N//10) + zpow(N - N//10))
    if okc0 and not okc: print('   table differs at', h, N); okc = True and False
    # numerics
    z = cmath.exp(2j*math.pi*h/N)
    x1 = cmath.exp(2j*math.pi/N)                           # zeta = x^h, so x maps to e(1/N), not to zeta
    ev = lambda p: sum(complex(int(c.p))/int(c.q)*x1**i for i, c in enumerate(p.coeffs())) if p != 0 else 0
    T = np.array([[ev(S[0][0]), ev(S[0][1])], [ev(S[1][0]), ev(S[1][1])]])
    L0, L2 = Lam(z, N, 0), Lam(z, N, 2); zb = z.conjugate()
    p0 = np.array([-L0, L2]); e1 = np.linalg.norm(T@p0 - PHI*p0)/np.linalg.norm(p0); ok2 &= e1 < 1e-9
    Tb = np.array([[ev(S[0][0]).conjugate(), ev(S[0][1]).conjugate()], [ev(S[1][0]).conjugate(), ev(S[1][1]).conjugate()]])
    q0 = np.array([L2, L0]); e2 = np.linalg.norm(Tb@q0 + q0/PHI)/np.linalg.norm(q0); ok2 &= e2 < 1e-9
    M = np.eye(2, dtype=complex)
    for k in range(N): M = np.array([[0, 1], [z**(-(k + 1)), z**(-(k + 1))]])@M
    J = np.diag([-1, 1]); e3 = np.linalg.norm(T - J@np.linalg.inv(M)@J); okr2 &= e3 < 1e-7          # a product of N matrices inverted in floats
    if N % 5:
        rho = L2/L0; Dn, en = ev(D[N + 1]), ev(e[N + 1])
        closed = {2: -PHI*z**((N - 2)//10), 4: -z**(-(N + 1)//5)/PHI, 6: -z**((N - 1)//5)/PHI, 8: -PHI*z**(-(N + 2)//10)}[r]
        ok3 &= abs(rho - closed) < 1e-9 and abs(rho + en/(Dn + 1/PHI)) < 1e-9 and abs(abs(rho) - PHI**(-leg(N))) < 1e-9
        u = 1.0 + 0j
        for k in range(6000, 0, -1): u = 1 + z**k/u
        lam = leg(N); sig = N % 5
        schur = lam*z**((1 - lam*sig*N)//5)*(PHI if lam == 1 else 1/PHI)
        cf_err = max(cf_err, abs(u - schur))                 # the float evaluation over 6000 steps drifts up to 2e-8 for N > 50
        ok4 &= abs(u - schur) < 1e-7 and abs((Dn + 1/PHI)/en - schur) < 1e-12 and abs(-1/closed - schur) < 1e-12
    else:
        delta = 2*math.cos(math.pi*h/5)
        ok5 &= D[N] == 0 and e[N + 1] == 0 and abs(ev(D[N + 1]) - delta) < 1e-12
        if h % 5 in (1, 4):
            ok5 &= abs(delta - PHI) < 1e-12 and abs(L2) < 1e-9 < abs(L0)
            ok4 &= D[N] == 0 and e[N] != 0                         # f_(N-2) = D_N/e_N = 0
        else:
            ok5 &= abs(delta + 1/PHI) < 1e-12 and abs(L0) < 1e-9 < abs(L2)
            ok4 &= e[N + 1] == 0 and D[N + 1] != 0                 # f_(N-1) = D_(N+1)/e_(N+1) = infinity
report(f'1. Lemma P164 (a): S_N = [[D_(N+1), D_N], [e_(N+1), e_N]], det -1, trace 1, exactly at all {len(roots)} roots of even order N <= 60', ok1)
report('   (c): D_(N+1), e_(N+1) from the two sums of Lemma P88 with [N; c](zeta) computed exactly (= 0 for 0 < c < N), and the table by N mod 10', ok88 and okc)
report('2. Lemma P164 (b): T p0 = phi p0 and T(conj zeta)(Lambda2, Lambda0) = -(Lambda2, Lambda0)/phi; Remark 2: T = J M^-1 J', ok2 and okr2)
report('3. Theorem 164 (i): rho from the definition of Lambda_e = -e_(N+1)/(D_(N+1) + 1/phi) = the four closed forms, |rho| = phi^(-(N/5))', ok3)
report('   (ii): for 5 | N, D_N = 0 and e_(N+1) = 0 exactly, D_(N+1) = 2 cos(pi h/5), Lambda2 = 0 (h = +-1 mod 5) or Lambda0 = 0 (h = +-2 mod 5)', ok5)
report(f'4. Corollary 37 (largest difference of the direct evaluation {cf_err:.0e}): K(zeta) (depth 6000) = (D_(N+1) + 1/phi)/e_(N+1) = -1/rho = Schur\'s formula for 5 not dividing N; for 5 | N, f_(N-2) = 0 or f_(N-1) = infinity exactly', ok4)
print('ALL OK' if ok_all else 'SOME FAILED')
