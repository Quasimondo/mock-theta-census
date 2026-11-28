# Independent check of addendum-v33 (Claude Opus, own code), exact part: Lemma W for 3000 random g, Lemma B traces and leading coefficient, the trivial series c_k(z) by sympy.
# exact parts: (1) Lemma W, the Euclid word, for random g in Gamma_0(2); (2) Lemma B, the monodromy traces; (3) the trivial series c_k(z)
import random, sympy as sp
from fractions import Fraction as Fr
def mul(A, B): return ((A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]), (A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]))
T = lambda n: ((1, n), (0, 1)); Sig = lambda m: ((-1, 0), (2*m, -1))
def word(g):
    (a, b), (c, d) = g; out = []
    while c != 0:
        n = a//c + 1
        c1, d1 = n*c - a, n*d - b; m = -(-c//(2*c1)); c2, d2 = 2*m*c1 - c, 2*m*d1 - d
        assert 0 < c1 < c and m >= 1 and 0 <= c2 < c and c2 % 2 == 0 and c1*d2 - d1*c2 == 1
        out.append((n, m, (c1, d1), (c2, d2), (c, d))); a, b, c, d = c1, d1, c2, d2
    return out, (a, b, c, d)
if __name__ == '__main__':
    print('(1) Lemma W')
    random.seed(1); bad = 0; cnt = 0
    while cnt < 3000:
        c = 2*random.randint(1, 60); d = random.randint(-200, 200)
        if sp.gcd(c, d) != 1: continue
        _, a, b = None, *[0, 0]
        # solve a d - b c = 1
        s, t, h = sp.gcdex(d, -c)   # s d + t (-c) = h = +-1
        a, b = int(s*h), int(t*h); assert a*d - b*c == 1
        k = random.randint(-5, 5); a, b = a + k*c, b + k*d
        W, last = word(((a, b), (c, d)))
        assert last[2] == 0 and last[0] == 1 and last[3] == 1
        M = T(last[1])
        for n, m, *_ in reversed(W): M = mul(T(n), mul(Sig(m), M))
        if M != ((a, b), (c, d)): bad += 1
        for _ in range(5):                              # positivity: cx + d > 0  =>  every linear form of the chain > 0
            x = Fr(random.randint(-10**6, 10**6), random.randint(1, 10**5))
            if c*x + d <= 0: continue
            for n, m, (c1, d1), (c2, d2), (cc, dd) in W:
                if not (c1*x + d1 > 0 and c2*x + d2 > 0): bad += 1
        cnt += 1
    print(f'  3000 random g with c > 0: words reproduce g and the positivity holds; failures = {bad}')
    print('  examples:', [(g, [(w[0], w[1]) for w in word(g)[0]], word(g)[1][1]) for g in (((1,0),(2,1)), ((3,2),(4,3)), ((17,5),(44,13)))])
    print('(2) Lemma B: monodromy traces of the lower block at x0 = +-h/k (mpmath, 25 digits)')
    import mpmath as mp
    mp.mp.dps = 25
    Ab = lambda z, q: mp.matrix([[0, 1/(z*q*q)], [1, -1/q]])
    Cb = lambda a, x: (lambda p: mp.matrix([[p, -p/(p*mp.expjpi(2*a/x))], [-1, 0]]))(mp.expjpi(-1/x))
    for h, k in ((1, 1), (1, 2), (2, 3), (3, 5)):
        for sgn in (1, -1):
            x0 = sgn*mp.mpf(h)/k; q0 = mp.expjpi(2*x0); trA = []; trC = []
            for a in (mp.mpc(0.13, 0.07), mp.mpc(-0.41, 0.2)):
                z = mp.expjpi(2*a); M = mp.eye(2)
                for j in range(k): M = M*Ab(z*q0**j, q0)
                trA.append(M[0, 0] + M[1, 1])
                if sgn > 0:                        # B(a + h) = C(a+h-1) ... C(a) B(a) = B(a) A-product
                    N = mp.eye(2)
                    for j in range(h): N = Cb(a + j, x0)*N
                else:                              # B(a - h) = C(a-h)^-1 ... C(a-1)^-1 B(a)
                    N = mp.eye(2)
                    for j in range(1, h + 1): N = N*Cb(a - j, x0)**-1
                    N = mp.eye(2)
                    for j in range(h, 0, -1): N = N*Cb(a - j, x0)**-1
                trC.append(N[0, 0] + N[1, 1])
            print(f'  x0 = {"+" if sgn > 0 else "-"}{h}/{k}: tr A-product {mp.nstr(trA[0],8)}, {mp.nstr(trA[1],8)};  tr C-product {mp.nstr(trC[0],8)}, {mp.nstr(trC[1],8)}')
    print('    leading coefficient: tr C-product at x0 = -h/k as a polynomial in T, symbolic, against (-1)^h p^(h(h+1))')
    Ts, ps = sp.symbols('T p')
    for h in (1, 2, 3, 4):
        N = sp.eye(2)
        for j in range(h, 0, -1):                  # C(a - j)^-1 with T(a - j) = T p^(2j)  -> wait: T(a - j) = T p^(-2j)?  computed below from the definition
            Tj = Ts*sp.Symbol('r')**j
            Ci = sp.Matrix([[ps, -ps/Tj], [-1, 0]]).inv()
            N = N*Ci
        tr = sp.expand(sp.simplify(N.trace()))
        print(f'  h = {h}: tr = {sp.factor(sp.Poly(tr, Ts).LC())}*T^{sp.Poly(tr, Ts).degree()} + ...   (r := T(a-1)/T(a))')
    print('(3) the trivial series, exact (sympy): n-th term of F at q = e^{-t} is (2z)^n exp(-3t n(n+1)/4 + sum_j log cosh(j t/2))')
    K = 7
    t, n, j, w, zz = sp.symbols('t n j w z')
    lc = sp.series(sp.log(sp.cosh(sp.Symbol('u'))), sp.Symbol('u'), 0, K + 1).removeO()
    L = -sp.Rational(3, 4)*t*n*(n + 1) + sum(sp.factor(sp.summation(j**(2*m), (j, 1, n)))*(t/2)**(2*m)*lc.coeff(sp.Symbol('u'), 2*m) for m in range(1, K//2 + 1))
    E = sp.series(sp.exp(L), t, 0, K).removeO()
    def sumw(poly):                                   # sum_{n>=0} w^n poly(n) = poly(w d/dw) 1/(1-w)
        P = sp.Poly(sp.expand(poly), n); f = 0
        for (m,), cf in P.terms():
            g = 1/(1 - w)
            for _ in range(m): g = w*sp.diff(g, w)
            f += cf*g
        return sp.simplify(f)
    ck = [sp.factor(sumw(sp.expand(E).coeff(t, k)).subs(w, 2*zz)) for k in range(K)]
    print('  c_0, c_1 in t:', ck[0], ',', ck[1])
    print('  c_k(-1), k = 0..6:', [ck[k].subs(zz, -1) for k in range(K)])
    print('  addendum: 1/3, 1/9, 5/162, 5/486, 29/17496, -1937/262440, -23207/944784')
