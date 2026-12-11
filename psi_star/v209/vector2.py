#!/usr/bin/env python3
"""
Addendum v209: the vector of the second family of Bringmann, Lovejoy and Rolen for the full modular group.

p = 2k+2, p' = 2k+1, A = diag(2p, -2p'), Q(r) = p r1^2 - p' r2^2, b = (1/(4p), 1/(4p')).
A point is written r = (X/(4p), Y/(4p')) with integers X = j + 4p n, Y = l + 4p' nu.
  U_{j,l}  = e(-B(y,b)) Phi_{y,b},  y = (j/(4p), l/(4p')):  sqrt(v) sum w(r) (-1)^(n+nu) K0(2 pi |Q(r)| v) e(Q(r) u)
  V_{j,l}  = Phi_{y,0}:                                      the same without the sign
w(r) = [p'|X| > p|Y|] + (1/2)[p'|X| = p|Y|] + [|X| < |Y|] + (1/2)[|X| = |Y|]   (all decisions in integers).
Blocks:  I   u_{al,be} = U_{2al,2be}, 0 <= al <= p-1, be odd in [1, 2k-1]
         II  fv_{j,l} = V_{j,l} - V_{j,2p'-l},               j odd in [1, 2p-1], l odd in [1, 2k-1]
         III fw_{j,l} = U_{j,l} - (-1)^((p'-l)/2) U_{j,2p'-l}
Parts: A the abstract Weil representation (dimension of the orbit); B the matrices; C the laws for the K0-series;
       D the hypotheses of the criterion; E frequencies, non-vanishing, linear independence (exact, from the coefficients);
       F the case k = 1 and Cohen's coefficients.
Usage: python3 vector2.py        (a few seconds; numpy, scipy)
"""
import math, cmath, sys, time
from fractions import Fraction as Fr
import numpy as np
from scipy.special import k0

T0 = time.time(); ALL = []
def report(name, ok, extra=""):
    ALL.append(bool(ok)); print(("ok   " if ok else "FAIL ") + name + (("   " + extra) if extra else "")); sys.stdout.flush()

# ------------------------------------------------------------------ A
print("A. the Weil representation of the lattice {(n, nu): n = nu mod 2} with Q; the orbit of the k(k+1) vectors under S and T")
def weil(k):
    p, pp = 2*k + 2, 2*k + 1
    cl = [(j, l) for j in range(8*p) for l in range(4*pp) if (j - l) % 2 == 0]
    idx = {c: i for i, c in enumerate(cl)}
    def canon(j, l):
        l %= 8*pp
        if l >= 4*pp: l -= 4*pp; j += 4*p
        return (j % (8*p), l)
    n = len(cl)
    J = np.array([c[0] for c in cl], dtype=float); L = np.array([c[1] for c in cl], dtype=float)
    T = np.exp(2j*np.pi*(J*J/(16*p) - L*L/(16*pp)))
    S = np.exp(2j*np.pi*(np.outer(J, J)/(8*p) - np.outer(L, L)/(8*pp)))/math.sqrt(n)
    def vec(j, l, s):                     # theta_x + s theta_{x+e1}, symmetrised under the two reflections
        v = np.zeros(n, complex)
        for s1 in (1, -1):
            for s2 in (1, -1):
                v[idx[canon(s1*j, s2*l)]] += 1; v[idx[canon(s1*j + 4*p, s2*l)]] += s
        return v
    return p, pp, n, S, T, vec
def orbit(S, T, vs):
    basis = []
    def add(v):
        w = v.copy()
        for _ in range(2):
            for b in basis: w -= np.vdot(b, w)*b
        nr = np.linalg.norm(w)
        if nr > 1e-7*max(1.0, np.linalg.norm(v)):
            basis.append(w/nr); return True
        return False
    front = []
    for v in vs:
        if add(v): front.append(basis[-1])
    while front:
        new = []
        for b in front:
            for w in (S @ b, T*b):
                if add(w): new.append(basis[-1])
        front = new
    return np.array(basis)
def inspan(P, v): return np.linalg.norm(v - P.T @ (P.conj() @ v)) < 1e-7*np.linalg.norm(v)
for k in (1, 2, 3):
    p, pp, n, S, T, vec = weil(k)
    fam = [vec(2*al, 2*be, -1) for al in range(0, 2*k + 1, 2) for be in range(1, 2*k, 2)]
    P = orbit(S, T, fam)
    I = [vec(2*al, 2*be, -1) for al in range(p) for be in range(1, 2*k, 2)]
    II = [vec(j, l, 1) - vec(j, 2*pp - l, 1) for j in range(1, 2*p, 2) for l in range(1, 2*k, 2)]
    III = [vec(j, l, -1) - (-1)**((pp - l)//2)*vec(j, 2*pp - l, -1) for j in range(1, 2*p, 2) for l in range(1, 2*k, 2)]
    ok = len(P) == 6*k*(k + 1) and all(inspan(P, v) for v in I + II + III)
    rk = np.linalg.matrix_rank(np.array(I + II + III), tol=1e-8)
    other = [vec(2*al, 2*be, -1) for al in range(p) for be in range(0, pp, 2) if (al, be) != (0, 0)]
    ok &= rk == 6*k*(k + 1) and not any(inspan(P, v) for v in other)
    report("k = %d (order of the discriminant group %d): the orbit has dimension %d = 6k(k+1); it is spanned by the blocks I, II, III; no u with even beta lies in it" % (k, n, len(P)), ok)

# ------------------------------------------------------------------ B
print("B. the matrices")
def mats(k):
    p, pp = 2*k + 2, 2*k + 1
    al = np.arange(p); jo = np.arange(1, 2*p, 2); lo = np.arange(1, 2*k, 2)
    C1 = np.cos(np.pi*np.outer(al, jo)/(2*p)); C2 = np.cos(np.pi*np.outer(lo, lo)/(2*pp))
    K1 = np.cos(np.pi*np.outer(jo, jo)/(4*p))
    sg = np.array([[(-1)**(((pp - l)//2 + (l2 - 1)//2) % 2) for l2 in lo] for l in lo])
    K2 = np.cos(np.pi*np.outer(lo, lo)/(4*pp)) - sg*np.sin(np.pi*np.outer(lo, lo)/(4*pp))
    eps = np.ones(p); eps[0] = 0.5
    C = 2/math.sqrt(p*pp)*np.kron(C1, C2)                      # u(-1/tau) = C fv(tau)
    Ci = 4/math.sqrt(p*pp)*np.kron(C1.T*eps[None, :], C2)      # fv(-1/tau) = Ci u(tau)
    K = 2/math.sqrt(p*pp)*np.kron(K1, K2)                      # fw(-1/tau) = K fw(tau)
    N = p*k; Z = np.zeros((N, N))
    Smat = np.block([[Z, C, Z], [Ci, Z, Z], [Z, Z, K]])
    qI = np.array([Fr(a*a, 4*p) - Fr(b*b, 4*pp) for a in al for b in lo]); qO = np.array([Fr(j*j, 16*p) - Fr(l*l, 16*pp) for j in jo for l in lo])
    eI = np.exp(2j*np.pi*np.array([float(x) for x in qI])); eO = np.exp(2j*np.pi*np.array([float(x) for x in qO]))
    Tmat = np.block([[np.diag(eI), Z, Z], [Z, Z, np.diag(eO)], [Z, np.diag(eO), Z]])
    return p, pp, C1, C2, K1, K2, C, Ci, K, Smat, Tmat
for k in range(1, 7):
    p, pp, C1, C2, K1, K2, C, Ci, K, Sm, Tm = mats(k)
    N = p*k; d1 = np.ones(p); d1[0] = 2
    e = max(np.abs(C1 @ C1.T - p/2*np.diag(d1)).max(), np.abs(C2 @ C2 - pp/4*np.eye(k)).max(), np.abs(K1 @ K1 - p/2*np.eye(p)).max(),
            np.abs(K2 @ K2 - pp/2*np.eye(k)).max(), np.abs(K2 - K2.T).max(), np.abs(C @ Ci - np.eye(N)).max(), np.abs(K @ K - np.eye(N)).max())
    ST = Sm @ Tm
    e2 = max(np.abs(Sm @ Sm - np.eye(3*N)).max(), np.abs(ST @ ST @ ST - np.eye(3*N)).max())
    report("k = %d: C1 C1^T = (p/2) diag(2,1,..,1), C2^2 = p'/4, K1^2 = p/2, K2^2 = p'/2, K2 symmetric, C Ci = 1, K^2 = 1 (%.0e); S^2 = 1, (ST)^3 = 1 on the %d components (%.0e)" % (k, e, 3*N, e2), e < 1e-11 and e2 < 1e-10)

# ------------------------------------------------------------------ C
print("C. the laws for the K0-series (integer decisions for the weights)")
def series(k, j, l, signed, tau, cut=9.0):
    p, pp = 2*k + 2, 2*k + 1
    u, v = tau.real, tau.imag
    R = int(math.sqrt(cut*p/pp)) + 3
    n = np.arange(-R, R + 1, dtype=np.int64)[:, None]; m = np.arange(-R, R + 1, dtype=np.int64)[None, :]
    X = j + 4*p*n + 0*m; Y = l + 4*pp*m + 0*n
    Qn = pp*X*X - p*Y*Y                                  # 16 p p' Q(r)
    aX, aY = np.abs(X), np.abs(Y)
    w = (pp*aX > p*aY)*1.0 + (pp*aX == p*aY)*0.5 + (aX < aY)*1.0 + (aX == aY)*0.5
    keep = (w > 0) & (Qn != 0) & (np.abs(Qn) <= cut*16*p*pp)
    q = Qn[keep]/(16.0*p*pp)
    s = np.where(((n + m) % 2 == 0), 1.0, -1.0)[keep] if signed else 1.0
    return math.sqrt(v)*np.sum(w[keep]*s*np.exp(2j*np.pi*q*u)*k0(2*np.pi*np.abs(q)*v))
def Uf(k, j, l, tau): return series(k, j, l, True, tau)
def Vf(k, j, l, tau): return series(k, j, l, False, tau)
TAUS = (complex(0.3, 0.9), complex(-0.4, 1.1))
for k in (1, 2, 3):
    p, pp = 2*k + 2, 2*k + 1
    jo = list(range(1, 2*p, 2)); lall = list(range(1, 2*pp, 2)); lo = list(range(1, 2*k, 2))
    wT = wS1 = wS2 = wS3 = wS3f = wsym = 0.0; size = 0.0
    for tau in TAUS:
        t2 = -1/tau
        V = {(j, l): Vf(k, j, l, tau) for j in jo for l in lall}; W = {(j, l): Uf(k, j, l, tau) for j in jo for l in lall}
        U = {(a, b): Uf(k, 2*a, 2*b, tau) for a in range(p + 1) for b in range(pp + 1) if (a, b) != (0, 0)}
        size = max(size, max(abs(x) for x in list(V.values()) + list(W.values()) + list(U.values())))
        # symmetries: antiperiodic / periodic, even
        wsym = max(wsym, abs(Uf(k, 2 + 4*p, 2, tau) + Uf(k, 2, 2, tau)), abs(Uf(k, 2, 2 + 4*pp, tau) + Uf(k, 2, 2, tau)), abs(Uf(k, -2, 2, tau) - Uf(k, 2, 2, tau)),
                   abs(Uf(k, 1, -3, tau) - Uf(k, 1, 3, tau)), abs(Vf(k, 1 + 4*p, 3, tau) - Vf(k, 1, 3, tau)), abs(Vf(k, -1, 3, tau) - Vf(k, 1, 3, tau)),
                   max(abs(U[(p, b)]) for b in range(pp + 1)), max(abs(U[(a, pp)]) for a in range(p + 1)))
        # T
        for j in jo:
            for l in lall:
                ph = cmath.exp(2j*math.pi*(j*j/(16*p) - l*l/(16*pp)))
                wT = max(wT, abs(Vf(k, j, l, tau + 1) - ph*W[(j, l)]), abs(Uf(k, j, l, tau + 1) - ph*V[(j, l)]))
        for (a, b), val in U.items():
            wT = max(wT, abs(Uf(k, 2*a, 2*b, tau + 1) - cmath.exp(2j*math.pi*(a*a/(4*p) - b*b/(4*pp)))*val))
        # S, block I (every even class except 0): U_a(-1/tau) = (2/sqrt(pp')) sum cos cos V_{j,l}
        for a in range(p):
            for b in range(pp):
                if (a, b) == (0, 0): continue
                rhs = 2/math.sqrt(p*pp)*sum(math.cos(math.pi*a*j/(2*p))*math.cos(math.pi*b*l/(2*pp))*V[(j, l)] for j in jo for l in lall)
                wS1 = max(wS1, abs(Uf(k, 2*a, 2*b, t2) - rhs))
        # S, block II: fv(-1/tau) = (4/sqrt(pp')) sum eps cos cos u
        for j in jo:
            for l in lo:
                rhs = 4/math.sqrt(p*pp)*sum((0.5 if a == 0 else 1.0)*math.cos(math.pi*a*j/(2*p))*math.cos(math.pi*b*l/(2*pp))*U[(a, b)] for a in range(p) for b in lo)
                wS2 = max(wS2, abs(Vf(k, j, l, t2) - Vf(k, j, 2*pp - l, t2) - rhs))
        # S, block III: all U_y, y odd, and the folded form
        for j in jo:
            for l in lall:
                rhs = 2/math.sqrt(p*pp)*sum(math.cos(math.pi*j*j2/(4*p))*math.cos(math.pi*l*l2/(4*pp))*W[(j2, l2)] for j2 in jo for l2 in lall)
                wS3 = max(wS3, abs(Uf(k, j, l, t2) - rhs))
        fw = lambda j, l, f: f(j, l) - (-1)**((pp - l)//2)*f(j, 2*pp - l)
        for j in jo:
            for l in lo:
                rhs = 0
                for j2 in jo:
                    for l2 in lo:
                        c = math.cos(math.pi*l*l2/(4*pp)) - (-1)**(((pp - l)//2 + (l2 - 1)//2) % 2)*math.sin(math.pi*l*l2/(4*pp))
                        rhs += 2/math.sqrt(p*pp)*math.cos(math.pi*j*j2/(4*p))*c*fw(j2, l2, lambda x, y: W[(x, y)])
                wS3f = max(wS3f, abs(fw(j, l, lambda x, y: Uf(k, x, y, t2)) - rhs))
    report("k = %d, two tau, largest |function| %.2f: symmetries %.0e; T %.0e; S on U_a, every even a not in Z^2 (%d classes) %.0e; S on block II %.0e; S on U_y, every odd y (%d classes) %.0e; S on block III folded %.0e"
           % (k, size, wsym, wT, p*pp - 1, wS1, wS2, p*pp, wS3, wS3f), max(wsym, wT, wS1, wS2, wS3, wS3f) < 2e-12)

# ------------------------------------------------------------------ D
print("D. the hypotheses of the criterion (exact)")
def frac(x): return x - math.floor(x)
for k in range(1, 9):
    p, pp = 2*k + 2, 2*k + 1; M = 4*k + 3
    g = lambda x: (M*x[0] + (M - 1)*x[1], (M + 1)*x[0] + M*x[1])
    cong = lambda x, y: (x[0] - y[0]).denominator == 1 and (x[1] - y[1]).denominator == 1
    st = lambda x: (-x[0], x[1])
    Bf = lambda r, s: 2*p*r[0]*s[0] - 2*pp*r[1]*s[1]
    b = (Fr(1, 4*p), Fr(1, 4*pp)); zero = (Fr(0), Fr(0))
    mu_b = (g(b)[0] - st(b)[0], g(b)[1] - st(b)[1]); mu_bs = (g(st(b))[0] - b[0], g(st(b))[1] - b[1])
    ok = mu_b == (1, 1) and mu_bs == (0, 0)
    def hyp(a, mus):
        h = cong(g(a), st(a)) and cong(g(st(a)), a)
        h &= all(Bf(a, mu).denominator == 1 and Bf(st(a), mu).denominator == 1 for mu in mus)
        h &= (a[0] + a[1]).denominator != 1 and (a[0] - a[1]).denominator != 1
        return h
    for al in range(p):
        for be in range(1, 2*k, 2): ok &= hyp((Fr(al, 2*p), Fr(be, 2*pp)), [mu_b, mu_bs])
    for j in range(1, 2*p, 2):
        for l in range(1, 2*pp, 2):
            y = (Fr(j, 4*p), Fr(l, 4*pp)); ok &= hyp(y, [mu_b, mu_bs]) and hyp(y, [zero])
    report("k = %d: gamma_M a = a*, gamma_M a* = a mod Z^2, B(a, mu) integral for the shifts mu of b (and mu = 0 for the second argument 0), a1 +- a2 not integral: for the %d classes of the three blocks" % (k, p*k + 2*p*pp), ok)

# ------------------------------------------------------------------ E
print("E. frequencies; the first coefficients; rank")
for k in range(1, 6):
    p, pp = 2*k + 2, 2*k + 1
    ok = True; firsts = []
    def coeffs(j, l, signed, bound):
        d = {}
        R = int(math.sqrt(bound*p/pp)) + 3
        for n in range(-R, R + 1):
            for m in range(-R, R + 1):
                X = j + 4*p*n; Y = l + 4*pp*m; Qn = pp*X*X - p*Y*Y
                w = Fr(int(pp*abs(X) > p*abs(Y))) + Fr(int(pp*abs(X) == p*abs(Y)), 2) + Fr(int(abs(X) < abs(Y))) + Fr(int(abs(X) == abs(Y)), 2)
                if w and Qn and abs(Qn) <= bound*16*p*pp:
                    d[Qn] = d.get(Qn, 0) + w*((1 - 2*((n + m) % 2)) if signed else 1)
        return {e: c for e, c in d.items() if c != 0}
    zero = 0
    for al in range(p):
        for be in range(1, 2*k, 2):
            d = coeffs(2*al, 2*be, True, 6); ok &= all(e % 4 == 0 for e in d); zero += (len(d) == 0)
    for j in range(1, 2*p, 2):
        for l in range(1, 2*k, 2):
            dv = coeffs(j, l, False, 6); dv2 = coeffs(j, 2*pp - l, False, 6); dw = coeffs(j, l, True, 6); dw2 = coeffs(j, 2*pp - l, True, 6)
            s = (-1)**((pp - l)//2)
            fv = {e: dv.get(e, 0) - dv2.get(e, 0) for e in set(dv) | set(dv2)}; fw = {e: dw.get(e, 0) - s*dw2.get(e, 0) for e in set(dw) | set(dw2)}
            fv = {e: c for e, c in fv.items() if c}; fw = {e: c for e, c in fw.items() if c}
            ok &= all(e % 2 == 1 for e in list(fv) + list(fw)); zero += (len(fv) == 0) + (len(fw) == 0)
    report("k = %d: 16pp'Q(r) is divisible by 4 in block I and odd in blocks II, III; none of the %d functions has all coefficients 0 for |Q| <= 6" % (k, 6*k*(k + 1)), ok and zero == 0)
def rank_mod(rows, P=2147483629):
    rows = [[x % P for x in r] for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], P - 2, P); rows[rk] = [x*inv % P for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c]:
                f = rows[i][c]; rows[i] = [(x - f*y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows): break
    return rk
def coeffs2(k, j, l, signed, bound):
    p, pp = 2*k + 2, 2*k + 1; d = {}
    R = int(math.sqrt(bound*p/pp)) + 3
    for n in range(-R, R + 1):
        for m in range(-R, R + 1):
            X = j + 4*p*n; Y = l + 4*pp*m; Qn = pp*X*X - p*Y*Y
            w2 = 2*int(pp*abs(X) > p*abs(Y)) + int(pp*abs(X) == p*abs(Y)) + 2*int(abs(X) < abs(Y)) + int(abs(X) == abs(Y))
            if w2 and Qn and abs(Qn) <= bound*16*p*pp:
                d[Qn] = d.get(Qn, 0) + w2*((1 - 2*((n + m) % 2)) if signed else 1)
    return d
for k in (1, 2, 3, 4):
    p, pp = 2*k + 2, 2*k + 1; N = 6*k*(k + 1); bound = 4
    fs = [coeffs2(k, 2*a, 2*b, True, bound) for a in range(p) for b in range(1, 2*k, 2)]
    for signed in (False, True):
        for j in range(1, 2*p, 2):
            for l in range(1, 2*k, 2):
                d1 = coeffs2(k, j, l, signed, bound); d2 = coeffs2(k, j, 2*pp - l, signed, bound)
                s = (-1)**((pp - l)//2) if signed else 1
                fs.append({e: d1.get(e, 0) - s*d2.get(e, 0) for e in set(d1) | set(d2)})
    exps = sorted(set().union(*[set(f) for f in fs]))
    rk = rank_mod([[f.get(e, 0) for e in exps] for f in fs])
    report("k = %d: the Fourier coefficients of the %d functions for |Q| <= %d (%d exponents, twice the coefficients as integers): rank %d modulo a prime" % (k, N, bound, len(exps), rk), rk == N)
# ------------------------------------------------------------------ F
print("F. k = 1: the components with odd alpha and Cohen's coefficients T(n)")
B1 = 160
u21 = coeffs2(1, 4, 2, True, B1)                       # frequencies n/6: 192 Q = 32 n, coefficient T(n)
Tn = {e//32: c//2 for e, c in u21.items() if c}
ok = all(e % 32 == 0 for e in u21) and all(n % 24 == 1 for n in Tn) and [Tn.get(n, 0) for n in (1, 25, 49, 73, 97, -23, -47, -71, -167)] == [1, 1, -1, 2, -2, -2, -2, -2, 2]
cnt = 0
for (j, res) in ((2, 1), (6, 25)):                     # u_(1,1): n = 1 mod 48; u_(3,1): n = 25 mod 48
    d = coeffs2(1, j, 2, True, B1/8)                   # frequencies m/48: 192 Q = 4 m; twice the coefficient
    for e, c2 in d.items():
        m = e//4; n = -m
        chi = 1 if n % 96 in (1, 25) else -1
        ok &= e % 4 == 0 and n % 48 == res and c2 == chi*Tn.get(n, 0); cnt += 1
    ok &= all((-n*4 in d) for n in Tn if n % 48 == res and abs(n) <= B1*6)
report("the coefficient of e(-n u/48) in u_(1,1) (n = 1 mod 48) and u_(3,1) (n = 25 mod 48) is chi(n) T(n)/2, chi = +1 for n = 1, 25 and -1 for n = 49, 73 mod 96: %d coefficients, |n| <= %d" % (cnt, B1*6), ok and cnt >= 50)
print("time %.0f s" % (time.time() - T0))
print("all checks passed:", all(ALL))
