"""Reading request L7 (23 Dec 2026): Zwegers, arXiv:1002.1175 (pp. 3-6, 9-11, 13-14) and
Bringmann-Lovejoy-Rolen, arXiv:1603.01783v3 (pp. 4, 8-10, 13-14, 16-17), from the PAGE IMAGES.
First family: A = diag(M+1, 1-M), M = 2k+2, so M+1 = p = 2k+3, M-1 = p' = 2k+1; r = a + (n, nu),
a = (alpha/(2p), beta/(2p')), X = 2p(n + a1) = 2pn + alpha, Y = 2p'(nu + a2) = 2p'nu + beta.
 1. With BLR's P, c(t), t_l (p. 13) and c_perp(t) (p. 8): rho_A(r) = 1/2(1 - sgn(B(r,c1)B(r,c2))) is 1 exactly on
    p'|X| > p|Y| (never 1/2 there); rho_A_perp = 1 exactly on |X| < |Y| and 1/2 exactly on |X| = |Y| (sgn(0) = 0).
 2. Edge points |X| = |Y| occur for every alpha, beta (first family); none in the second family (parity).
 3. BLR p. 17, question 1): the printed range |(M+1)n+M-1| < 2|(M-1)nu+M-1-2l| against |X| < |Y|.
 4. Every component (odd alpha <= 2k+1, odd beta <= 2k-1) with b = (1/(2p), 1/(2p')): a1 +- a2 not in Z,
    Q != 0 on a + Z^2, and the hypothesis of BLR Theorem 1.2 (either alternative), as printed on p. 4/10.
 5. S: (a, b) -> (-b + mu, a), mu in A^{-1}Z^2 / Z^2 (Zwegers Thm 2.4, BLR Thm 2.5): every image class is,
    up to Z^2, a -> -a and the involution * of BLR §3.1, one of our components or a class with
    alpha = p or beta = p' (where Phi-hat vanishes, being equal to minus itself).
Run: ~/venvs/general/bin/python check_zwegers_blr_l7.py f1a & ... f1b & ... f2  (parts in parallel, under a minute each)
"""
import sys
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 40
def sgn(x): return (x > 0) - (x < 0)
ok_all = True
PART = sys.argv[1] if len(sys.argv) > 1 else 'all'
JOBS = {'f1a': [(1, k) for k in range(1, 6)], 'f1b': [(1, k) for k in range(6, 9)], 'f2': [(2, k) for k in range(1, 7)]}
JOBS['all'] = JOBS['f1a'] + JOBS['f1b'] + JOBS['f2']
for fam, k in JOBS[PART]:
    M = 2 * k + 2 if fam == 1 else 4 * k + 3
    p, pp = (M + 1, M - 1) if fam == 1 else (2 * k + 2, 2 * k + 1)
    ALS = range(1, 2 * k + 2, 2) if fam == 1 else range(0, 2 * k + 1, 2)
    A = ((p, 0), (0, -pp))
    B = lambda r, s: p * r[0] * s[0] - pp * r[1] * s[1]
    # 1. BLR: c(t) = (sqrt(2/(M+1)) sinh t, sqrt(2/(M-1)) cosh t); c_perp(t) = P^{-1}(e^t, e^-t)
    P = mp.matrix([[mp.sqrt(M + 1), mp.sqrt(M - 1)], [mp.sqrt(M + 1), -mp.sqrt(M - 1)]]) / mp.sqrt(2)
    Pi = P ** -1
    def c(t): return Pi * mp.matrix([mp.e ** t, -mp.e ** (-t)])
    def cp(t): return Pi * mp.matrix([mp.e ** t, mp.e ** (-t)])
    ts = [(-1) ** (l + 1) * mp.asinh(-mp.sqrt(mp.mpf(M - 1) / 2)) for l in (1, 2)]
    cl = [mp.matrix([(-1) ** l * (M - 1), M + 1]) / mp.sqrt(M * M - 1) for l in (1, 2)]
    for l in (0, 1):
        assert mp.norm(c(ts[l]) - cl[l]) < mp.mpf(10) ** -30, "c(t_l) != c_l"
    c1p, c2p = cp(ts[0]), cp(ts[1])
    Bm = lambda r, v: (M + 1) * r[0] * v[0] - (M - 1) * r[1] * v[1]
    def S0(x):  # sign with exact zero detection
        return 0 if abs(x) < mp.mpf(10) ** -25 else (1 if x > 0 else -1)
    edges = 0
    for al in ALS:
        for be in range(1, 2 * k, 2):
            for n in range(-12, 13):
                for nu in range(-12, 13):
                    X, Y = 2 * p * n + al, 2 * pp * nu + be
                    r = (mp.mpf(X) / (2 * p), mp.mpf(Y) / (2 * pp))
                    rhoA = (1 - S0(Bm(r, cl[0]) * Bm(r, cl[1]))) / mp.mpf(2)
                    rhoP = (1 - S0(Bm(r, c1p) * Bm(r, c2p))) / mp.mpf(2)
                    wantA = 1 if pp * abs(X) > p * abs(Y) else 0
                    wantP = 1 if abs(X) < abs(Y) else (mp.mpf(1) / 2 if abs(X) == abs(Y) else 0)
                    ok_all &= rhoA == wantA and rhoP == wantP
                    edges += abs(X) == abs(Y)
                    # 3. BLR's printed range of question 1) (data of F1: alpha = 2k+1, beta = 2k-2l+1)
    # 3
    bad3 = 0; tot3 = 0; negp = 0
    for l in (range(1, k + 1) if fam == 1 else []):
        for n in range(-15, 16):
            for nu in range(-15, 16):
                X, Y = 2 * (M + 1) * n + M - 1, 2 * (M - 1) * nu + M - 1 - 2 * l
                printed = abs((M + 1) * n + M - 1) < 2 * abs((M - 1) * nu + M - 1 - 2 * l)
                tot3 += 1; bad3 += printed != (abs(X) < abs(Y))
                e = -Fr((M - 1) * X * X - (M + 1) * Y * Y, 8 * (M + 1) * (M - 1))   # the printed exponent
                if printed and e < 0: negp += 1
                if abs(X) <= abs(Y) and e <= 0: ok_all = False
    # 4
    b = (Fr(1, 2 * p), Fr(1, 2 * pp)) if fam == 1 else (Fr(1, 8 * (k + 1)), Fr(1, 4 * (2 * k + 1)))
    g = ((M, M - 1), (M + 1, M))
    gm = lambda v: (g[0][0] * v[0] + g[0][1] * v[1], g[1][0] * v[0] + g[1][1] * v[1])
    star = lambda v: (-v[0], v[1])
    isZ = lambda v: all(x.denominator == 1 for x in v)
    Bq = lambda r, s: (M + 1) * r[0] * s[0] - (M - 1) * r[1] * s[1]
    def sim(u, v):  # (a,b) ~ (alpha,beta), as printed on p. 10
        (a, bb), (al_, be_) = u, v
        for s in (1, -1):
            if isZ((a[0] + s * al_[0], a[1] + s * al_[1])):
                mu = (bb[0] + s * be_[0], bb[1] + s * be_[1])
                if isZ(mu) and Bq(a, mu).denominator == 1: return True
        return False
    ok4 = True
    for al in ALS:
        for be in range(1, 2 * k, 2):
            a = (Fr(al, 2 * p), Fr(be, 2 * pp))
            ok4 &= not isZ((a[0] + a[1], 0)) and not isZ((a[0] - a[1], 0))
            hyp = sim((gm(a), gm(b)), (a, b)) or (sim((gm(a), gm(b)), (star(a), star(b))) and sim((gm(star(a)), gm(star(b))), (a, b)))
            ok4 &= hyp
    # Q != 0: p' X^2 = p Y^2 impossible since p p' = (2k+2)^2 - 1 is not a square
    ok4 &= int(mp.sqrt((M + 1) * (M - 1))) ** 2 != (M + 1) * (M - 1)
    if fam == 2:
        print(f'family 2, k={k}: 1. cones {"PASS" if ok_all else "FAIL"} ({edges} edge points); 4. hypotheses of Thm 1.2 for alpha in {{0, ..., 2k}} even: {"PASS" if ok4 else "FAIL"}')
        continue
    # 5
    ours = {(al % (2 * p), be % (2 * pp)) for al in range(1, 2 * k + 2, 2) for be in range(1, 2 * k, 2)}
    def canon(al, be):  # orbit under (al,be) -> (-al,-be), (-al,be) mod (2p, 2p')
        return {(s1 * al % (2 * p), s2 * be % (2 * pp)) for s1 in (1, -1) for s2 in (1, -1)}
    ok5 = True; images = set()
    for (al, be) in ours:
        for j in range(p):
            for i in range(pp):
                # -b + mu, mu = (j/p, i/p'): numerators (2j - 1, 2i - 1) over (2p, 2p')
                A1, A2 = (2 * j - 1) % (2 * p), (2 * i - 1) % (2 * pp)
                orb = canon(A1, A2)
                hit = orb & ours
                zero = A1 == p or A2 == pp
                ok5 &= bool(hit) or zero
                if hit: images.add(min(hit))
    ok5 &= images == ours
    print(f"k={k}: 1. cones and weights {'PASS' if ok_all else 'FAIL'} ({edges} edge points |X|=|Y| in the window);"
          f" 3. printed range differs from |X|<|Y| in {bad3} of {tot3} terms, {negp} of them with exponent < 0; 4. {'PASS' if ok4 else 'FAIL'}; 5. {'PASS' if ok5 else 'FAIL'}")
