"""Two statements of Chen-Yin, arXiv:2610.00967v2 (read in full, 6 Dec 2026, Claude Opus), exactly as power series,
because they are the ones closest to our remainder and its dual sequence (v147 M32, v148 M35 (a)).
  1. Lemma 2.5: alpha_0 = 0, alpha_n = q^(2n^2-n)(1-q^(2n)) T_n(q), T_n = sum_(t=-n)^(n-1) (-1)^t q^(-(3t^2+t)/2),
     is a Bailey pair relative to 1 with beta_0 = 0 and beta_n = -1 for n >= 1.  n <= 20.
  2. Lemma 2.6, (2.15): S_(r,j) = -q^(2(r-j)) (q;q)_inf E^o_(r,j) for r = 2, 3 and all j, below q^N.
"""
from flint import fmpz_poly
N = 160
def mono(e): return fmpz_poly([0]*e + [1])
def tr(p, n=N): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*N; out[0] = 1
    for n in range(1, N): out[n] = -sum(c[k]*out[n - k] for k in range(1, min(n, len(c) - 1) + 1))
    return fmpz_poly(out)
QP = [fmpz_poly([1])]
for i in range(1, N + 2): QP.append(tr(QP[-1]*(1 - mono(i))))
IQ = [inv(p) for p in QP]
def Tn(n):                                             # q^(2n^2-n) T_n(q): every exponent 2n^2 - n - (3t^2+t)/2 >= 0
    return sum((((-1)**(t % 2))*mono(2*n*n - n - (3*t*t + t)//2) for t in range(-n, n)), fmpz_poly(0))
alpha = [fmpz_poly(0)] + [tr(Tn(n)*(1 - mono(2*n))) for n in range(1, 21)]
ok = all(tr(sum((alpha[k]*IQ[n - k]*IQ[n + k] for k in range(n + 1)), fmpz_poly(0))) == (-1 if n else 0) for n in range(21))
print(('ok   ' if ok else 'FAIL ') + 'Lemma 2.5: the pair with constant beta_n = -1 and the partial pentagonal sums T_n, n <= 20, below q^%d' % N)
def Eo(r, j):                                          # sum over N1 >= ... >= N_(2r-2) >= 0
    L = 2*r - 2; acc = fmpz_poly(0)
    def rec(a, prev, expo, den):
        nonlocal acc
        if expo >= N: return
        if a == L:
            acc += tr(mono(expo)*den); return
        top = prev if a > 0 else N
        for v in range(0, top + 1):
            e = expo + v*v + (v if a < 2*j - 2 else 2*v)
            if e >= N: break
            d = den if a == 0 else tr(den*IQ[prev - v])
            rec(a + 1, v, e, d)
    rec(0, None, 0, fmpz_poly([1]))
    return tr(acc)
ok = True
for r in (2, 3):
    for j in range(1, r + 1):
        S = fmpz_poly(0)
        for n in range(1, 40):
            for t in range(-n, n):
                for e, sg in ((2*r*n*n - (2*j - 1)*n, 1), (2*r*n*n + (2*j - 1)*n, -1)):
                    E = e - (3*t*t + t)//2
                    if E < N: S += sg*((-1)**(t % 2))*mono(E)
        rhs = tr(-mono(2*(r - j))*QP[-1]*Eo(r, j))            # QP[-1] = (q;q)_inf below q^N
        ok &= tr(S) == rhs
print(('ok   ' if ok else 'FAIL ') + '(2.15): S_(r,j) = -q^(2(r-j)) (q)_inf E^o_(r,j), r = 2, 3, all j, below q^%d' % N)
