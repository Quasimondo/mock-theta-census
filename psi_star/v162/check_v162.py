"""Independent check of addendum v162, Claude Opus 5.5, 7 Dec 2026. Own code from the text; nothing from d1243.py.
Exact series in q below q^P (python-flint).
  1. (A), (B), (U); S_d = (-1)^d (f - 2 P_d) for d <= 10 (the input from docs/d1151-identity.md).
  2. Theorem 153 (a), (b) (for d <= 6, and the formula for g), (c), (d), each against X = d1243 computed as the double sum
     (and X identified with census2/cands2.json).
  3. Theta: its first terms, its largest coefficient below q^200 (v162: 8); Remark 2 (ii): Theta' = Theta - 4 psi theta_p
     reaches 12; (1 - q)X = -4 psi g + Theta' f + tails is not tested (no formula for the tails is given).
  4. Remark 5: ChatGPT's (7) holds (r <= 4, s <= 3); its (8) fails as printed and holds with -2/(-q)_{r-1} (r >= 1), -4 (r = 0).
"""
import json
from flint import fmpz_poly
P = 220
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= bool(ok); print(('ok   ' if ok else 'FAIL ') + name, flush=True)
def tr(p, n=P): c = p.coeffs()[:n]; return fmpz_poly(c) if c else fmpz_poly(0)
def mono(e): return fmpz_poly([0]*e + [1]) if e < P else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*P; out[0] = 1
    for k in range(1, P): out[k] = -sum(c[i]*out[k - i] for i in range(1, min(k, len(c) - 1) + 1))
    return fmpz_poly(out)
MM = 40
mq = [fmpz_poly([1])]
for m in range(1, MM + 20): mq.append(tr(mq[-1]*(1 + mono(m))))
imq = [inv(p) for p in mq]
def T(d, j):
    acc = fmpz_poly(0)
    for n in range(MM):
        e = n*n + (d + j)*n
        if e < P: acc += tr(mono(e)*tr(imq[n]*imq[n + d]))
    return acc
S = lambda d: T(d, 0)
f = S(0); g = T(0, 1); h = T(0, 2)
Pd = lambda d: sum((((-1)**k)*imq[k] for k in range(d)), fmpz_poly(0))
X = fmpz_poly(0)
for m in range(MM):
    for n in range(MM):
        e = m*m - m*n + n*n + m + n
        if e < P: X += tr(mono(e)*tr(imq[m]*imq[n]))
x = {y['id']: y for y in json.load(open('../../census2/cands2.json'))}[1243]
report('0. d1243 = sum q^(m^2 - mn + n^2 + m + n)/((-q)_m (-q)_n) (census entry)', (x['a'], x['b'], x['c'], x['d'], x['e'], x['s1'], x['s2'], x['f1'], x['f2'], x['cp']) == (2, -1, 2, 2, 2, 1, 1, '1/(-q)', '1/(-q)', ''))
one = fmpz_poly([1])
ok = all(T(d, j + 1) + T(d, j) == tr(2*imq[d] + mono(1 + d + j)*T(d + 1, j + 1)) for d in range(6) for j in range(4))
ok &= all(tr(mono(d)*T(d, j + 1)) + T(d, j) == T(d - 1, j + 1) for d in range(1, 7) for j in range(4))
ok &= f + 2*g + tr((1 - mono(1))*h) == 4*one
ok &= all(S(d) == ((-1)**d)*(f - 2*Pd(d)) for d in range(11))
report(f'1. (A), (B) for d <= 5, 6, j <= 3; (U); S_d = (-1)^d (f - 2 P_d) for d <= 10; below q^{P}', ok)
# 2. Theorem 153
a = h + 2*sum((tr(mono(d*d + d)*T(d, 2)) for d in range(1, 16)), fmpz_poly(0))
okA = a == X
okB = all(T(d, 1) == sum((tr(mono((i - d - 1)*(i + d)//2)*S(i)) for i in range(d + 1, 40)), fmpz_poly(0)) for d in range(7))
thp = sum((((-1)**j)*mono(j*(j + 1)//2) for j in range(30)), fmpz_poly(0))
okB &= g == tr(-thp*f - 2*sum((((-1)**i)*tr(mono(i*(i - 1)//2)*Pd(i)) for i in range(1, 30)), fmpz_poly(0)))
c = 4*one - f - 2*g + 4*sum((tr(mono(d*d)*imq[d - 1]) for d in range(1, 16)), fmpz_poly(0)) - 2*sum((tr(mono(d*d)*(T(d - 1, 1) + T(d, 1))) for d in range(1, 16)), fmpz_poly(0))
okC = c == tr((1 - mono(1))*X)
t = lambda j: j*(j + 1)//2
Th = -one
for j in range(25):
    for d in range(25):
        w = (1 if j > d else 0) + (1 if j >= d - 1 else 0)
        if w and t(j) + t(d) < P: Th += 2*w*((-1)**j)*mono(t(j) + t(d))
def b(d): return sum((((-1)**i)*tr(mono((i - d - 1)*(i + d)//2)*Pd(i)) for i in range(d + 1, 40)), fmpz_poly(0))
B = [b(d) for d in range(16)]
Rr = one + B[0] + sum((tr(mono(d*d)*(imq[d - 1] + B[d - 1] + B[d])) for d in range(1, 16)), fmpz_poly(0))
okD = tr(Th*f + 4*Rr) == tr((1 - mono(1))*X)
report(f'2. Theorem 153: (a) {okA}, (b) for d <= 6 and the formula for g {okB}, (c) {okC}, (d) {okD}; each against the double sum, below q^{P}', okA and okB and okC and okD)
# 3. Theta
cth = Th.coeffs()[:200]
psi = sum((mono(t(j)) for j in range(25)), fmpz_poly(0))
cth2 = tr(Th - 4*psi*thp).coeffs()[:200]
report(f'3. Theta = 1 - 2q - 2q^2 + 4q^3 + 2q^4 - 2q^6 - 4q^7 ...; max |coefficient| below q^200: {max(map(abs, cth))} (v162: 8); Theta - 4 psi theta_p: {max(map(abs, cth2))} (v162: 12)',
       [int(v) for v in cth[:8]] == [1, -2, -2, 4, 2, 0, -2, -4] and max(map(abs, cth)) == 8 and max(map(abs, cth2)) == 12)
# 4. Remark 5
ok7 = all(T(r, s) + T(r + 1, s) == tr(2*imq[r] - tr((1 - mono(s))*mono(r + 1)*T(r + 1, s + 1))) for r in range(5) for s in range(4))
def eq8(r, s, corrected):
    lhs = tr((mono(r + s - 1) - mono(r))*T(r, s))
    k = (4*one if r == 0 else 2*imq[r - 1]) if corrected else one
    return lhs == tr(T(r, s - 2) - k + (1 + mono(r))*T(r, s - 1))
ok8p = all(eq8(r, s, True) for r in range(5) for s in range(2, 5))
bad8 = [ (r, s) for r in range(5) for s in range(2, 5) if eq8(r, s, False)]
report(f'4. Remark 5: ChatGPT (7) holds for r <= 4, s <= 3: {ok7}; (8) corrected holds for r <= 4, 2 <= s <= 4: {ok8p}; (8) as printed holds nowhere: {not bad8}', ok7 and ok8p and not bad8)
print('ALL OK' if ok_all else 'SOME FAILED')
