"""Independent check of addendum v128 (Lemma P104), Claude Opus 5.5, 6 Dec 2026. Own code from v105 §1 and v128;
nothing from the scripts of v105 or v128. Symbolic in x and q (sympy).

  The maps of v105 §1:  T1[x] = x,  T1[x^{-j}(x;q)_{j+1}] = x^{-j}(1 - x)(x q^{-j};q)_{2j+1};
                        T2[x^{-j}(qx;q)_j] = x^{-j}(x q^{1-j};q)_{2j}.
  Definitions: T1 phi_{2j+3} = x^{-j}(1 + x^{2j+3})/(1 + x);  T2 psi_m = x^{1-m}(1 - q^m x^{2m})/(1 - q x^2).
  Lemma P104: phi_{2j+3} = x + sum_{r=0}^{j} q^{-(r+1)(j-r)} [j+r+2; 2r+2] x^{-r}(x)_{r+1},
              psi_m = sum_{r=0}^{m-1} q^{-r(m-1-r)} [m+r; 2r+1] x^{-r}(qx)_r.
  Checked: T1, T2 applied to the closed forms give the targets, j <= 7, m <= 8; the first values of v105
  (phi_3 = 1, phi_5 = x^{-1} + q^{-1}(1 - x), psi_1 = 1, psi_2 = 1 + x^{-1}).  Control: one q-binomial changed.
"""
import sympy as sp
x, q = sp.symbols('x q')
def poch(a, n): return sp.prod([1 - a * q ** i for i in range(n)])
def qbin(n, k):
    if k < 0 or k > n: return 0
    return sp.cancel(sp.prod([1 - q ** (n - i) for i in range(k)]) / sp.prod([1 - q ** (i + 1) for i in range(k)]))
def T1_basis(j): return x ** (-j) * (1 - x) * poch(x * q ** (-j), 2 * j + 1)
def T2_basis(j): return x ** (-j) * poch(x * q ** (1 - j), 2 * j)
def phi_coeffs(j, bump=False):                 # the closed form: c = 1 (coefficient of x), a_r
    return [q ** (-(r + 1) * (j - r)) * qbin(j + r + 2 + (1 if bump and r == 0 else 0), 2 * r + 2) for r in range(j + 1)]
def psi_coeffs(m): return [q ** (-r * (m - 1 - r)) * qbin(m + r, 2 * r + 1) for r in range(m)]
def same(a, b): return sp.simplify(sp.together(a - b)) == 0
ok = True
for j in range(0, 8):
    img = x + sum(a * T1_basis(r) for r, a in enumerate(phi_coeffs(j)))
    ok &= same(img, x ** (-j) * (1 + x ** (2 * j + 3)) / (1 + x))
print(('ok   ' if ok else 'FAIL ') + 'Lemma P104: T1 phi_{2j+3} = x^{-j}(1 + x^{2j+3})/(1 + x) for the closed form, j <= 7')
ok2 = True
for m in range(1, 9):
    img = sum(a * T2_basis(r) for r, a in enumerate(psi_coeffs(m)))
    ok2 &= same(img, x ** (1 - m) * (1 - q ** m * x ** (2 * m)) / (1 - q * x ** 2))
print(('ok   ' if ok2 else 'FAIL ') + 'Lemma P104: T2 psi_m = x^{1-m}(1 - q^m x^{2m})/(1 - q x^2) for the closed form, m <= 8')
phi = lambda j: x + sum(a * x ** (-r) * poch(x, r + 1) for r, a in enumerate(phi_coeffs(j)))
psi = lambda m: sum(a * x ** (-r) * poch(q * x, r) for r, a in enumerate(psi_coeffs(m)))
ok3 = same(phi(0), 1) and same(phi(1), 1 / x + (1 - x) / q) and same(psi(1), 1) and same(psi(2), 1 + 1 / x)
print(('ok   ' if ok3 else 'FAIL ') + 'the first values of v105: phi_3 = 1, phi_5 = x^-1 + q^-1(1 - x), psi_1 = 1, psi_2 = 1 + x^-1')
img = x + sum(a * T1_basis(r) for r, a in enumerate(phi_coeffs(3, bump=True)))
ctrl = not same(img, x ** (-3) * (1 + x ** 9) / (1 + x))
print(('ok   ' if ctrl else 'FAIL ') + 'control: [j+r+2; 2r+2] at r = 0 replaced by [j+3; 2] (j = 3) must fail')
print('\nALL OK' if ok and ok2 and ok3 and ctrl else '\nSOME CHECKS FAILED')
