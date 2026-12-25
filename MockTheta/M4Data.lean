module

public import QSeries.Modular.ThetaKron

/-!
# v106 Theorems 116, 117: the identities as data

Each identity `Σ ± Q^k X Y = 0` of v106 §2 (with `X, Y` among `T_a`, `N(r, s)`, `(Q)∞`, `f(a)`)
as a list of terms `QSeries.Modular.ET`, for the kernel checks `MockTheta.M4K116a` etc. A unary
series is a signed sum of pieces `(A, B, c, M)`, `Σ_n Q^{An²+Bn+c}` truncated at `|n| ≤ M`:

* `T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a})`;
* `N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs})`;
* `(Q)∞ = Σ_n (Q^{6n²−n} − Q^{6n²+5n+1})` (Euler, `k = 2n` and `k = 2n + 1`);
* `f(a) = Σ_s (−1)^s Q^{(35s²+as)/2} = Σ_n (Q^{70n²+an} − Q^{70n²+(70+a)n+(35+a)/2})` (`a` odd).
-/

@[expose] public section

namespace MockTheta.M4

open QSeries.Modular

/-- `T_a`. -/
def m4_T (a : ℤ) : US := ([(15, 5 - 3 * a, 0, 35)], [(15, 5 + 3 * a, a, 35)])

/-- `N(r, s)`. -/
def m4_N (r s : ℤ) : US := ([(35, 7 * r - 5 * s, 0, 23)], [(35, 7 * r + 5 * s, r * s, 23)])

/-- `(Q)∞`. -/
def m4_P : US := ([(6, -1, 0, 56)], [(6, 5, 1, 56)])

/-- `f(a)`, `a` odd. -/
def m4_f (a : ℤ) : US := ([(70, a, 0, 17)], [(70, 70 + a, (35 + a) / 2, 17)])

/-- Theorem 116, F₁, ℓ = 1, 𝒜*: `T₂N(1,1) − Q⁴T₃N(4,1) = (Q)∞(f(1) + Q³f(29))`; shift `S = 38`. -/
def m4_E1 : List ET :=
  [(true, 0, m4_T 2, m4_N 1 1), (false, 4, m4_T 3, m4_N 4 1), (false, 0, m4_P, m4_f 1),
    (false, 3, m4_P, m4_f 29)]

/-- Theorem 116, F₁, ℓ = 1, ℬ*: `Q·T₂N(3,1) − T₃N(2,1) = −(Q)∞f(15)`; shift `S = 710`. -/
def m4_E2 : List ET :=
  [(true, 1, m4_T 2, m4_N 3 1), (false, 0, m4_T 3, m4_N 2 1), (true, 0, m4_P, m4_f 15)]

/-- Theorem 116, F₁, ℓ = 2, 𝒜*: `Q⁴T₁N(4,1) − Q·T₄N(1,1) = −Q(Q)∞f(15)`; shift `S = -130`. -/
def m4_E3 : List ET :=
  [(true, 4, m4_T 1, m4_N 4 1), (false, 1, m4_T 4, m4_N 1 1), (true, 1, m4_P, m4_f 15)]

/-- Theorem 116, F₁, ℓ = 2, ℬ*: `T₁N(2,1) − Q²T₄N(3,1) = (Q)∞(f(13) − Q²f(27))`; shift `S = 542`. -/
def m4_E4 : List ET :=
  [(true, 0, m4_T 1, m4_N 2 1), (false, 2, m4_T 4, m4_N 3 1), (false, 0, m4_P, m4_f 13),
    (true, 2, m4_P, m4_f 27)]

/-- Theorem 116, F₃, ℓ = 1, 𝒜*: `−T₂N(1,3) + Q·T₃N(1,4) = (Q)∞(−f(11) + Q³f(31))`;
shift `S = 398`. -/
def m4_E5 : List ET :=
  [(false, 0, m4_T 2, m4_N 1 3), (true, 1, m4_T 3, m4_N 1 4), (true, 0, m4_P, m4_f 11),
    (false, 3, m4_P, m4_f 31)]

/-- Theorem 116, F₃, ℓ = 1, ℬ*: `−T₂N(2,4) + T₃N(2,3) = Q²(Q)∞f(25)`; shift `S = 230`. -/
def m4_E6 : List ET :=
  [(false, 0, m4_T 2, m4_N 2 4), (true, 0, m4_T 3, m4_N 2 3), (false, 2, m4_P, m4_f 25)]

/-- Theorem 116, F₃, ℓ = 2, 𝒜*: `Q·T₄N(1,3) − Q·T₁N(1,4) = Q²(Q)∞f(25)`; shift `S = 230`. -/
def m4_E7 : List ET :=
  [(true, 1, m4_T 4, m4_N 1 3), (false, 1, m4_T 1, m4_N 1 4), (false, 2, m4_P, m4_f 25)]

/-- Theorem 116, F₃, ℓ = 2, ℬ*: `Q·T₄N(2,4) − T₁N(2,3) = (Q)∞(−f(3) + Q·f(17))`; shift `S = 62`. -/
def m4_E8 : List ET :=
  [(true, 1, m4_T 4, m4_N 2 4), (false, 0, m4_T 1, m4_N 2 3), (true, 0, m4_P, m4_f 3),
    (false, 1, m4_P, m4_f 17)]

/-- Theorem 117, ℓ = 1, 𝒜*: `T₃N(1,2) − Q²T₂N(4,2) = (Q)∞(f(9) + Q·f(19))`; shift `S = 278`. -/
def m4_E9 : List ET :=
  [(true, 0, m4_T 3, m4_N 1 2), (false, 2, m4_T 2, m4_N 4 2), (false, 0, m4_P, m4_f 9),
    (false, 1, m4_P, m4_f 19)]

/-- Theorem 117, ℓ = 1, ℬ*: `Q·T₃N(3,2) − T₂N(2,2) = −(Q)∞f(5)`; shift `S = 110`. -/
def m4_E10 : List ET :=
  [(true, 1, m4_T 3, m4_N 3 2), (false, 0, m4_T 2, m4_N 2 2), (true, 0, m4_P, m4_f 5)]

/-- Theorem 117, ℓ = 2, 𝒜*: `−T₁N(1,2) + Q³T₄N(4,2) = −(Q)∞f(5)`; shift `S = 110`. -/
def m4_E11 : List ET :=
  [(false, 0, m4_T 1, m4_N 1 2), (true, 3, m4_T 4, m4_N 4 2), (true, 0, m4_P, m4_f 5)]

/-- Theorem 117, ℓ = 2, ℬ*: `−T₁N(3,2) + T₄N(2,2) = (Q)∞(Q·f(23) + Q³f(33))`; shift `S = 782`. -/
def m4_E12 : List ET :=
  [(false, 0, m4_T 1, m4_N 3 2), (true, 0, m4_T 4, m4_N 2 2), (false, 1, m4_P, m4_f 23),
    (false, 3, m4_P, m4_f 33)]

end MockTheta.M4
