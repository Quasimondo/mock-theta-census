module

public import MockTheta.N77AL2T342
import Mathlib.Tactic

/-!
# Theorem 344 (i) of v293 and the `q = −Q^{1/2}` form of Theorem 342

Notation of v293 §0 and of `MockTheta.N77AL2Ser`: `L` (`n77_al2_L`), `G`, `H`, `A`, `B`, and the
kernel series `C_{w̃}(a₁) = C[ρ(w̃)](a₁)` of Theorem 38 of v56 (`N27.n27_Cof`, `N27.n27_rho`).

* `n77_al2_theorem344_i`: **Theorem 344 (i)**, `C_{−1}(1) = P^{1/4}·L(−P)/(P²; P²)_∞`;
* `n77_al2_theorem344_iii_rhs`: the second equality of Theorem 344 (iii),
  `½[H(h²)A(−h) + G(h²)B(−h)] = L(−h)` for `|h| < 1` (Theorem 342 at `q = −h`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 MockTheta.N73 QSeries.Analytic

/-- **Theorem 344 (i)** (v293): `C_{−1}(1) = P^{1/4}·L(−P)/(P²; P²)_∞`, `L` the left side of
Theorem 342.

Scope: the statement of the text for every `x ≠ 0`, with
`C_{−1}(1) = N27.n27_Cof x (n27_rho x (−1)) 1` (`w̃ = e^{2πic₀/x} = −1` at `c₀ = −x/2`) and
`P^{1/4} = N27.n27_Pp x (1/4)`.
[formalises: v293 Theorem 344 (i)] -/
theorem n77_al2_theorem344_i {x : ℂ} (hx0 : x ≠ 0) :
    n27_Cof x (n27_rho x (-1)) 1 =
      n27_Pp x (1 / 4) * n77_al2_L (-n27_P x) / (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
  rw [n27_Cof, n77_al2_L, mul_div_assoc, ← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hP : ∀ n : ℕ, n27_P x ^ n = cexp (n * (π * I / x)) := fun n ↦ by
    rw [n27_P, ← Complex.exp_nat_mul]
  have e1 : (-n27_P x) ^ 2 = n27_P x ^ 2 := neg_sq _
  have e2 : (-n27_P x) ^ (2 * k ^ 2 + 2 * k) = n27_P x ^ (2 * k ^ 2 + 2 * k) :=
    Even.neg_pow ⟨k ^ 2 + k, by ring⟩ _
  have e3 : (-n27_P x) ^ (2 * k + 1) = -n27_P x ^ (2 * k + 1) := Odd.neg_pow ⟨k, rfl⟩ _
  have e4 : n27_P x ^ (k ^ 2 + 3 * k + 1) * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * 1 * (k + 1 / 2) / x)) =
      n27_Pp x (1 / 4) * n27_P x ^ (2 * k ^ 2 + 2 * k) := by
    rw [hP, hP]
    simp only [n27_Pp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have e5 : (-1 : ℂ) ^ k * ((-1) ^ (k + 1) * -1) = 1 := by
    rw [pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
  rw [e1, e2, e3, n27_rho]
  calc (-1) ^ k * ((-1) ^ (k + 1) * -1 * n27_P x ^ (k ^ 2 + 3 * k + 1) /
        ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k *
          (1 - -1 * n27_P x ^ (2 * k + 1)))) *
        n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * 1 * (k + 1 / 2) / x))
      = ((-1 : ℂ) ^ k * ((-1) ^ (k + 1) * -1)) * (n27_P x ^ (k ^ 2 + 3 * k + 1) *
          n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * 1 * (k + 1 / 2) / x))) /
          ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k *
            (1 + n27_P x ^ (2 * k + 1))) := by ring
    _ = _ := by rw [e5, e4]; simp only [div_eq_mul_inv, mul_inv, sub_neg_eq_add]; ring

/-- The second equality of Theorem 344 (iii) (v293): for `|h| < 1` (`h = Q^{1/2}`),
`½·[H(h²)·A(−h) + G(h²)·B(−h)] = L(−h)`; it is Theorem 342 at `q = −h`. -/
theorem n77_al2_theorem344_iii_rhs (h : ℂ) (hh : ‖h‖ < 1) :
    (n77_al2_H (h ^ 2) * n73a_falseA (-h) + n77_al2_G (h ^ 2) * n73a_falseB (-h)) / 2 =
      n77_al2_L (-h) := by
  rw [n77_al2_theorem342 (-h) (by rwa [norm_neg]), neg_sq]

end MockTheta.N77
