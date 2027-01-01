module

public import QSeries.Analytic.RogersRamanujanEval
public import QSeries.Analytic.LaurentEvalPochInfPow
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan identities over a complete normed field

For `‖Q‖ < 1` in a complete normed field `𝕜`:

* `rr_first_prod`: `(Q; Q⁵)_∞(Q⁴; Q⁵)_∞ Σ_j Q^{j²}/(Q; Q)_j = 1`;
* `rr_second_prod`: `(Q²; Q⁵)_∞(Q³; Q⁵)_∞ Σ_j Q^{j²+j}/(Q; Q)_j = 1`.

Both are the formal identities of RogersRamanujan (`first_rogers_ramanujan_hasSum`,
`second_rogers_ramanujan_hasSum`) in `𝕜⸨X⸩`, multiplied by the products and evaluated at `Q`
with `LEv` (`QSeries/Analytic/LaurentEval.lean`).
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities RogersRamanujan

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

lemma laurent_X_pow_tnil {K : Type*} [Field K] {d : ℕ} (hd : d ≠ 0) :
    IsTopologicallyNilpotent ((HahnSeries.single 1 1 : K⸨X⸩) ^ d) :=
  (isTopologicallyNilpotent_of_valuation_le v_single_one_le).pow hd

/-- `Σ_j ρ^{j²+aj}∏_{i<j}(1 − ρ^{i+1})⁻¹ < ∞` for `0 ≤ ρ < 1`. -/
lemma summable_rr_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (a : ℕ) :
    Summable fun j : ℕ ↦ ρ ^ (j ^ 2 + a * j) * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hρ0 _)
    (prod_inv_one_sub_pow_nonneg hρ0 hρ j)) (fun j ↦ ?_) (summable_prod_inv_mul_pow hρ0 hρ)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ.le ?_)
    (prod_inv_one_sub_pow_nonneg hρ0 hρ j)
  nlinarith [Nat.zero_le (a * j)]

/-- The common step: if `P·Σ_j x^{j²+aj}/(x; x)_j = 1` in `𝕜⸨X⸩` and `P` evaluates to `p`, then
`p·Σ_j Q^{j²+aj}/(Q; Q)_j = 1`. -/
lemma rr_prod_eval {Q : 𝕜} (hQ : ‖Q‖ < 1) (a : ℕ) {P : 𝕜⸨X⸩} {p : 𝕜} {BP : ℝ}
    (hP : LEv P Q p BP)
    (h : HasSum (fun j : ℕ ↦ P * ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (j ^ 2 + a * j) *
      (((HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_j)⁻¹)) 1) :
    p * ∑' j : ℕ, Q ^ (j ^ 2 + a * j) / (Q; Q)_j = 1 := by
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hterm : ∀ j : ℕ, LEv (P * ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (j ^ 2 + a * j) *
      (((HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_j)⁻¹)) Q
      (p * (Q ^ (j ^ 2 + a * j) * ((Q; Q)_j)⁻¹))
      (BP * (ρ ^ (j ^ 2 + a * j) * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹)) := fun j ↦
    hP.mul ((LEv.X_pow Q _).mul (LEv.inv_qPochhammer hQ j))
  obtain ⟨hL, -, -⟩ := LEv.hasSum h hterm ((summable_rr_bound hρ0 hQ a).mul_left BP)
  have h1 := hL.unique (LEv.one Q)
  rw [← h1, tsum_mul_left]
  simp only [div_eq_mul_inv]

/-- **The first Rogers–Ramanujan identity** for `‖Q‖ < 1`:
`(Q; Q⁵)_∞(Q⁴; Q⁵)_∞ Σ_j Q^{j²}/(Q; Q)_j = 1`. -/
theorem rr_first_prod {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    (Q; Q ^ 5)_∞ * (Q ^ 4; Q ^ 5)_∞ * ∑' j : ℕ, Q ^ (j ^ 2) / (Q; Q)_j = 1 := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1 with hxdef
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le v_single_one_le
  have h5 : IsTopologicallyNilpotent (x ^ 5) := laurent_X_pow_tnil (by norm_num)
  have h4 : IsTopologicallyNilpotent (x ^ 4) := laurent_X_pow_tnil (by norm_num)
  obtain ⟨B1, e1⟩ := LEv.qPochhammerInf_C_pow (c := (1 : 𝕜)) (by simp) hQ (a := 1) (d := 5)
    le_rfl (by norm_num)
  obtain ⟨B4, e4⟩ := LEv.qPochhammerInf_C_pow (c := (1 : 𝕜)) (by simp) hQ (a := 4) (d := 5)
    (by norm_num) (by norm_num)
  simp only [map_one, one_mul, pow_one] at e1 e4
  have hu1 := (isUnit_qPochhammerInf hx h5).ne_zero
  have hu4 := (isUnit_qPochhammerInf h4 h5).ne_zero
  have h := (first_rogers_ramanujan_hasSum hx).mul_left ((x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞)
  rw [laurent_bInv_eq_inv hu1, laurent_bInv_eq_inv hu4,
    show (x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞ * (((x; x ^ 5)_∞)⁻¹ * ((x ^ 4; x ^ 5)_∞)⁻¹) = 1 by
      field_simp] at h
  have h' : HasSum (fun j : ℕ ↦ (x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞ *
      (x ^ (j ^ 2 + 0 * j) * ((x; x)_j)⁻¹)) 1 := by
    convert h using 2 with j
    rw [zero_mul, add_zero, laurent_bInv_eq_inv (laurent_qPochhammer_ne_zero j)]
  have := rr_prod_eval hQ 0 (e1.mul e4) h'
  simpa using this

/-- **The second Rogers–Ramanujan identity** for `‖Q‖ < 1`:
`(Q²; Q⁵)_∞(Q³; Q⁵)_∞ Σ_j Q^{j²+j}/(Q; Q)_j = 1`. -/
theorem rr_second_prod {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    (Q ^ 2; Q ^ 5)_∞ * (Q ^ 3; Q ^ 5)_∞ * ∑' j : ℕ, Q ^ (j ^ 2 + j) / (Q; Q)_j = 1 := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1 with hxdef
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le v_single_one_le
  have h5 : IsTopologicallyNilpotent (x ^ 5) := laurent_X_pow_tnil (by norm_num)
  have h2 : IsTopologicallyNilpotent (x ^ 2) := laurent_X_pow_tnil (by norm_num)
  have h3 : IsTopologicallyNilpotent (x ^ 3) := laurent_X_pow_tnil (by norm_num)
  obtain ⟨B2, e2⟩ := LEv.qPochhammerInf_C_pow (c := (1 : 𝕜)) (by simp) hQ (a := 2) (d := 5)
    (by norm_num) (by norm_num)
  obtain ⟨B3, e3⟩ := LEv.qPochhammerInf_C_pow (c := (1 : 𝕜)) (by simp) hQ (a := 3) (d := 5)
    (by norm_num) (by norm_num)
  simp only [map_one, one_mul] at e2 e3
  have hu2 := (isUnit_qPochhammerInf h2 h5).ne_zero
  have hu3 := (isUnit_qPochhammerInf h3 h5).ne_zero
  have h := (second_rogers_ramanujan_hasSum hx).mul_left ((x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞)
  rw [laurent_bInv_eq_inv hu2, laurent_bInv_eq_inv hu3,
    show (x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞ *
      (((x ^ 2; x ^ 5)_∞)⁻¹ * ((x ^ 3; x ^ 5)_∞)⁻¹) = 1 by field_simp] at h
  have h' : HasSum (fun j : ℕ ↦ (x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞ *
      (x ^ (j ^ 2 + 1 * j) * ((x; x)_j)⁻¹)) 1 := by
    convert h using 2 with j
    rw [one_mul, laurent_bInv_eq_inv (laurent_qPochhammer_ne_zero j),
      show j ^ 2 + j = j * (j + 1) by ring]
  have := rr_prod_eval hQ 1 (e2.mul e3) h'
  simpa using this

end QSeries.Analytic
