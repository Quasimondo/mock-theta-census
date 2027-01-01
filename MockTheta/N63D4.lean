module

public import MockTheta.N63D2
public import MockTheta.N63CThm
import Mathlib.Tactic

/-!
# v255 Corollary 116: the decaying term in the boundary layer `a = c/X`

Notation of `N63D2.lean`: `X` odd, `a = c/X`, `Π = n53_Pi a X`, `E₀ = n63_d_E0 a X`
(`= iPe^{−πia}z^X I(a/b)`), `φ = (1 + √5)/2`.

* `n63_d_rho2_holds`: the estimate `|ρ₂| ≤ C₀/X` (`n63_d_rho2`), from v255 Theorem 284 (2)
  (`n63_c_rho2_abs`);
* `n63_d_c116` (tagged): Corollary 116.
-/

@[expose] public section

open Complex Filter
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.N53

lemma n63_d_rho2_holds : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ n63_d_rho2 C₀ 1 := by
  obtain ⟨C₀, hC₀, h⟩ := n63_c_rho2_abs
  exact ⟨C₀, hC₀, fun X _ hX a h0 h1 ↦ h X (by omega) a h0 h1⟩

/-- For `C > 0` there are `K`, `X₀` with `|‖E₀/Π‖ − φ^{1−2c}| ≤ K/X` for all `0 < c ≤ C` and odd
`X ≥ X₀` (`a = c/X`); hence for fixed `c`, with `m = 2` (the term `2E₀` of the second decomposition
of Theorem 284 (1)) and `m = 1`: `m|E₀| > |Π|` for all large odd `X` if `m·φ^{1−2c} > 1`, and
`m|E₀| < |Π|` if `m·φ^{1−2c} < 1`; `2φ^{1−2c} > 1` exactly when `c < (1 + log_φ 2)/2`, and
`φ^{1−2c} > 1` exactly when `c < ½`.

Scope: `X` odd as in the text, `a = c/X` with real `c`; the uniformity in `0 < c ≤ C` is stronger
than the text's fixed `c`; the thresholds are stated through `m·φ^{1−2c} ≷ 1`, with the explicit
equivalences for `m = 1, 2`; the numerical value `1.2202…` is not formalised.
[formalises: v255 Corollary 116] -/
theorem n63_d_c116 :
    (∀ C : ℝ, 0 < C → ∃ K : ℝ, ∃ X₀ : ℕ, ∀ c : ℝ, 0 < c → c ≤ C → ∀ X : ℕ, Odd X → X₀ ≤ X →
      |‖n63_d_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)| ≤ K / X) ∧
    (∀ c : ℝ, 0 < c → ∀ m : ℝ,
      (1 < m * φ ^ (1 - 2 * c) → ∀ᶠ X : ℕ in atTop, Odd X →
        ‖n53_Pi (c / X) X‖ < m * ‖n63_d_E0 (c / X) X‖) ∧
      (m * φ ^ (1 - 2 * c) < 1 → 0 ≤ m → ∀ᶠ X : ℕ in atTop, Odd X →
        m * ‖n63_d_E0 (c / X) X‖ < ‖n53_Pi (c / X) X‖)) ∧
    (∀ c : ℝ, 1 < 2 * φ ^ (1 - 2 * c) ↔ c < (1 + Real.log 2 / Real.log φ) / 2) ∧
    (∀ c : ℝ, 1 < φ ^ (1 - 2 * c) ↔ c < 1 / 2) := by
  obtain ⟨C₀, hC₀, h⟩ := n63_d_rho2_holds
  have hL : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hφ : 0 < φ := Real.goldenRatio_pos
  refine ⟨fun C hC ↦ n63_d_layer_of hC₀ h hC, fun c hc m ↦ n63_d_cmp_of hC₀ h hc m,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [Real.rpow_def_of_pos hφ]
    have e : (1 < 2 * Real.exp (Real.log φ * (1 - 2 * c))) ↔
        Real.log (1 / 2) < Real.log φ * (1 - 2 * c) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      constructor <;> intro h' <;> linarith
    rw [e, one_div, Real.log_inv, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      ← sub_pos]
    constructor
    · intro h'
      have : Real.log 2 / Real.log φ + 1 - c * 2 > 0 := by
        rw [div_add_one hL.ne', div_sub' hL.ne']
        exact div_pos (by nlinarith) hL
      linarith
    · intro h'
      have h2 : 0 < Real.log 2 / Real.log φ + 1 - c * 2 := by linarith
      rw [div_add_one hL.ne', div_sub' hL.ne'] at h2
      have := (div_pos_iff_of_pos_right hL).1 h2
      nlinarith
  · rw [Real.rpow_def_of_pos hφ, ← Real.exp_zero, Real.exp_lt_exp]
    constructor
    · intro h'; by_contra hc; have hc := not_lt.1 hc; nlinarith
    · intro h'; nlinarith

end MockTheta.N63
