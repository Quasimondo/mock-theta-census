module

public import MockTheta.N66DThm
import Mathlib.Tactic

/-!
# v14 Theorem 1

Notation of `MockTheta.N62SDefs`: `t = −2πix`, `θ = arg t = arg x − 90°`, `δ = 10°`,
`J = n29_FJ (π/18) x`, `ãₖ = n62_s_a k`.

* `n66_thm1`: for every `ε > 0` and `K` there are `C`, `x₀ > 0` with
  `|P·J − Σ_{k<K} ãₖtᵏ| ≤ C|t|ᴷ` (and the `ψ₀*` version) for `0 < |x| ≤ x₀`,
  `|arg x| ≤ 90° − ε`; this contains the sector `−90° + ε ≤ θ ≤ −θ₀ − ε` of the text
  (`θ₀ = 12.44°`). A corollary of `n66_thm2` (v15 Theorem 2 on `Re x > 0`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62

/-- For `|arg x| ≤ 90° − ε` and `0 < |x| ≤ min(1/(200π), sin ε)`, `x ∈ n66_S`. -/
lemma n66_sector_S {ε : ℝ} (hε : 0 < ε) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ ≤ min (1 / (200 * π)) (Real.sin ε / 4)) (harg : |arg x| ≤ π / 2 - ε) :
    x ∈ n66_S := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  have hε2 : ε ≤ π / 2 := by linarith [abs_nonneg (arg x)]
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  have hcos : Real.sin ε ≤ Real.cos (arg x) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (arg x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) harg
  have hre : x.re = ‖x‖ * Real.cos (arg x) := by rw [← Complex.norm_mul_cos_arg]
  have hrepos : 0 < x.re := by rw [hre]; nlinarith
  refine ⟨hx0, hx.trans (min_le_left _ _), hrepos, ?_⟩
  rw [inv_re, Complex.normSq_eq_norm_sq, hre, lt_div_iff₀ (by positivity)]
  have h4 : ‖x‖ ≤ Real.sin ε / 4 := hx.trans (min_le_right _ _)
  nlinarith

/-- **v14 Theorem 1**: for every `ε > 0` and `K ≥ 0` there are `C` and `x₀ > 0` such that
`|P·J(1/(2b)) − Σ_{k<K} aₖtᵏ| ≤ C|t|ᴷ` and `|P·q^{1/2}·J(b + 1/(2b)) − Σ_{k<K} a⁰ₖtᵏ| ≤ C|t|ᴷ`
for all `x` with `0 < |x| ≤ x₀` and `|arg x| ≤ 90° − ε`.

Scope: the sector is `−180° + ε ≤ arg t ≤ −ε`, which contains the text's
`−90° + ε ≤ arg t ≤ −θ₀ − ε`; `δ = 10°`, `J = n29_FJ (π/18) x`, `t₀ = 2π·x₀`. The coefficients
are defined as `aₖ := Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` (`n62_s_a`, `n62_s_a0`; v17 §7 item 6); their
identification with the closed formula of v13 §1 is not formalised. The proof is not the
text's (window and concavity) but v15–v17 (`n66_thm2`); the Corollary is not restated.
[formalises: v14 Theorem 1 (with aₖ := Σ (−1)ⁿ[tᵏ]τₙ)] -/
theorem n66_thm1 {ε : ℝ} (hε : 0 < ε) (K : ℕ) : ∃ C x₀ : ℝ, 0 ≤ C ∧ 0 < x₀ ∧ ∀ x : ℂ,
    x ≠ 0 → ‖x‖ ≤ x₀ → |arg x| ≤ π / 2 - ε →
    ‖n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K ∧
    ‖n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
        ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤ C * ‖n62_s_t x‖ ^ K := by
  obtain ⟨C, hC, h⟩ := n66_thm2 K
  have hpi := Real.pi_pos
  by_cases hε2 : ε < π
  · have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε hε2
    exact ⟨C, min (1 / (200 * π)) (Real.sin ε / 4), hC, lt_min (by positivity) (by positivity),
      fun x hx0 hx harg ↦ h x (n66_sector_S hε hx0 hx harg)⟩
  · refine ⟨0, 1, le_rfl, one_pos, fun x _ _ harg ↦ ?_⟩
    exfalso; linarith [abs_nonneg (arg x)]

end MockTheta.N66
