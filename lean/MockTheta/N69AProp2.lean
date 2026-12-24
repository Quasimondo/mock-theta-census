module

public import MockTheta.N67AThm
public import MockTheta.N69AProp2R
public import MockTheta.N69AProp2I
import Mathlib.Tactic

/-!
# v17 Proposition 2 under the text's condition, on the whole cut plane

Notation of `MockTheta.N67AThm`: `x = b² ∈ ℂ \ (−∞, 0]`, `t = −2πix`, `β = arg x/2`,
`α = β − δ`, `γ = β + δ`, `Γ: s = r·e^{−iγ}`, `w = i·t·s`, `H = n67_a_H x` (with
`1/Φ_b = n34_e_iPhi x`), `D_N = n43_D t w N`, `P = n33_P x`, `J = n29_FJ δ x`.

* `n69_a_prop2_whole`: **Proposition 2** for every `N` with `(N − ½)|t|cos γ < π cos α`, both
  versions, and the remark that `N|t| ≤ 1` implies the condition.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N69

open scoped Real
open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62 MockTheta.N67

variable {x : ℂ} {δ : ℝ}

/-- **v17 Proposition 2 (the shift identity)** on the whole cut plane, both versions: for
`x ∈ ℂ \ (−∞, 0]`, `|x| ≤ ¼` and an admissible contour angle `δ` with `|α| ≤ 70°`, every `N` with
`(N − ½)|t|cos γ < π cos α` (in particular every `N` with `N|t| ≤ 1`) satisfies
`P·J(1/(2b)) = Σ_{n<N} (−1)ⁿτₙ(t) + (−1)^N·e^{t/8}·∫_Γ H(s)·D_N(w) ds` and
`P·q^{1/2}·J(b + 1/(2b)) = Σ_{n<N} (−1)ⁿτ⁰ₙ(t) + (−1)^N·e^{t/8 − t/2}·q^{−N}·∫_Γ H₀(s)·D_N(w) ds`.

Scope: `x = b²` ranges over the cut plane (this contains the text's `𝕊`), `|x| ≤ ¼`,
`J = n29_FJ δ x`, and `1/Φ_b` in `H` is `n34_e_iPhi` (product formulas for `Im x ≠ 0`, Faddeev's
integral for `x > 0`); the bound `|α| ≤ 70°` (true on `𝕊`) is used only for the remark
`N|t| ≤ 1 ⇒` condition; the condition is the text's, `n69_a_cond`.
[formalises: v17 Proposition 2] -/
theorem n69_a_prop2_whole (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg x / 2|) (hα : |arg x / 2 - δ| ≤ 7 * π / 18) :
    (∀ N : ℕ, N * ‖n62_s_t x‖ ≤ 1 → n69_a_cond x δ N) ∧
    ∀ N : ℕ, n69_a_cond x δ N →
    n33_P x * n29_FJ δ x (1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8) * ∫ r : ℝ, n67_a_H x (r * n62_s_eg x δ) *
          n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ ∧
    n33_P x * QSeries.Modular.qOf (x / 2) * n29_FJ δ x (z9_b x + 1 / (2 * z9_b x)) =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          ∫ r : ℝ, n67_a_H0 x (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  by_cases hi : x.im = 0
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
      have h1 : x.re ≤ 1 / 4 := (re_le_norm x).trans hx4
      rw [hxr, ← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hre]; linarith
    have h : n62_s_adm x δ := ⟨hre, hinv, hx4, hδ, hδ', hα⟩
    refine ⟨fun N hN ↦ n69_a_cond_of hN (n62_s_cos_alpha h) (n62_s_cos_gam_pos h).le,
      fun N hN ↦ ?_⟩
    obtain ⟨e1, e2⟩ := And.intro (n69_a_r_prop2 h hN) (n69_a_r_prop2_zero h hN)
    refine ⟨e1.trans ?_, e2.trans ?_⟩
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      simp only; rw [n67_a_H_eq h]
    · congr 2
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      simp only; rw [n67_a_H0_eq h]
  · have h : n67_a_adm x δ := ⟨hi, hx4, hδ, hδ', hα⟩
    exact ⟨fun N hN ↦ n69_a_cond_of hN (n67_a_cos_alpha h) (n67_a_cos_gam_pos h).le,
      fun N hN ↦ ⟨n69_a_i_prop2 h hN, n69_a_i_prop2_zero h hN⟩⟩

end MockTheta.N69
