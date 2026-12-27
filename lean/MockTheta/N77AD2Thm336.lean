module

public import MockTheta.N77AD2Thm335
public import MockTheta.N77AD1Thm336
import Mathlib.Tactic

/-!
# v288 Theorem 336 without hypotheses

With BFR Theorem 4.2 `(4.6)` proved (`n77_ad2_bfr46`), the hypotheses of `n77_ad1_thm336_one`,
`n77_ad1_thm336_two`, `n77_ad1_thm336` are dropped, and the convergence of every series in
`H⋆(x; q)` on both sides of the unit circle is added (inside: `H`, `O₂` and the `g₃,₃(−x⁻¹; q)`
series; outside: the same three series at `1/q`). These theorems supersede those three.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic QSeries.Analytic.RogersFineZero

/-- For `|x| = 1`, `x ≠ −1`, `0 < |q| < 1`, the series `g₃,₃(−x⁻¹; q) = Σ (q/w)ⁿ/(w; q)_{n+1}`,
`w = −x⁻¹`, converges absolutely. -/
lemma n77_ad2_g33_summable_in {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : ‖x‖ = 1)
    (hxm : x ≠ -1) :
    Summable (fun n : ℕ ↦ ‖(q / -x⁻¹) ^ n / (-x⁻¹; q)_(n + 1)‖) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx1
  have hxi1 : ‖x⁻¹‖ = 1 := by rw [norm_inv, hx1, inv_one]
  have hxim : x⁻¹ ≠ -1 := fun h ↦ hxm (by rw [← inv_inv x, h, inv_neg, inv_one])
  have hne := n77_ad1_unit_neg_ne hq0 hq hxi1 hxim
  have hp : ∀ n, (-x⁻¹; q)_n ≠ 0 := n77_ac2_poch_ne hne
  obtain ⟨C, hC⟩ := inv_bdd hq hp
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left C)
  rw [div_eq_mul_inv, norm_mul, norm_pow, norm_div, norm_neg, hxi1, div_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

/-- **v288 Theorem 336 (1)**: for `|x| = 1`, `x ≠ ±1`, `0 < |q| < 1`: every series in `H⋆(x; q)`
converges absolutely inside (`H`, `O₂`, `g₃,₃(−x⁻¹; q)`) and outside (the same at `1/q`, the
`H`, `O₂` terms in the form of `n77_ad1_Ht`, `n77_ad1_Ot` at `q⁻¹`); `H⋆(x; q) = H(x; q)`; and
`H⋆(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q)`.
Scope: as in the text; BFR Theorem 4.2 `(4.6)` is proved (`n77_ad2_bfr46`).
[formalises: v288 Theorem 336 (1)] -/
theorem n77_ad2_thm336_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx1 : ‖x‖ = 1)
    (hxp : x ≠ 1) (hxm : x ≠ -1) :
    (Summable (fun n ↦ ‖n77_ad1_Ht x q n‖) ∧ Summable (fun n ↦ ‖n77_ad1_Ot x q n‖) ∧
      Summable (fun n : ℕ ↦ ‖(q / -x⁻¹) ^ n / (-x⁻¹; q)_(n + 1)‖)) ∧
    (Summable (fun n ↦ ‖n77_ad1_Ht x q⁻¹ n‖) ∧ Summable (fun n ↦ ‖n77_ad1_Ot x q⁻¹ n‖) ∧
      Summable (fun n ↦ ‖n77_ac2_g33it (-x) q n‖)) ∧
    n77_ad1_Hstar x q = n77_ad1_H x q ∧
    HasSum (n77_ac2_g33it (-x) q) (n77_ac1_g33 (-x⁻¹) q⁻¹) ∧
    n77_ad1_Hstar x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx1
  have hx := n77_ad1_unit_notin hq0 hq hx1 hxp
  obtain ⟨a, b, c⟩ := n77_ad1_thm336_one hq0 hq hx1 hxp hxm
  obtain ⟨i1, i2, -, -, -⟩ := n77_ad1_conv_in hq0 hq hx0 hx
  obtain ⟨o1, o2, -, -, -⟩ := n77_ad1_conv_out hq0 hq hx0 hx
  exact ⟨⟨i1.norm, i2.norm, n77_ad2_g33_summable_in hq0 hq hx1 hxm⟩,
    ⟨o1.norm, o2.norm, b.summable.norm⟩, a, b, c (n77_ad2_bfr46 hq0 hq hx0 hx)⟩

/-- **v288 Theorem 336 (2)**: for `0 < |q| < 1` and `ω² + ω + 1 = 0`: `𝒞₁⋆(q) = 𝒞₁(q)`,
`𝒞₂⋆(q) = 𝒞₂(q)`, `𝒞₁⋆(1/q) = 1/2 + (3/2)F(q)`, `𝒞₂⋆(1/q) = 3/2 − (3/2)F(q)`.
Scope: `ω` is any root of `ω² + ω + 1 = 0` (for `ω = e^{2πi/3}` the factor `ω − ω²` in
`n77_ad1_C1star` is the text's `i√3`); the right-hand sides are the false-theta formulas, which
Lemma P409 (3) calls `𝒞ⱼ^cont` by definition.
[formalises: v288 Theorem 336 (2)] -/
theorem n77_ad2_thm336_two {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_C1star ω q = n77_ad1_C1 q ∧ n77_ad1_C2star ω q = n77_ad1_C2 q ∧
      n77_ad1_C1star ω q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q ∧
      n77_ad1_C2star ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_ad2_bfr46_omega hq0 hq hω
  obtain ⟨a, b, c, d⟩ := n77_ad1_thm336_two hq0 hq hω
  exact ⟨a, b, c h3 h4, d h1 h2⟩

/-- **v288 Theorem 336** (whole): parts (1) and (2) without hypotheses.
Scope: `0 < |q| < 1`; see `n77_ad2_thm336_one`, `n77_ad2_thm336_two`.
[formalises: v288 Theorem 336] -/
theorem n77_ad2_thm336 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 → x ≠ -1 →
      Summable (fun n : ℕ ↦ ‖(q / -x⁻¹) ^ n / (-x⁻¹; q)_(n + 1)‖) ∧
      Summable (fun n ↦ ‖n77_ac2_g33it (-x) q n‖) ∧
      n77_ad1_Hstar x q = n77_ad1_H x q ∧
      n77_ad1_Hstar x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q) ∧
    ∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 →
      n77_ad1_C1star ω q = n77_ad1_C1 q ∧ n77_ad1_C2star ω q = n77_ad1_C2 q ∧
      n77_ad1_C1star ω q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q ∧
      n77_ad1_C2star ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q := by
  refine ⟨fun x hx1 hxp hxm ↦ ?_, fun ω hω ↦ n77_ad2_thm336_two hq0 hq hω⟩
  obtain ⟨⟨-, -, a⟩, ⟨-, -, b⟩, c, -, d⟩ := n77_ad2_thm336_one hq0 hq hx1 hxp hxm
  exact ⟨a, b, c, d⟩

end MockTheta.N77
