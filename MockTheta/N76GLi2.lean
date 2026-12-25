module

public import MockTheta.N69FP290
public import QSeries.Ball.Dilog
import Mathlib.Tactic

/-!
# The dilogarithm in ball arithmetic: agreement with the census's `Li₂`

`QSeries.Ball.Dilog` encloses the series `Li₂` on balls inside and near the unit disc, the right
side of the inversion formula outside it, and the continuation `li2e` of `Li₂(e^{iw})` across
`(0, 2π)`. Here these are tied to the principal dilogarithm `V189.Li2c` (the integral, analytic
on `ℂ ∖ [1, ∞)`) and to the continuation `N69.n69_f_L` of v227 Lemma P289 (b):

* `n76_gd_Li2c_inv`: the inversion formula `Li₂(z) + Li₂(1/z) = −π²/6 − ½log²(−z)` for
  `z ∉ [0, ∞)`;
* `n76_gd_mem_Li2c_disc`, `n76_gd_mem_Li2c_inv`: `Li2c z` lies in the ball of `li2B` (for
  `‖z‖ ≤ 1`) and of `li2InvB` (for `z ∉ [0, ∞)`, given a ball of `log(−z)`);
* `n76_gd_li2e_eq`: `li2e = n69_f_L`; `n76_gd_Li2c_exp_eq`: `Li2c(e^{iw}) = li2e w` on the strip
  `0 < Re w < 2π`, so `li2eB` encloses the principal `Li₂(e^{iw})` there
  (`n76_gd_mem_Li2c_exp`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N49 MockTheta.N69 QSeries.Ball

lemma n76_gd_Li2_eq (z : ℂ) : V210.Li2 z = QSeries.Analytic.li2 z := rfl

/-- The inversion formula: `Li₂(z) + Li₂(1/z) = −π²/6 − ½log²(−z)` for `z ∉ [0, ∞)`. -/
theorem n76_gd_Li2c_inv {z : ℂ} (hz : -z ∈ slitPlane) :
    Li2c z + Li2c z⁻¹ = -((π : ℂ) ^ 2 / 6) - Complex.log (-z) ^ 2 / 2 := by
  have h0 : -z ≠ 0 := slitPlane_ne_zero hz
  have hw : |(Complex.log (-z)).im| < π := by
    rw [Complex.log_im, abs_lt]
    refine ⟨?_, ?_⟩
    · exact neg_pi_lt_arg _
    · exact lt_of_le_of_ne (arg_le_pi _) (fun h ↦ (mem_slitPlane_iff_arg.1 hz).1 h)
  have h := n49_Li2c_reflect hw
  have e1 : -cexp (Complex.log (-z)) = z := by rw [Complex.exp_log h0]; ring
  have e2 : -cexp (-Complex.log (-z)) = z⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_log h0]
    have hz0 : z ≠ 0 := fun h ↦ h0 (by rw [h, neg_zero])
    field_simp
  rw [e1, e2] at h
  exact h

/-- `Li2c z` on a ball of the closed unit disc (`li2B`). -/
theorem n76_gd_mem_Li2c_disc {z : ℂ} {x y : CBall} (hz : CBall.Mem z x) (hz1 : ‖z‖ ≤ 1)
    {ρ : ℤ} {N : ℕ} (h : li2B x ρ N = some y) : CBall.Mem (Li2c z) y := by
  have hne : z ≠ 1 := by
    unfold li2B at h
    cases hs : serB x ρ N 2 with
    | some y' =>
      have := norm_lt_one_of_serB hz hs
      intro h1; rw [h1, norm_one] at this; exact lt_irrefl _ this
    | none =>
      rw [hs] at h
      exact (mem_li2AbelB hz hz1 h).2
  rw [Li2c_eq_Li2 hz1 hne, n76_gd_Li2_eq]
  exact mem_li2B hz hz1 h

/-- `Li2c z` outside the unit disc by the inversion formula (`li2InvB`), given a ball `lg` of
`log(−z)`. -/
theorem n76_gd_mem_Li2c_inv {z : ℂ} {x lg y : CBall} (hz : CBall.Mem z x)
    (hl : CBall.Mem (Complex.log (-z)) lg) (hzs : -z ∈ slitPlane) {ρ : ℤ} {N : ℕ}
    (h : li2InvB x lg ρ N = some y) : CBall.Mem (Li2c z) y := by
  obtain ⟨hm, hn⟩ := mem_li2InvB hz hl h
  have hne : z⁻¹ ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hn; exact lt_irrefl _ hn
  have hinv := n76_gd_Li2c_inv hzs
  rw [Li2c_eq_Li2 hn.le hne, n76_gd_Li2_eq] at hinv
  have e : Li2c z = -QSeries.Analytic.li2 z⁻¹ - (π : ℂ) ^ 2 / 6 -
      Complex.log (-z) ^ 2 / 2 := by linear_combination hinv
  rw [e]
  exact hm

/-- `li2e` is the continuation `n69_f_L` of v227 Lemma P289 (b). -/
lemma n76_gd_li2e_eq (w : ℂ) : li2e w = n69_f_L w := by
  unfold li2e n69_f_L
  rfl

/-- On the strip `0 < Re w < 2π`, `li2e w` is the principal value `Li2c(e^{iw})`. -/
theorem n76_gd_Li2c_exp_eq {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 2 * π) :
    Li2c (cexp (I * w)) = li2e w := by
  have hs : |w.re - π| < π := by rw [abs_lt]; constructor <;> linarith
  have hz := n69_f_mem_of_strip hs
  rw [n76_gd_li2e_eq, (n69_f_eq1 (Or.inr hs) hz).1, n69_f_A1]

/-- `li2eB` encloses the principal `Li₂(e^{iw})` on the strip `0 < Re w < 2π`. -/
theorem n76_gd_mem_Li2c_exp {w : ℂ} {wB y : CBall} (hw : CBall.Mem w wB) (h0 : 0 < w.re)
    (h1 : w.re < 2 * π) {ρ : ℤ} {N : ℕ} (h : li2eB wB ρ N = some y) :
    CBall.Mem (Li2c (cexp (I * w))) y := by
  rw [n76_gd_Li2c_exp_eq h0 h1]
  exact mem_li2eB hw h

end MockTheta.N76
