module

public import QSeries.AppellLerch.HeckeSum
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# Holomorphy of `f_{a,b,c}(x, y, q)` in `x`

For `0 < ‖q‖ < 1`, `a, c ≥ 1`, `b ≥ 0`, `y ≠ 0`, the Hecke-type double sum
`f_{a,b,c}(x, y, q)` (`heckeF`) is holomorphic in `x ∈ ℂ ∖ {0}` (`differentiableAt_heckeF_x`),
by the Weierstrass `M`-test on annuli with the bound
`‖term_{r,s}‖ ≤ ‖q‖^{r(r−1)/2}‖x‖^r·‖q‖^{s(s−1)/2}‖y‖^s` (`norm_heckeTerm_le`); by the symmetry
`f_{a,b,c}(x, y) = f_{c,b,a}(y, x)` it is also holomorphic in `y` (`differentiableAt_heckeF_y`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities

noncomputable section

variable {a b c : ℤ} {x y q : ℂ}

/-- The product bound on the terms of `f_{a,b,c}`. -/
theorem norm_heckeTerm_le (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (p : ℤ × ℤ) :
    ‖heckeTerm a b c x y q p‖ ≤
      ‖q‖ ^ zChoose2 p.1 * ‖x‖ ^ p.1 * (‖q‖ ^ zChoose2 p.2 * ‖y‖ ^ p.2) := by
  obtain ⟨r, s⟩ := p
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  simp only [heckeTerm, norm_mul]
  by_cases hrs : r * s < 0
  · rw [heckeCone_eq_zero_of_mul_neg hrs]; simp only [norm_zero, zero_mul]; positivity
  replace hrs := not_lt.mp hrs
  have hE : zChoose2 r + zChoose2 s ≤ a * zChoose2 r + b * (r * s) + c * zChoose2 s := by
    have := zChoose2_nonneg r; have := zChoose2_nonneg s
    nlinarith [mul_nonneg hb hrs]
  have hq1 : ‖q ^ (a * zChoose2 r + b * (r * s) + c * zChoose2 s)‖ ≤
      ‖q‖ ^ zChoose2 r * ‖q‖ ^ zChoose2 s := by
    rw [norm_zpow, ← zpow_add₀ hqn.ne']
    exact zpow_le_zpow_right_of_le_one₀ hqn hq.le hE
  simp only [heckeC, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  calc ‖heckeCone (r, s)‖ * (‖x‖ ^ r * ‖y‖ ^ s * ‖q‖ ^ (a * zChoose2 r + b * (r * s) +
          c * zChoose2 s))
      ≤ 1 * (‖x‖ ^ r * ‖y‖ ^ s * (‖q‖ ^ zChoose2 r * ‖q‖ ^ zChoose2 s)) := by
        gcongr
        · exact norm_heckeCone_le _
        · rw [← norm_zpow]; exact hq1
    _ = ‖q‖ ^ zChoose2 r * ‖x‖ ^ r * (‖q‖ ^ zChoose2 s * ‖y‖ ^ s) := by ring

/-- `‖x‖^r ≤ ρ₁^r + ρ₂^r` for `0 < ρ₁ ≤ ‖x‖ ≤ ρ₂`. -/
lemma zpow_le_add_zpow {t ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (ht1 : ρ₁ ≤ t) (ht2 : t ≤ ρ₂) (r : ℤ) :
    t ^ r ≤ ρ₁ ^ r + ρ₂ ^ r := by
  have ht : 0 < t := h1.trans_le ht1
  rcases le_or_gt 0 r with hr | hr
  · have := zpow_le_zpow_left₀ hr ht.le ht2
    linarith [zpow_pos h1 r]
  · have : t ^ r ≤ ρ₁ ^ r := by
      have h3 : ρ₁ ^ (-r) ≤ t ^ (-r) := zpow_le_zpow_left₀ (by omega) h1.le ht1
      have e1 : t ^ r = (t ^ (-r))⁻¹ := by rw [zpow_neg, inv_inv]
      have e2 : ρ₁ ^ r = (ρ₁ ^ (-r))⁻¹ := by rw [zpow_neg, inv_inv]
      rw [e1, e2]; exact inv_anti₀ (zpow_pos h1 _) h3
    linarith [zpow_pos (h1.trans_le (ht1.trans ht2)) r]

/-- `f_{a,b,c}` is holomorphic in `x` on `ℂ ∖ {0}`. -/
theorem differentiableAt_heckeF_x (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hy : y ≠ 0) {x₀ : ℂ} (hx₀ : x₀ ≠ 0) :
    DifferentiableAt ℂ (fun x ↦ heckeF a b c x y q) x₀ := by
  set ρ₁ := ‖x₀‖ / 2
  set ρ₂ := 2 * ‖x₀‖
  have hx₀n : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have h1 : 0 < ρ₁ := by positivity
  set U : Set ℂ := {x | ρ₁ < ‖x‖ ∧ ‖x‖ < ρ₂}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hx₀U : x₀ ∈ U := ⟨by simp only [ρ₁]; linarith, by simp only [ρ₂]; linarith⟩
  set g : ℝ → ℤ × ℤ → ℝ := fun t p ↦ ‖q‖ ^ zChoose2 p.1 * t ^ p.1 * (‖q‖ ^ zChoose2 p.2 * ‖y‖ ^ p.2)
  have hgs : ∀ t : ℝ, 0 < t → Summable (g t) := fun t ht ↦ by
    have hu := summable_norm_jTheta_term hq0 hq (show ((t : ℂ)) ≠ 0 by exact_mod_cast ht.ne')
    have hv := summable_norm_jTheta_term hq0 hq hy
    have := summable_mul_of_summable_norm (f := fun n : ℤ ↦ ‖q ^ zChoose2 n * (t : ℂ) ^ n‖)
      (g := fun n : ℤ ↦ ‖q ^ zChoose2 n * y ^ n‖) (by simpa using hu) (by simpa using hv)
    refine this.congr fun p ↦ ?_
    simp only [g, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hd : DifferentiableOn ℂ (fun x ↦ heckeF a b c x y q) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm ((hgs ρ₁ h1).add (hgs ρ₂ (by positivity)))
      (fun p ↦ ?_) hU (fun p x hx ↦ ?_)
    · obtain ⟨r, s⟩ := p
      have hU0 : ∀ x ∈ U, x ≠ 0 := fun x hx h ↦ by
        subst h; simp only [U, Set.mem_ofPred_eq, norm_zero] at hx; linarith [hx.1]
      intro x hx
      refine DifferentiableAt.differentiableWithinAt ?_
      simp only [heckeTerm, heckeC]
      exact (((differentiableAt_const _).mul (differentiableAt_zpow.mpr (Or.inl (hU0 x hx)))).mul
        (differentiableAt_const _)).mul (differentiableAt_const _) |>.const_mul _
    · refine (norm_heckeTerm_le ha hb hc hq0 hq p).trans ?_
      have hle := zpow_le_add_zpow h1 hx.1.le hx.2.le p.1
      simp only [g]
      have hq1 : 0 ≤ ‖q‖ ^ zChoose2 p.1 := by positivity
      have hq2 : 0 ≤ ‖q‖ ^ zChoose2 p.2 * ‖y‖ ^ p.2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hle hq1]
  exact hd.differentiableAt (hU.mem_nhds hx₀U)

/-- `f_{a,b,c}` is holomorphic in `y` on `ℂ ∖ {0}`. -/
theorem differentiableAt_heckeF_y (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hx : x ≠ 0) {y₀ : ℂ} (hy₀ : y₀ ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ heckeF a b c x y q) y₀ := by
  simp only [heckeF_swap a b c x]
  exact differentiableAt_heckeF_x hc hb ha hq0 hq hx hy₀

end

end QSeries.AppellLerch
