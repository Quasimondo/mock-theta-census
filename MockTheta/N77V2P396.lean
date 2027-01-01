module

public import MockTheta.N77V2Rot
public import MockTheta.N16P306
public import QSeries.AppellLerch.MordellIntLimit
public import QSeries.Analytic.GaussEvenMoment
import Mathlib.Tactic

/-!
# v283 Lemma P396 (1): the Mordell integrals `B_j` and their continuation to the cut plane

`B₀(t) = (60t/π)^{1/2}L(1/5, 10t)`, `B₁(t) = (60t/π)^{1/2}L(2/5, 10t)` (`n77_v2_B`, with
`N16.n16_L`), `K_j` as in `MockTheta.N77V2K`, and the rotated integral
`B̃_j(t) = (3/(5π|t|))^{1/2}∫₀^∞ e^{−3u²/(20|t|)}K_j(ue^{iθ/2}) du`, `θ = arg t` (`n77_v2_Bc`).

* `n77_v2_B_gauss`: `B_j(t) = (3/(5πt))^{1/2}∫₀^∞ e^{−3v²/(20t)}K_j(v) dv` for `Re t > 0` (from
  `QSeries.AppellLerch.mul_mordellInt_eq`);
* `n77_v2_Bc_eq_G`: `B̃_j(t) = (3/(5π))^{1/2}t^{−1/2}G_{θ/2}(t)`;
* `n77_v2_Bc_eq_B`: `B̃_j = B_j` on `Re t > 0`;
* `n77_v2_Bc_diffOn`: `B̃_j` is holomorphic on `ℂ ∖ (−∞, 0]` (near `t₀` it equals
  `(3/(5π))^{1/2}t^{−1/2}G_{θ₀/2}(t)` by `n77_v2_rot`);
* `n77_v2_p396_one`: **Lemma P396 (1)**.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.AppellLerch
  MockTheta.N16
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### Definitions -/

/-- `r₀ = 1/5`, `r₁ = 2/5`. -/
def n77_v2_r (j : Fin 2) : ℝ := if j = 0 then 1 / 5 else 2 / 5

/-- The Mordell integrals `B₀(t) = (60t/π)^{1/2}L(1/5, 10t)`, `B₁(t) = (60t/π)^{1/2}L(2/5, 10t)`
(defined by the integral of v24 Theorem 17 for `Re t > 0`). -/
def n77_v2_B (j : Fin 2) (t : ℂ) : ℂ := (60 * t / π) ^ (1 / 2 : ℂ) * n16_L (n77_v2_r j) (10 * t)

/-- The rotated integral `B̃_j(t) = (3/(5π|t|))^{1/2}∫₀^∞ e^{−3u²/(20|t|)}K_j(ue^{iθ/2}) du`,
`θ = arg t`: the continuation of `B_j` to the cut plane. -/
def n77_v2_Bc (j : Fin 2) (t : ℂ) : ℂ :=
  ((√(3 / (5 * π * ‖t‖)) : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ),
    cexp (-(3 * (u : ℂ) ^ 2 / (20 * ‖t‖))) * n77_v2_K j (u * cexp ((arg t / 2 : ℝ) * I))

/-! ### Polar forms -/

lemma n77_v2_exp_half_sq (t : ℂ) : cexp ((arg t / 2 : ℝ) * I) ^ 2 = cexp (arg t * I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n77_v2_pref_eq {t : ℂ} (ht : t ≠ 0) :
    ((√(3 / (5 * π * ‖t‖)) : ℝ) : ℂ) =
      ((√(3 / (5 * π)) : ℝ) : ℂ) * t ^ (-(1 / 2) : ℂ) * cexp ((arg t / 2 : ℝ) * I) := by
  have hn := norm_pos_iff.2 ht
  have he : cexp (-(↑(arg t) / 2 * I)) * cexp (↑(arg t / 2) * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  rw [cpow_neg_half_eq_polar ht, show 3 / (5 * π * ‖t‖) = 3 / (5 * π) / ‖t‖ by ring,
    Real.sqrt_div' _ hn.le, ofReal_div]
  linear_combination (-(((√(3 / (5 * π)) : ℝ) : ℂ) * (((√‖t‖ : ℝ) : ℂ))⁻¹)) * he

/-- `B̃_j(t) = (3/(5π))^{1/2}t^{−1/2}G_{θ/2}(t)`. -/
theorem n77_v2_Bc_eq_G (j : Fin 2) {t : ℂ} (ht : t ≠ 0) :
    n77_v2_Bc j t = ((√(3 / (5 * π)) : ℝ) : ℂ) * t ^ (-(1 / 2) : ℂ) * n77_v2_G j (arg t / 2) t := by
  have hn := norm_pos_iff.2 ht
  have hn' : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht' : (‖t‖ : ℂ) * cexp (arg t * I) = t := norm_mul_exp_arg_mul_I t
  unfold n77_v2_Bc n77_v2_G n77_v2_f
  rw [n77_v2_pref_eq ht, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only
  have hpt : 3 * ((r : ℂ) * cexp ((arg t / 2 : ℝ) * I)) ^ 2 / (20 * t) =
      3 * (r : ℂ) ^ 2 / (20 * ‖t‖) := by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) ht) (mul_ne_zero (by norm_num) hn'), mul_pow,
      n77_v2_exp_half_sq]
    conv_rhs => rw [← ht']
    ring
  rw [hpt]
  ring

/-- `(60t/π)^{1/2}/(10t) = (3/(5πt))^{1/2}` for `t` in the cut plane. -/
lemma n77_v2_pref_B {t : ℂ} (ht : t ∈ slitPlane) :
    (60 * t / π) ^ (1 / 2 : ℂ) * (10 * t)⁻¹ = (3 / (5 * π * t)) ^ (1 / 2 : ℂ) := by
  obtain ⟨hpi, h0⟩ := mem_slitPlane_iff_arg.1 ht
  have hn := norm_pos_iff.2 h0
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have e1 : 60 * t / π = ((60 / π : ℝ) : ℂ) * t := by push_cast; ring
  have e2 : 3 / (5 * π * t) = ((3 / (5 * π) : ℝ) : ℂ) * t⁻¹ := by push_cast; field_simp
  have h1 : ((60 / π : ℝ) : ℂ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast (by positivity :
    (60 / π : ℝ) ≠ 0)) h0
  have h2 : ((3 / (5 * π) : ℝ) : ℂ) * t⁻¹ ≠ 0 := mul_ne_zero (by exact_mod_cast (by positivity :
    (3 / (5 * π) : ℝ) ≠ 0)) (inv_ne_zero h0)
  rw [e1, e2, cpow_half_eq_polar h1, cpow_half_eq_polar h2, arg_real_mul _ (by positivity),
    arg_real_mul _ (by positivity), arg_inv, ite_eq_right_of_eq_false _ _ (eq_false hpi),
    norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have ht' : t = (‖t‖ : ℂ) * cexp (arg t * I) := (norm_mul_exp_arg_mul_I t).symm
  set θ := arg t
  set s := ‖t‖
  have hs : √(60 / π * s) / (10 * s) = √(3 / (5 * π) * s⁻¹) := by
    rw [show 10 * s = √((10 * s) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
      ← Real.sqrt_div' _ (sq_nonneg _)]
    congr 1
    field_simp
    ring
  have hE2 : cexp (θ * I) = cexp (θ / 2 * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hEi : cexp (((-θ : ℝ) : ℂ) / 2 * I) = (cexp (θ / 2 * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hE0 : cexp (θ / 2 * I) ≠ 0 := Complex.exp_ne_zero _
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hEi, ← hs]
  nth_rewrite 1 [ht']
  rw [hE2]
  push_cast
  field_simp

/-! ### The Gaussian form on `Re t > 0` -/

lemma n77_v2_kernel_eq (j : Fin 2) (y : ℝ) :
    (mordellKerR (3 * (n77_v2_r j - 1 / 2)) y : ℂ) = n77_v2_K j y := by
  rw [← mordellKer_ofReal, mordellKer, n77_v2_K]
  congr 2
  rw [← cosh_neg]
  congr 1
  fin_cases j <;> simp [n77_v2_r, n77_v2_c] <;> ring

/-- **Gaussian form**: `B_j(t) = (3/(5πt))^{1/2}∫₀^∞ e^{−3v²/(20t)}K_j(v) dv` for `Re t > 0`. -/
theorem n77_v2_B_gauss (j : Fin 2) {t : ℂ} (ht : 0 < t.re) :
    n77_v2_B j t = (3 / (5 * π * t)) ^ (1 / 2 : ℂ) *
      ∫ v in Ioi (0 : ℝ), cexp (-(3 * (v : ℂ) ^ 2 / (20 * t))) * n77_v2_K j v := by
  have ha : |3 * (n77_v2_r j - 1 / 2)| ≤ 1 := by
    fin_cases j <;> simp [n77_v2_r] <;> norm_num [abs_of_neg]
  have h10 : 0 < (10 * t).re := by simp; linarith
  have h0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have hm := mul_mordellInt_eq ha h10
  have hL : n16_L (n77_v2_r j) (10 * t) = (10 * t)⁻¹ *
      ∫ v in Ioi (0 : ℝ), cexp (-(3 * (v : ℂ) ^ 2 / (20 * t))) * n77_v2_K j v := by
    rw [n16_L, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (by norm_num) h0), hm]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only
    rw [n77_v2_kernel_eq, show (2 : ℂ) * (10 * t) = 20 * t by ring]
  rw [n77_v2_B, hL, ← mul_assoc, n77_v2_pref_B (Or.inl ht)]

/-- `(3/(5πt))^{1/2} = (3/(5π))^{1/2}t^{−1/2}` on the cut plane. -/
lemma n77_v2_cpow_three {t : ℂ} (ht : t ∈ slitPlane) :
    (3 / (5 * π * t)) ^ (1 / 2 : ℂ) = ((√(3 / (5 * π)) : ℝ) : ℂ) * t ^ (-(1 / 2) : ℂ) := by
  obtain ⟨hpi, h0⟩ := mem_slitPlane_iff_arg.1 ht
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have e2 : 3 / (5 * π * t) = ((3 / (5 * π) : ℝ) : ℂ) * t⁻¹ := by push_cast; field_simp
  have h2 : ((3 / (5 * π) : ℝ) : ℂ) * t⁻¹ ≠ 0 := mul_ne_zero (by exact_mod_cast (by positivity :
    (3 / (5 * π) : ℝ) ≠ 0)) (inv_ne_zero h0)
  rw [e2, cpow_half_eq_polar h2, arg_real_mul _ (by positivity), arg_inv,
    ite_eq_right_of_eq_false _ _ (eq_false hpi), norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), cpow_neg_half_eq_polar h0,
    Real.sqrt_mul (by positivity), Real.sqrt_inv,
    show (((-arg t : ℝ) : ℂ) / 2 * I) = -(↑(arg t) / 2 * I) by push_cast; ring]
  push_cast
  ring

/-- `B̃_j = B_j` on `Re t > 0`. -/
theorem n77_v2_Bc_eq_B (j : Fin 2) {t : ℂ} (ht : 0 < t.re) : n77_v2_Bc j t = n77_v2_B j t := by
  have h0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  have harg : |arg t| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ht)
  have hG0 : n77_v2_G j 0 t =
      ∫ v in Ioi (0 : ℝ), cexp (-(3 * (v : ℂ) ^ 2 / (20 * t))) * n77_v2_K j v := by
    unfold n77_v2_G n77_v2_f; simp
  have hc : ∀ x : ℝ, |x| < π / 2 → 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h2 : |arg t / 2| < π / 2 := by rw [abs_div, abs_two]; linarith [Real.pi_pos]
  have h3 : |0 + arg t / 2 - arg t| < π / 2 := by
    rw [show (0 : ℝ) + arg t / 2 - arg t = -(arg t / 2) by ring, abs_neg]; exact h2
  have h1 : |2 * (0 : ℝ) - arg t| < π / 2 := by rw [mul_zero, zero_sub, abs_neg]; exact harg
  have hrot := (n77_v2_rot j h0 (φ₁ := 0) (φ₂ := arg t / 2)
    (by simp only [abs_zero]; positivity) h2
    (hc _ h1) (hc _ h3)
    (by rw [show 2 * (arg t / 2) - arg t = 0 by ring, Real.cos_zero]; norm_num)).2.2
  rw [n77_v2_B_gauss j ht, ← hG0, hrot, n77_v2_Bc_eq_G j h0, n77_v2_cpow_three (Or.inl ht)]

/-- `B̃_j` is holomorphic on the cut plane `ℂ ∖ (−∞, 0]`. -/
theorem n77_v2_Bc_diffOn (j : Fin 2) : DifferentiableOn ℂ (n77_v2_Bc j) slitPlane := by
  intro t₀ ht₀
  obtain ⟨hpi, h0⟩ := mem_slitPlane_iff_arg.1 ht₀
  have hlt : ∀ x : ℂ, x ∈ slitPlane → |arg x| < π := fun x hx ↦
    abs_lt.2 ⟨neg_pi_lt_arg x, lt_of_le_of_ne (arg_le_pi x) (mem_slitPlane_iff_arg.1 hx).1⟩
  have hc : ∀ x : ℝ, |x| < π / 2 → 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  set θ₀ := arg t₀
  have hφ₀ : |θ₀ / 2| < π / 2 := by
    rw [abs_div, abs_two]; linarith [hlt t₀ ht₀]
  set H : ℂ → ℂ := fun t ↦ ((√(3 / (5 * π)) : ℝ) : ℂ) * t ^ (-(1 / 2) : ℂ) * n77_v2_G j (θ₀ / 2) t
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ slitPlane ∧ |arg t - θ₀| < π / 2 := by
    refine (isOpen_slitPlane.eventually_mem ht₀).and ?_
    have := (continuousAt_arg ht₀).eventually (Metric.ball_mem_nhds θ₀ (by positivity :
      (0 : ℝ) < π / 2))
    exact this.mono fun t ht ↦ by simpa [Real.dist_eq] using ht
  have hEq : n77_v2_Bc j =ᶠ[𝓝 t₀] H := hev.mono fun t ⟨hs, hd⟩ ↦ by
    have ht0 := (mem_slitPlane_iff_arg.1 hs).2
    have hrot := (n77_v2_rot j ht0 (φ₁ := arg t / 2) (φ₂ := θ₀ / 2)
      (by rw [abs_div, abs_two]; linarith [hlt t hs]) hφ₀
      (by rw [show 2 * (arg t / 2) - arg t = 0 by ring, Real.cos_zero]; norm_num)
      (hc _ (by
        rw [show arg t / 2 + θ₀ / 2 - arg t = -((arg t - θ₀) / 2) by ring, abs_neg, abs_div,
          abs_two]; linarith [abs_nonneg (arg t - θ₀)]))
      (hc _ (by rw [show 2 * (θ₀ / 2) - arg t = -(arg t - θ₀) by ring, abs_neg]; exact hd))).2.2
    simp only [H]
    rw [n77_v2_Bc_eq_G j ht0, hrot]
  have hV : t₀ ∈ n77_v2_V (θ₀ / 2) := by
    refine ⟨h0, ?_⟩
    rw [show cexp ((θ₀ / 2 : ℝ) * I) ^ 2 = cexp ((θ₀ : ℝ) * I) by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, n77_v2_re_exp_div, sub_self,
      Real.cos_zero]
    exact div_pos one_pos (norm_pos_iff.2 h0)
  have hH : DifferentiableAt ℂ H t₀ :=
    ((differentiableAt_const _).mul (differentiableAt_id.cpow_const ht₀)).mul
      ((n77_v2_G_diffOn j hφ₀).differentiableAt ((n77_v2_V_open _).mem_nhds hV))
  exact (hH.congr_of_eventuallyEq hEq).differentiableWithinAt

/-- **v283 Lemma P396 (1)**: for `j ∈ {0, 1}` and `Re t > 0`,
`B_j(t) = (3/(5πt))^{1/2}∫₀^∞ e^{−3v²/(20t)}K_j(v) dv`; the rotated integral
`B̃_j(t) = (3/(5π|t|))^{1/2}∫₀^∞ e^{−3u²/(20|t|)}K_j(e^{iθ/2}u) du` (`θ = arg t`) is holomorphic on
`ℂ ∖ (−∞, 0]` and equals `B_j` on `Re t > 0`.

Scope: `B_j(t) = (60t/π)^{1/2}L(r_j, 10t)` (`n77_v2_B`, the Lebesgue integral `N16.n16_L`),
`B̃_j = n77_v2_Bc`; the Gaussian form is proved for all `Re t > 0` (the text: real `t > 0`).
[formalises: v283 Lemma P396 (1)] -/
theorem n77_v2_p396_one (j : Fin 2) :
    (∀ t : ℂ, 0 < t.re → n77_v2_B j t = (3 / (5 * π * t)) ^ (1 / 2 : ℂ) *
      ∫ v in Ioi (0 : ℝ), cexp (-(3 * (v : ℂ) ^ 2 / (20 * t))) * n77_v2_K j v) ∧
    DifferentiableOn ℂ (n77_v2_Bc j) slitPlane ∧
    ∀ t : ℂ, 0 < t.re → n77_v2_Bc j t = n77_v2_B j t :=
  ⟨fun _ ht ↦ n77_v2_B_gauss j ht, n77_v2_Bc_diffOn j, fun _ ht ↦ n77_v2_Bc_eq_B j ht⟩

end MockTheta.N77
