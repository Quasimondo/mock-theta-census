module

public import MockTheta.N67AShift
public import MockTheta.N77M9VPsiI
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N67AShift` for contours with `|α| < 90°`

The lemmas of `MockTheta.N67AShift` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_vRadm`, `n77_m9_vIadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of `MockTheta.N77M9W…` (names `n77_m9_vX` for `n77_m9_X`) without the
condition `|x| ≤ ¼`: it is replaced by `Re x < 1` for real `x` and dropped for `Im x ≠ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62 MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N43
  MockTheta.N62 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### The kernel poles -/

lemma n77_m9_vIker_zero (h : n77_m9_vIadm x δ) {y : ℂ} (hy : 1 + cexp (2 * π * y / z9_b x) = 0) :
    ∃ k : ℤ, y = I * z9_b x * (k + 1 / 2) := by
  have hb := n77_m9_vIb_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : cexp (2 * π * y / z9_b x - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right hy, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, ?_⟩
  have : 2 * π * y / z9_b x = π * I * (2 * k + 1) := by linear_combination hk
  field_simp at this
  linear_combination this / 2

/-- On the strip the only kernel poles are the points `−i(n + ½)b`, `r = 0`. -/
lemma n77_m9_vIker_strip (h : n77_m9_vIadm x δ) {l r : ℝ}
    (hy : 1 + cexp (2 * π * n62_s_pt x δ l r / z9_b x) = 0) :
    r = 0 ∧ ∃ k : ℤ, l = -(k + 1 / 2) := by
  obtain ⟨k, hk⟩ := n77_m9_vIker_zero h hy
  have hpos : 0 < (z9_b x * cexp (δ * I)).re := by
    rw [n77_m9_vIre_b_mul h]
    exact mul_pos (norm_pos_iff.2 (n77_m9_vIb_ne h)) (n77_m9_vIcos_gam_pos h)
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im := by rw [hk]
  rw [n77_m9_vRim_pt_mul] at h1
  have e : ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im =
      ((k : ℝ) + 1 / 2) * (z9_b x * cexp (δ * I)).re := by
    rw [show (I * z9_b x * (k + 1 / 2)) * cexp (δ * I) =
      I * (((k : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I))) by push_cast; ring]
    simp [mul_re]
  rw [e] at h1
  have hl : l = -(k + 1 / 2) := by
    have := mul_right_cancel₀ hpos.ne' (show l * _ = -((k : ℝ) + 1 / 2) * _ by linarith)
    linarith
  refine ⟨?_, k, hl⟩
  have h2 : (r : ℂ) * cexp (-(δ * I)) = 0 := by
    have := hk; rw [n62_s_pt, hl] at this; push_cast at this; linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 (Complex.exp_ne_zero _)

/-- `f_u` is holomorphic at every `y` that is neither a pole of `Ψ` nor a kernel pole. -/
lemma n77_m9_vIf_diff (h : n77_m9_vIadm x δ) (u : ℂ) {y : ℂ} (hg : n29_good x y)
    (hk : 1 + cexp (2 * π * y / z9_b x) ≠ 0) : DifferentiableAt ℂ (n67_a_f x u) y := by
  have hP : DifferentiableAt ℂ (fun v ↦ n34_e_iPhi x v) y :=
    (n39_iPhi_diff (n77_m9_vIslit h) hg).comp (f := fun v : ℂ ↦ (x, v)) (x := y) (by fun_prop)
  unfold n67_a_f
  exact ((by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (-(π * I * v ^ 2) + 2 * π * u * v)) y).mul
    hP).div (by fun_prop) hk

/-! ### Lemma E: a Gaussian bound for `f_u` on the strip -/

/-! ### The residues at the kernel poles -/


lemma n77_m9_vIexp_pole (h : n77_m9_vIadm x δ) (n : ℕ) :
    cexp (2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x) = -1 := by
  have hb := n77_m9_vIb_ne h
  have e : 2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x = π * I + (-(n + 1) : ℤ) * (2 * π * I) := by
    rw [n62_s_pt]; push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

theorem n77_m9_vItendsto_res (h : n77_m9_vIadm x δ) (u : ℂ) (n : ℕ)
    (hg : n29_good x (n62_s_pt x δ (n + 1 / 2) 0)) :
    Tendsto (fun y ↦ (y - n62_s_pt x δ (n + 1 / 2) 0) * n67_a_f x u y)
      (𝓝[≠] (n62_s_pt x δ (n + 1 / 2) 0)) (𝓝 (n67_a_res x δ u n)) := by
  set a := n62_s_pt x δ (n + 1 / 2) 0
  have hb := n77_m9_vIb_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set k : ℂ → ℂ := fun y ↦ 1 + cexp (2 * π * y / z9_b x)
  have hd : HasDerivAt k (cexp (2 * π * a / z9_b x) * (2 * π / z9_b x)) a := by
    have : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 * π : ℂ)).div_const (z9_b x)
    exact this.cexp.const_add 1
  rw [n77_m9_vIexp_pole h] at hd
  have hka : k a = 0 := by simp only [k]; rw [n77_m9_vIexp_pole h]; ring
  have hsl := hasDerivAt_iff_tendsto_slope.1 hd
  have hne : (-1 * (2 * π / z9_b x)) ≠ 0 := by simp [hb, hpi]
  have hinv := hsl.inv₀ hne
  have hA : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n34_e_iPhi x y) a :=
    (by fun_prop : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) a).mul
      ((n34_e_continuousAt_iPhi (n77_m9_vIslit h) hg).comp
        (f := fun v : ℂ ↦ (x, v)) (x := a) (by fun_prop))
  have hlim := (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  have hval : cexp (-(π * I * a ^ 2) + 2 * π * u * a) * n34_e_iPhi x a *
      (-1 * (2 * π / z9_b x))⁻¹ = n67_a_res x δ u n := by
    unfold n67_a_res; congr 1; field_simp
  rw [hval] at hlim
  refine hlim.congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [slope_def_field, hka, sub_zero, n67_a_f, k]
  rw [div_eq_mul_inv _ (1 + _), inv_div]; ring

end MockTheta.N77
