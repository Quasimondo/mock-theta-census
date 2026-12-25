module

public import MockTheta.N62GBound
import Mathlib.Tactic

/-!
# v19 §5: moving the state integral onto `Γ` at complex `x`, `Im x > 0`

For `x ≠ 0` with `Im x > 0`, `5·Im x ≤ Re x`, `|x| ≤ ¼`, `|arg x| ≤ 60°`, `b = √x`, `a ∈ ℂ` and
`F = n54_s_F x (a/b)` the integrand of `I(a/b)` in the variable `w = 2πby`:

* `n62_g_F_diff`: `F` is holomorphic at every `w` with `Im w > −π`;
* `n62_g_line`: `I(u) = (1/(2πb))·∫_ℝ F(s) ds` (any `u`; `δ` moved to `arg b` as in
  `n54_s_shift`);
* `n62_g_contour`: **moving the contour** (v19 §5, last paragraph): `I(a/b) = (1/(2πb))∫_Γ F`,
  given the integrability of `F` along `Γ₃ = ℝ₊` (which is part of `ℝ`, so nothing moves on the
  right). The left half `−ℝ₊` of the real line is rotated about `0` to the direction of
  `Q = iπ + 2πd ∈ Γ₁`, the ray from `Q` is rotated to the direction `d` of `Γ₁`, and the triangle
  `0, iπ, Q` closes in a disc inside `{Im w > −π}`; the sector bounds are `n62_g_F_cone`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.N49 MockTheta.N51 MockTheta.N54 QSeries.Analytic

/-- `F` is holomorphic at every `w` with `Im w > −π` (`x` in the cut plane, `Re x > 0`). -/
lemma n62_g_F_diff {x : ℂ} (hx : 0 < x.re) (u : ℂ) {w : ℂ} (hw : -π < w.im) :
    DifferentiableAt ℂ (n54_s_F x u) w := by
  have hslit : x ∈ slitPlane := Or.inl hx
  have hP : DifferentiableAt ℂ (fun w : ℂ ↦ n34_e_iPhi x (w / (2 * π * z9_b x))) w :=
    (n39_iPhi_diff hslit (n62_g_good hx hw)).comp w
      (f := fun w : ℂ ↦ (x, w / (2 * π * z9_b x))) (by fun_prop)
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) +
    2 * π * u * (w / (2 * π * z9_b x)))) w).mul hP

/-- **The state integral as a line integral in `w`** (`Im x > 0`):
`I(u) = (1/(2πb))·∫_ℝ F(s) ds`, `F = n54_s_F x u`. -/
theorem n62_g_line {x : ℂ} (hxi : 0 < x.im) (hcone : ‖x‖ ≤ 2 * x.re)
    (u : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    n29_FI δ x u = 1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x u s := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := n49_re_pos hx0 hcone
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbe' : z9_b x * cexp (-(arg (z9_b x) * I)) = ‖z9_b x‖ := by
    have h := norm_mul_exp_arg_mul_I (z9_b x)
    have : z9_b x * cexp (-(arg (z9_b x) * I)) =
        ‖z9_b x‖ * (cexp (arg (z9_b x) * I) * cexp (-(arg (z9_b x) * I))) := by
      rw [← mul_assoc, h]
    rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set b := z9_b x with hbdef
  have hb0 : b ≠ 0 := z9_b_ne_zero hxi
  set β := arg b with hβdef
  have hβx : β = arg x / 2 := n54_s_arg_b hx0
  have hβ0 : 0 < β := (z9_arg_b hxi).1
  have hargx : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hxr)
  have hβ' : β < π / 2 - |β| := by
    rw [abs_of_pos hβ0, hβx]; rw [abs_lt] at hargx; linarith
  set e : ℂ := cexp (-(β * I)) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set ρ := ‖b‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb0
  have hbe : b * e = ρ := hbe'
  have h1 : n29_FI δ x u = n29_FI β x u := (n33_indep hslit hδ hδ' hβ0 hβ' u).1
  have h2 : n29_FI β x u = ∫ r : ℝ, n21_g x u (r * e) * e := by
    simp only [n29_FI, ite_eq_left hxi, n21_I, e]
  set F := n54_s_F x u with hF
  have hpt : ∀ r : ℝ, (((2 * π * ρ * r : ℝ)) : ℂ) / (2 * π * b) = r * e := by
    intro r
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    rw [div_eq_iff (by simp [hpi0, hb0])]; push_cast; rw [← hbe]; ring
  have h3 : ∫ r : ℝ, n21_g x u (r * e) * e = ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e := by
    refine integral_congr_ae ?_
    filter_upwards [n29_ae_N_ne_zero hxi he0] with r hr
    simp only [hF, n54_s_F, hpt, n21_g, n34_e_iPhi_upper hxi hr, div_eq_mul_inv, ← hbdef]
  have h4 : ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e =
      e * (2 * π * ρ : ℝ)⁻¹ * ∫ s : ℝ, F s := by
    rw [integral_mul_const, Measure.integral_comp_mul_left (fun s : ℝ ↦ F s),
      abs_of_pos (by positivity), Complex.real_smul]
    push_cast; ring
  rw [h1, h2, h3, h4]
  congr 1
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  push_cast; rw [← hbe]; field_simp

/-- The point `Q = iπ + 2πd = −π√3 + 2πi` of `Γ₁`. -/
def n62_g_Q : ℂ := π * I + ((2 * π : ℝ) : ℂ) * n62_g_d

lemma n62_g_Q_re : n62_g_Q.re = -(π * Real.sqrt 3) := by
  simp [n62_g_Q, n62_g_d_re, n62_g_d_im]; ring

lemma n62_g_Q_im : n62_g_Q.im = 2 * π := by
  simp [n62_g_Q, n62_g_d_re, n62_g_d_im]; ring

/-- **Moving the contour** (v19 §5): for `Im x > 0`, `5·Im x ≤ Re x`, `|x| ≤ ¼`, any `a` and
admissible `δ`, if `F = n54_s_F x (a/b)` is integrable along `ℝ₊`, then
`I(a/b) = (1/(2πb))·∫_Γ F(w) dw`. -/
theorem n62_g_contour {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 < x.im) (h5 : 5 * x.im ≤ x.re) (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|)
    (h3 : IntegrableOn (fun r : ℝ ↦ n54_s_F x (a / z9_b x) (0 + r * 1) * 1) (Ioi 0)) :
    n29_FI δ x (a / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x (a / z9_b x) (n62_g_gam s) * n62_g_dgam s := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have h3s : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  set F := n54_s_F x (a / z9_b x) with hF
  set d := n62_g_d with hd
  set Q := n62_g_Q with hQ
  have hdre : d.re = -(Real.sqrt 3 / 2) := n62_g_d_re
  have hdim : d.im = 1 / 2 := n62_g_d_im
  have hQre : Q.re = -(π * Real.sqrt 3) := n62_g_Q_re
  have hQim : Q.im = 2 * π := n62_g_Q_im
  have hπ3 : 0 ≤ π * Real.sqrt 3 := by positivity
  have hπ3' : 1 ≤ π * Real.sqrt 3 := by nlinarith
  obtain ⟨K, hK⟩ := n62_g_F_cone hx0 hx harg hxi h5 a
  have hK0 : 0 ≤ K := by
    have := hK 0 le_rfl le_rfl (by simp)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (Real.exp_pos _)
  have hGd : ∀ w : ℂ, -π < w.im → DifferentiableAt ℂ F w := fun w hw ↦ n62_g_F_diff hxr _ hw
  -- the first sector `0 + a(−1) + cQ`
  have hd1 : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q → DifferentiableAt ℂ F (0 + p * (-1) + q * Q) :=
    fun p _ q hq ↦ hGd _ (by simp [hQim]; nlinarith)
  have hb1 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (0 : ℝ) ≤ p + q →
      ‖F (0 + p * (-1) + q * Q)‖ ≤ K * Real.exp (-(1 * (p + q))) := by
    intro p q hp hq _
    have hre : (0 + (p : ℂ) * (-1) + q * Q).re = -p - q * (π * Real.sqrt 3) := by
      simp [hQre, hQim]; ring
    have him : (0 + (p : ℂ) * (-1) + q * Q).im = q * (2 * π) := by simp [hQre, hQim]
    refine (hK _ (by rw [hre]; nlinarith [mul_nonneg hq hπ3])
      (by rw [him]; positivity) (by rw [hre, him]; nlinarith [mul_nonneg hq hπ3])).trans ?_
    rw [hre]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hπ3' hq]
  have rot1 := ray_rotate_of_sector_bound_exp hd1 one_pos (C := K) (R₀ := 0) hb1
  -- the second sector `Q + aQ + cd`
  have hd2 : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q → DifferentiableAt ℂ F (Q + p * Q + q * d) :=
    fun p hp q hq ↦ hGd _ (by simp [hQim, hdim, hdre]; nlinarith)
  have hb2 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (0 : ℝ) ≤ p + q →
      ‖F (Q + p * Q + q * d)‖ ≤ K * Real.exp (-(1 / 2 * (p + q))) := by
    intro p q hp hq _
    have hre : (Q + (p : ℂ) * Q + q * d).re =
        -(π * Real.sqrt 3) - p * (π * Real.sqrt 3) - q * (Real.sqrt 3 / 2) := by
      simp [hQre, hQim, hdre, hdim]; ring
    have him : (Q + (p : ℂ) * Q + q * d).im = 2 * π + p * (2 * π) + q * (1 / 2) := by
      simp [hQre, hQim, hdre, hdim]
    refine (hK _ (by rw [hre]; nlinarith [mul_nonneg hp hπ3, mul_nonneg hq (Real.sqrt_nonneg 3)])
      (by rw [him]; positivity)
      (by rw [hre, him]; nlinarith [mul_nonneg hp hπ3,
        mul_nonneg hq (Real.sqrt_nonneg 3)])).trans ?_
    rw [hre]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hπ3' hp, mul_nonneg hq (Real.sqrt_nonneg 3)]
  have rot2 := ray_rotate_of_sector_bound_exp hd2 (by norm_num : (0 : ℝ) < 1 / 2) (C := K)
    (R₀ := 0) hb2
  -- the ray `Γ₁` from `iπ`
  have i1 : IntegrableOn (fun r : ℝ ↦ F (π * I + r * d) * d) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := K) (r₀ := 3)
      (fun r hr ↦ (hGd _ (by simp [hdim, hdre]; nlinarith)).continuousAt)
      (by norm_num : (0 : ℝ) < 1 / 2) fun r hr ↦ ?_
    have hre : (π * I + (r : ℂ) * d).re = -(r * (Real.sqrt 3 / 2)) := by
      simp [hdre, hdim]
    have him : (π * I + (r : ℂ) * d).im = π + r * (1 / 2) := by simp [hdre, hdim]
    have hr0 : (0 : ℝ) ≤ r := by linarith
    have hpi4 := Real.pi_lt_d2
    refine (hK _ (by rw [hre]; nlinarith [mul_nonneg hr0 (Real.sqrt_nonneg 3)])
      (by rw [him]; nlinarith)
      (by rw [hre, him]; nlinarith [mul_le_mul_of_nonneg_left h3s.le hr0])).trans ?_
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      nlinarith [mul_le_mul_of_nonneg_left h3s.le hr0])) hK0
  -- the real line
  have hline : Integrable (fun r : ℝ ↦ F (0 + r * 1) * 1) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
    refine (integrableOn_Iic_of_comp_sub ?_).union h3
    have e : ∀ r : ℝ, F (0 + ((0 - r : ℝ) : ℂ) * 1) * 1 = -(F (0 + r * (-1)) * (-1)) := by
      intro r; rw [show (0 : ℂ) + ((0 - r : ℝ) : ℂ) * 1 = 0 + r * (-1) by push_cast; ring]; ring
    simp only [e]; exact rot1.1.neg
  have EFI : n29_FI δ x (a / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ r : ℝ, F (0 + r * 1) * 1 := by
    rw [n62_g_line hxi hcone _ hδ hδ']
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [hF]
  have L1 := integral_line_eq_rays hline
  have S1 := (ray_integral_shift_of_nonneg (t := 1) zero_le_one rot1.2.1).2
  have hg1 : (0 : ℂ) + ((1 : ℝ) : ℂ) * Q = Q := by simp
  rw [hg1] at S1
  have hQd : π * I + ((2 * π : ℝ) : ℂ) * d = Q := rfl
  have S2 := (ray_integral_shift_of_nonneg (t := 2 * π) (by positivity) i1).2
  rw [hQd] at S2
  have e2 : ∀ r : ℝ, F (Q + r * Q) * Q = F (Q + r * Q) * Q := fun r ↦ rfl
  obtain ⟨-, hsplit⟩ := n62_g_split (f := F)
    (fun w hw ↦ (hGd w (by linarith)).continuousAt) i1 h3
  -- the closed triangle in a disc where `F` has a primitive
  set M := π * Real.sqrt 3 + 1 with hMdef
  have hM : 1 ≤ M := by have : 0 ≤ π * Real.sqrt 3 := by positivity
                        linarith
  set R := M ^ 2 + 2 * π with hRdef
  have hDiff : DifferentiableOn ℂ F (ball ((R : ℂ) * I) (R + π / 2)) := fun w hw ↦
    (hGd w (n51_gc_ball_im hw)).differentiableWithinAt
  obtain ⟨P, hP⟩ := exists_segInt_primitive_ball hDiff
  have m0 : (0 : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simp) (by simpa using hpi.le) (by simp; linarith)
  have m1 : π * I ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simpa using hpi.le) (by simp; linarith) (by simp; linarith)
  have mQ : Q ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by rw [hQim]; positivity) (by rw [hQim]) (by
      rw [hQre, abs_neg, abs_of_nonneg (by positivity)]; linarith)
  rw [hP _ m0 _ mQ] at S1
  rw [hP _ m1 _ mQ] at S2
  rw [hP _ m1 _ m0] at hsplit
  rw [EFI, hsplit]
  congr 1
  rw [L1, rot1.2.2, S1, rot2.2.2, S2]
  ring

end MockTheta.N62
