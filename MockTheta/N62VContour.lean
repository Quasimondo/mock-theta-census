module

public import MockTheta.N62VBound
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b): moving the state integral onto the tilted contour `C′`, `Im x > 0`

For `x ≠ 0` with `Im x > 0`, `5·Im x ≤ Re x`, `|x| ≤ ¼`, `|arg x| ≤ 60°`, `b = √x`, `a ∈ ℂ`,
`F = n54_s_F x (a/b)`, and the contour `C′ = n62_v_gam r₀ η₀ T` (`0 < η₀ < π`, `0 ≤ T ≤ 1`):

* `n62_v_contour`: `I(a/b) = (1/(2πb))∫_{C′} F`, given the integrability of `F` along
  `C₅ = r₀ + ℝ₊`. The left half `−ℝ₊` of the real line is rotated about `0` to the direction of
  `Q = −π + 2πi ∈ C₁′`, the ray from `Q` is rotated to the direction `−1` of `C₁′`, the right
  half `ℝ₊` is moved to start at `r₀`, and the hexagon `0, Q, P, iπ, iπ + r₀, r₀` closes in a
  disc inside `{Im w > −π}`; the sector bounds are `N62.n62_g_F_cone`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N54
  QSeries.Analytic

lemma n62_v_P_re (T : ℝ) : (n62_v_P T).re = -(π * T) := by simp [n62_v_P]

lemma n62_v_P_im (T : ℝ) : (n62_v_P T).im = 2 * π := by simp [n62_v_P]

/-- **Moving the contour** onto `C′` (v22 §2, last paragraph, and §3): for `Im x > 0`,
`5·Im x ≤ Re x`, `|x| ≤ ¼`, any `a`, `0 < η₀ < π`, `0 ≤ T ≤ 1` and admissible `δ`, if
`F = n54_s_F x (a/b)` is integrable along `r₀ + ℝ₊`, then `I(a/b) = (1/(2πb))·∫_{C′} F(w) dw`. -/
theorem n62_v_contour {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 < x.im) (h5 : 5 * x.im ≤ x.re) (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) {r₀ η₀ T : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hR : IntegrableOn (fun r : ℝ ↦ n54_s_F x (a / z9_b x) (r₀ + r * 1) * 1) (Ioi 0)) :
    n29_FI δ x (a / z9_b x) = 1 / (2 * π * z9_b x) *
      ∫ s : ℝ, n54_s_F x (a / z9_b x) (n62_v_gam r₀ η₀ T s) * n62_v_dgam r₀ η₀ T s := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  set F := n54_s_F x (a / z9_b x) with hF
  set P := n62_v_P T with hPdef
  set Q := n62_v_P 1 with hQdef
  have hPre : P.re = -(π * T) := n62_v_P_re T
  have hPim : P.im = 2 * π := n62_v_P_im T
  have hQre : Q.re = -π := by rw [hQdef, n62_v_P_re]; ring
  have hQim : Q.im = 2 * π := n62_v_P_im 1
  obtain ⟨K, hK⟩ := n62_g_F_cone hx0 hx harg hxi h5 a
  have hK0 : 0 ≤ K := by
    have := hK 0 le_rfl le_rfl (by simp)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (Real.exp_pos _)
  have hGd : ∀ w : ℂ, -π < w.im → DifferentiableAt ℂ F w := fun w hw ↦ n62_g_F_diff hxr _ hw
  -- the first sector `0 + p(−1) + qQ`
  have hd1 : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q → DifferentiableAt ℂ F (0 + p * (-1) + q * Q) :=
    fun p _ q hq ↦ hGd _ (by simp [hQim]; nlinarith)
  have hb1 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (0 : ℝ) ≤ p + q →
      ‖F (0 + p * (-1) + q * Q)‖ ≤ K * Real.exp (-(1 * (p + q))) := by
    intro p q hp hq _
    have hre : (0 + (p : ℂ) * (-1) + q * Q).re = -p - q * π := by
      simp [hQre, hQim]; ring
    have him : (0 + (p : ℂ) * (-1) + q * Q).im = q * (2 * π) := by simp [hQre, hQim]
    refine (hK _ (by rw [hre]; nlinarith) (by rw [him]; positivity)
      (by rw [hre, him]; nlinarith)).trans ?_
    rw [hre]
    gcongr
    nlinarith
  have rot1 := ray_rotate_of_sector_bound_exp hd1 one_pos (C := K) (R₀ := 0) hb1
  -- the second sector `Q + pQ + q(−1)`
  have hd2 : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q → DifferentiableAt ℂ F (Q + p * Q + q * (-1)) :=
    fun p hp q hq ↦ hGd _ (by simp [hQim, hQre]; nlinarith)
  have hb2 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (0 : ℝ) ≤ p + q →
      ‖F (Q + p * Q + q * (-1))‖ ≤ K * Real.exp (-(1 * (p + q))) := by
    intro p q hp hq _
    have hre : (Q + (p : ℂ) * Q + q * (-1)).re = -π - p * π - q := by
      simp [hQre, hQim]; ring
    have him : (Q + (p : ℂ) * Q + q * (-1)).im = 2 * π + p * (2 * π) := by
      simp [hQre, hQim]
    refine (hK _ (by rw [hre]; nlinarith) (by rw [him]; positivity)
      (by rw [hre, him]; nlinarith)).trans ?_
    rw [hre]
    gcongr
    nlinarith
  have rot2 := ray_rotate_of_sector_bound_exp hd2 one_pos (C := K) (R₀ := 0) hb2
  -- the ray `C₁′` from `P`
  have i1 : IntegrableOn (fun r : ℝ ↦ F (P + r * (-1)) * (-1)) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := K) (r₀ := π)
      (fun r hr ↦ (hGd _ (by simp [hPim]; linarith)).continuousAt) one_pos fun r hr ↦ ?_
    have hre : (P + (r : ℂ) * (-1)).re = -(π * T) - r := by simp [hPre]; ring
    have him : (P + (r : ℂ) * (-1)).im = 2 * π := by simp [hPim]
    refine (hK _ (by rw [hre]; nlinarith) (by rw [him]; positivity)
      (by rw [hre, him]; nlinarith)).trans ?_
    rw [hre]
    gcongr
    nlinarith
  -- the right half of the real line
  have hcR : ∀ r : ℝ, ContinuousAt F (r₀ + r * 1) := fun r ↦
    (hGd _ (by simp; linarith)).continuousAt
  have i0 : IntegrableOn (fun r : ℝ ↦ F (0 + r * 1) * 1) (Ioi 0) := by
    have := (ray_integral_shift (t := -r₀) hcR hR).1
    refine this.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only
    congr 2; push_cast; ring
  have hc0 : ∀ r : ℝ, ContinuousAt F (0 + r * 1) := fun r ↦
    (hGd _ (by simp; linarith)).continuousAt
  have SR := (ray_integral_shift (t := r₀) hc0 i0).2
  have e0 : (0 : ℂ) + ((r₀ : ℝ) : ℂ) * 1 = r₀ := by ring
  rw [e0] at SR
  -- the real line
  have hline : Integrable (fun r : ℝ ↦ F (0 + r * 1) * 1) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
    refine (integrableOn_Iic_of_comp_sub ?_).union i0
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
  have S2 := (ray_integral_shift_of_nonneg (t := π * (1 - T)) (by nlinarith) i1).2
  have hQd : P + ((π * (1 - T) : ℝ) : ℂ) * (-1) = Q := by
    rw [hPdef, hQdef, n62_v_P, n62_v_P]; push_cast; ring
  rw [hQd] at S2
  obtain ⟨-, hsplit⟩ := n62_v_split (f := F) (r₀ := r₀) (T := T) hη0 hη1
    (fun w hw ↦ (hGd w (by linarith)).continuousAt) i1 hR
  -- the closed hexagon in a disc where `F` has a primitive
  set M := π + |r₀| + 1 with hMdef
  have hM : 1 ≤ M := by have := abs_nonneg r₀; linarith
  set R := M ^ 2 + 2 * π with hRdef
  have hDiff : DifferentiableOn ℂ F (ball ((R : ℂ) * I) (R + π / 2)) := fun w hw ↦
    (hGd w (n51_gc_ball_im hw)).differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := exists_segInt_primitive_ball hDiff
  have hr0 := abs_nonneg r₀
  have m0 : (0 : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simp) (by simpa using hpi.le) (by simp; linarith)
  have m1 : π * I ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simpa using hpi.le) (by simp; linarith) (by simp; linarith)
  have mQ : Q ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by rw [hQim]; positivity) (by rw [hQim]) (by
      rw [hQre, abs_neg, abs_of_pos hpi]; linarith)
  have mP : P ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by rw [hPim]; positivity) (by rw [hPim]) (by
      rw [hPre, abs_neg, abs_of_nonneg (by positivity)]; nlinarith)
  have m2 : π * I + (r₀ : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simpa using hpi.le) (by simp; linarith) (by simp; linarith)
  have m3 : (r₀ : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    n51_gc_ball_mem hM (by simp) (by simpa using hpi.le) (by simp; linarith)
  rw [hΦ _ m0 _ mQ] at S1
  rw [hΦ _ mP _ mQ] at S2
  rw [hΦ _ m0 _ m3] at SR
  rw [hΦ _ mP _ m1, hΦ _ m1 _ m2, hΦ _ m2 _ m3] at hsplit
  rw [EFI, hsplit]
  congr 1
  rw [L1, rot1.2.2, S1, rot2.2.2, SR]
  linear_combination S2

end MockTheta.N62
