module

public import MockTheta.N77M9Rot
public import QSeries.Analytic.ParamHolo
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# Analyticity of the block integrals and agreement of all admissible contours
(v276 Lemma P377 (3))

* `n77_m9_rotate_any`: `n77_m9_rotate` without the condition `γ₂ − γ₁ ≤ 80°` (three steps);
* `n77_m9_blkU`: the open block `{x ∈ ℂ \ (−∞, 0] : |x| < x₀, α₁ < arg x − γ < α₂}`;
* `n77_m9_blk_holo`: `x ↦ ∫_{Γ_γ} H_a` is holomorphic on the open block (holomorphy of the
  integrand in `x`, `MockTheta.N39Phi.n39_iPhi_diff`, and the locally uniform Gaussian bound
  `n77_m9_H_gauss`, `QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex`).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N49
  MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- **Turning the contour**, any two admissible contours with `|α_i| ≤ 84°`, `|γ_i| ≤ 83°`. -/
theorem n77_m9_rotate_any {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ n77_m9_deg 150) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h2 : 0 < δ₂)
    (hα1 : |arg x / 2 - δ₁| ≤ n77_m9_deg 84) (hα2 : |arg x / 2 - δ₂| ≤ n77_m9_deg 84)
    (hγ1 : |arg x / 2 + δ₁| ≤ n77_m9_deg 83) (hγ2 : |arg x / 2 + δ₂| ≤ n77_m9_deg 83) (a : ℝ) :
    ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₁) * n62_s_eg x δ₁ =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ₂) * n62_s_eg x δ₂ := by
  have key : ∀ d₁ d₂ : ℝ, 0 < d₁ → d₁ ≤ d₂ → |arg x / 2 - d₁| ≤ n77_m9_deg 84 →
      |arg x / 2 - d₂| ≤ n77_m9_deg 84 → |arg x / 2 + d₁| ≤ n77_m9_deg 83 →
      |arg x / 2 + d₂| ≤ n77_m9_deg 83 →
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x d₁) * n62_s_eg x d₁ =
        ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x d₂) * n62_s_eg x d₂ := by
    intro d₁ d₂ hd1 h12 a1 a2 b1 b2
    have A1 := abs_le.1 a1; have A2 := abs_le.1 a2
    have B1 := abs_le.1 b1; have B2 := abs_le.1 b2
    have h80 : n77_m9_deg 83 + n77_m9_deg 83 ≤ 3 * n77_m9_deg 80 := by
      unfold n77_m9_deg; have := Real.pi_pos; push_cast; nlinarith
    set e := (d₂ - d₁) / 3
    have he : e ≤ n77_m9_deg 80 := by simp only [e]; linarith
    have he0 : 0 ≤ e := by simp only [e]; linarith
    have mid : ∀ d : ℝ, d₁ ≤ d → d ≤ d₂ → 0 < d ∧ |arg x / 2 - d| ≤ n77_m9_deg 84 ∧
        |arg x / 2 + d| ≤ n77_m9_deg 83 := fun d h h' ↦
      ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨m1, m1a, m1b⟩ := mid (d₁ + e) (by linarith) (by simp only [e]; linarith)
    obtain ⟨m2, m2a, m2b⟩ := mid (d₁ + 2 * e) (by linarith) (by simp only [e]; linarith)
    have s1 := (n77_m9_rotate hC0 hΦ hx0 hxs hε hd1 (by linarith : d₁ ≤ d₁ + e)
      (by linarith) a1 m1a b1 m1b a).2.2
    have s2 := (n77_m9_rotate hC0 hΦ hx0 hxs hε m1 (by linarith : d₁ + e ≤ d₁ + 2 * e)
      (by linarith) m1a m2a m1b m2b a).2.2
    have s3 := (n77_m9_rotate hC0 hΦ hx0 hxs hε m2 (by simp only [e]; linarith :
      d₁ + 2 * e ≤ d₂) (by simp only [e]; linarith) m2a a2 m2b b2 a).2.2
    rw [s1, s2, s3]
  rcases le_total δ₁ δ₂ with h | h
  · exact key δ₁ δ₂ h1 h hα1 hα2 hγ1 hγ2
  · exact (key δ₂ δ₁ h2 h hα2 hα1 hγ2 hγ1).symm

/-- The open block `(γ, α₁, α₂) = (g°, lo°, hi°)` with `|x| < x₀`. -/
def n77_m9_blkU (x0 : ℝ) (g lo hi : ℤ) : Set ℂ :=
  {x : ℂ | x ∈ slitPlane ∧ ‖x‖ < x0 ∧ n77_m9_deg lo < arg x - n77_m9_deg g ∧
    arg x - n77_m9_deg g < n77_m9_deg hi}

lemma n77_m9_blkU_open (x0 : ℝ) (g lo hi : ℤ) : IsOpen (n77_m9_blkU x0 g lo hi) := by
  have hc : ContinuousOn (fun x : ℂ ↦ (arg x, ‖x‖)) slitPlane :=
    continuousOn_arg.prodMk continuous_norm.continuousOn
  have ht : IsOpen {p : ℝ × ℝ | p.2 < x0 ∧ n77_m9_deg lo < p.1 - n77_m9_deg g ∧
      p.1 - n77_m9_deg g < n77_m9_deg hi} :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const))
  have := hc.isOpen_inter_preimage isOpen_slitPlane ht
  convert this using 1
  ext x; simp only [n77_m9_blkU, mem_setOf_eq, mem_inter_iff, mem_preimage]; try tauto

/-- `H_a(s)` is holomorphic in `x` at a point where `bs` is good. -/
lemma n77_m9_H_diff_x {x s : ℂ} (hx : x ∈ slitPlane) (hg : n29_good x (z9_b x * s)) (a : ℝ) :
    DifferentiableAt ℂ (fun y ↦ n77_m9_H y a s) x := by
  have hx0 := slitPlane_ne_zero hx
  have hb := n33_differentiableAt_b hx
  have hP := (n39_iPhi_diff hx hg).comp x (f := fun y : ℂ ↦ (y, z9_b y * s))
    (differentiableAt_id.prodMk (hb.mul_const s))
  have ht : ∀ y : ℂ, n62_s_t y = -2 * π * I * y := fun y ↦ rfl
  have htne : n62_s_t x ≠ 0 := by
    rw [ht]; have := Real.pi_pos
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast this.ne'))
      I_ne_zero) hx0
  have hC : DifferentiableAt ℂ (fun y ↦ n62_s_C0 y) x := by
    unfold n62_s_C0
    simp only [ht] at htne ⊢
    fun_prop (disch := first | exact mul_ne_zero (by norm_num) htne | exact htne | norm_num)
  have hT : DifferentiableAt ℂ (fun y ↦ cexp (n62_s_t y * s ^ 2 / 2 + 2 * π * a * s)) x := by
    simp only [ht]; fun_prop
  unfold n77_m9_H
  exact (((((differentiableAt_const I).mul hC).mul (differentiableAt_const _)).mul hT).mul
    hP).div_const _

/-- **Holomorphy of the block integral**: `x ↦ ∫_{Γ_γ} H_a` is holomorphic on the open block. -/
theorem n77_m9_blk_holo {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_m9_PhiProp C0 x0) {g lo hi : ℤ}
    (hb : n77_m9_blkOK (g, lo, hi)) (a : ℝ) :
    DifferentiableOn ℂ (fun x ↦ ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_m9_deg g * I))) *
      cexp (-(n77_m9_deg g * I))) (n77_m9_blkU x0 g lo hi) := by
  have hpi := Real.pi_pos
  set E := cexp (-(n77_m9_deg g * I)) with hE
  have heg : ∀ x : ℂ, n62_s_eg x (n77_m9_deg g - arg x / 2) = E := fun x ↦ by
    rw [n77_m9_eg_eq, hE]; congr 3; push_cast; ring
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only at b1 b2 b3 b4 b5 b6 b7
  -- the facts on the open block
  have hgeo : ∀ x ∈ n77_m9_blkU x0 g lo hi, x ≠ 0 ∧ ‖x‖ ≤ x0 ∧
      n49_adm (arg x / 2) (n77_m9_deg g - arg x / 2) ∧ |arg x| ≤ n77_m9_deg 150 ∧
      |arg x / 2 - (n77_m9_deg g - arg x / 2)| ≤ n77_m9_deg 84 ∧
      |arg x / 2 + (n77_m9_deg g - arg x / 2)| ≤ n77_m9_deg 83 ∧
      min (Real.sin (n77_m9_deg (g - hi))) (Real.sin (n77_m9_deg (g - lo))) ≤
        Real.sin (2 * (n77_m9_deg g - arg x / 2)) := by
    intro x ⟨hx, hxs, h1, h2⟩
    obtain ⟨hadm, hε, hα, hγ, -⟩ := n77_m9_blk_geom ⟨b1, b2, b3, b4, b5, b6, b7⟩ h1.le h2.le
    refine ⟨slitPlane_ne_zero hx, hxs.le, hadm, hε, hα, hγ, ?_⟩
    have l1 := n77_m9_deg_le (show (0 : ℤ) ≤ g - hi by omega)
    rw [n77_m9_deg_zero] at l1
    have l2 := n77_m9_deg_le (show g - lo ≤ 180 by omega)
    rw [n77_m9_deg_180] at l2
    have e1 := n77_m9_deg_sub g hi
    have e2 := n77_m9_deg_sub g lo
    exact n77_m9_sin_ge_min l1 l2 (by linarith) (by linarith)
  have hdiff : ∀ x ∈ n77_m9_blkU x0 g lo hi, ∀ r : ℝ,
      DifferentiableAt ℂ (n77_m9_H x a) ((r : ℂ) * E) ∧
      DifferentiableAt ℂ (fun y ↦ n77_m9_H y a ((r : ℂ) * E)) x := by
    intro x hx r
    obtain ⟨hx0, -, ⟨hδ, hδ'⟩, -⟩ := hgeo x hx
    have hδ'' : n77_m9_deg g - arg x / 2 < π / 2 - |arg x / 2| := by linarith
    have h1 := n77_m9_H_diffAt hx.1 hδ hδ'' a r
    rw [heg] at h1
    refine ⟨h1, n77_m9_H_diff_x hx.1 ?_ a⟩
    rw [← heg x, show z9_b x * ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2)) =
          r * (z9_b x * n62_s_eg x (n77_m9_deg g - arg x / 2)) by ring, n77_m9_b_eg hx0,
        ← mul_assoc, ← ofReal_mul]
    exact n77_m9_good_slit hx.1 hδ (by rw [n54_s_arg_b hx0]; exact hδ'') _
  refine differentiableOn_integral_of_locally_bounded_complex (n77_m9_blkU_open x0 g lo hi)
    (fun x hx ↦ ?_) (fun r x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun r ↦ ?_)
    exact ((hdiff x hx r).1.continuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) * E)
      (by fun_prop)).mul continuousAt_const
  · exact ((hdiff x hx r).2.mul_const E).differentiableWithinAt
  · -- the locally uniform bound
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (n77_m9_blkU_open x0 g lo hi) x hx
    obtain ⟨hx0, -⟩ := hgeo x hx
    have hn := norm_pos_iff.2 hx0
    set m := min (Real.sin (n77_m9_deg (g - hi))) (Real.sin (n77_m9_deg (g - lo)))
    have hm : 0 < m := by
      have l1 := n77_m9_deg_lt (show 0 < g - hi by omega)
      have l2 := n77_m9_deg_lt (show g - lo < 180 by omega)
      have l3 := n77_m9_deg_lt (show 0 < g - lo by omega)
      have l4 := n77_m9_deg_lt (show g - hi < 180 by omega)
      rw [n77_m9_deg_zero] at l1 l3; rw [n77_m9_deg_180] at l2 l4
      exact lt_min (Real.sin_pos_of_pos_of_lt_pi l1 l4) (Real.sin_pos_of_pos_of_lt_pi l3 l2)
    set q := π * (‖x‖ / 2) * m
    have hq : 0 < q := by positivity
    set L := 2 * π * n77_m9_cm a
    have hK83 := n77_m9_cK_pos (γ := n77_m9_deg 83) (Real.cos_pos_of_mem_Ioo ⟨by
      linarith [(n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)).1],
      (n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)).2⟩)
    set K := C0 * n77_m9_cK (n77_m9_deg 83) * Real.exp (n77_m9_Ac (n77_m9_deg 84) /
      (π * (‖x‖ / 2))) * Real.exp ((L + 1) ^ 2 / (4 * q))
    refine ⟨min ε (‖x‖ / 2), lt_min hε (by positivity),
      fun r ↦ K * Real.exp (-(1 * |r|)), (integrable_exp_neg_mul_abs one_pos).const_mul K,
      fun y hy r ↦ ?_⟩
    have hyU : y ∈ n77_m9_blkU x0 g lo hi := hεU (ball_subset_ball (min_le_left _ _) hy)
    have hyn : ‖x‖ / 2 ≤ ‖y‖ := by
      have := mem_ball.1 (ball_subset_ball (min_le_right _ _) hy)
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this; linarith
    obtain ⟨hy0, hys, hadm, hε', hα, hγ, hs⟩ := hgeo y hyU
    have hb := n77_m9_H_gauss hC0 hΦ hy0 hys hε' hadm.1 hα hγ a r
    rw [heg] at hb
    rw [norm_mul, show ‖E‖ = 1 by rw [hE, show -((n77_m9_deg g : ℂ) * I) =
      ((-n77_m9_deg g : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _,
      mul_one]
    refine hb.trans ?_
    have e1 : Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * ‖y‖)) ≤
        Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * (‖x‖ / 2))) := by
      have hA : 0 ≤ n77_m9_Ac (n77_m9_deg 84) := by
        unfold n77_m9_Ac n77_m9_Gc
        have := n77_m9_MA_nonneg (n77_m9_deg 84); have := Real.log_pos one_lt_two
        have hc : 0 < Real.cos (n77_m9_deg 84) := Real.cos_pos_of_mem_Ioo ⟨by
          linarith [(n77_m9_deg_pos (show (0 : ℤ) < 84 by norm_num) (by norm_num)).1],
          n77_m9_deg84⟩
        positivity
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left hA (by positivity)
        (by nlinarith))
    have e2 : -(π * ‖y‖ * Real.sin (2 * (n77_m9_deg g - arg y / 2))) * r ^ 2 +
        2 * π * n77_m9_cm a * |r| ≤ -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖y‖ * Real.sin (2 * (n77_m9_deg g - arg y / 2)) := by
        simp only [q]
        have := mul_le_mul hyn hs hm.le (norm_nonneg _)
        nlinarith
      nlinarith [sq_nonneg r]
    have e3 := Real.exp_le_exp.2 (e2.trans (n77_m9_gauss_lin (L := L) (r := r) hq))
    have e4 : Real.exp ((L + 1) ^ 2 / (4 * q) - |r|) =
        Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|) := by
      rw [← Real.exp_add]; ring_nf
    rw [e4] at e3
    calc _ ≤ C0 * n77_m9_cK (n77_m9_deg 83) *
          Real.exp (n77_m9_Ac (n77_m9_deg 84) / (π * (‖x‖ / 2))) *
          (Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|)) := by
          gcongr
      _ = _ := by simp only [K, one_mul]; ring

end MockTheta.N77
