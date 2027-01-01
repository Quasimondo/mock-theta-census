module

public import MockTheta.N77V2K
public import QSeries.Analytic.RaySector
public import QSeries.Analytic.ParamHolo
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The Mordell kernels on sectors and the rotated Gaussian integrals

`K_j` as in `MockTheta.N77V2K`, `f_t(z) = e^{−3z²/(20t)}K_j(z)` (`n77_v2_f`),
`G_φ(t) = ∫₀^∞ f_t(re^{iφ})e^{iφ} dr` (`n77_v2_G`).

* `n77_v2_re_eq_zero_of_den`: `2cosh z = 1` forces `Re z = 0`; `n77_v2_den_ne_of_norm`: no zero
  in `|z| ≤ π/4`;
* `n77_v2_K_bdd`: `K_j` is bounded on every sector `m|z| ≤ Re z` (`m > 0`);
* `n77_v2_rot`: `G_{φ₁}(t) = G_{φ₂}(t)` (both absolutely convergent) when `|φᵢ| < π/2` and
  `cos(2φ₁ − arg t)`, `cos(φ₁ + φ₂ − arg t)`, `cos(2φ₂ − arg t)` are positive;
* `n77_v2_G_diffOn`: `G_φ` is holomorphic on `{t ≠ 0 : Re(e^{2iφ}/t) > 0}`.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

/-! ### Zeros of `2cosh z − 1` -/

lemma n77_v2_re_eq_zero_of_den {z : ℂ} (h : 2 * cosh z - 1 = 0) : z.re = 0 := by
  set w := cexp z with hw_def
  have hw : w ≠ 0 := exp_ne_zero z
  have h2 : w ^ 2 - w + 1 = 0 := by
    have e : w ^ 2 - w + 1 = w * (2 * cosh z - 1) := by
      rw [two_cosh, exp_neg, ← hw_def]; field_simp; ring
    rw [e, h, mul_zero]
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  simp only [sq, add_re, sub_re, mul_re, one_re, zero_re, add_im, sub_im, mul_im, one_im,
    zero_im] at hr hi
  have hn : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : w.im * (2 * w.re - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [h0] at hr; nlinarith [sq_nonneg (w.re - 1 / 2)]
    · have : w.re = 1 / 2 := by linarith
      rw [this] at hr ⊢; nlinarith
  have he : Real.exp z.re = 1 := by
    rw [← Complex.norm_exp, ← hw_def]; nlinarith [norm_nonneg w]
  exact Real.exp_eq_one_iff _ |>.1 he

lemma n77_v2_den_ne_of_norm {z : ℂ} (hz : ‖z‖ ≤ π / 4) : 2 * cosh z - 1 ≠ 0 := by
  intro h
  have hre := n77_v2_re_eq_zero_of_den h
  have hz' : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hre]
  rw [hz', cosh_mul_I, ← ofReal_cos] at h
  have h' : 2 * Real.cos z.im - 1 = 0 := by exact_mod_cast h
  have him : |z.im| ≤ π / 4 := (abs_im_le_norm z).trans hz
  have hc := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have hsq : z.im ^ 2 ≤ (π / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma n77_v2_mem_U_sector {m : ℝ} (hm : 0 < m) {z : ℂ} (hz : m * ‖z‖ ≤ z.re) :
    z ∈ n77_v2_U := by
  by_cases h0 : z = 0
  · subst h0; exact n77_v2_zero_mem_U
  · intro h
    have := n77_v2_re_eq_zero_of_den h
    have hn := norm_pos_iff.2 h0
    nlinarith

lemma n77_v2_mem_U_ball {z : ℂ} (hz : ‖z‖ ≤ π / 4) : z ∈ n77_v2_U :=
  n77_v2_den_ne_of_norm hz

/-! ### Bounds for `K_j` -/

lemma n77_v2_c_real (j : Fin 2) : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ n77_v2_c j = c := by
  fin_cases j
  · exact ⟨9 / 10, by norm_num, by norm_num, by simp [n77_v2_c]⟩
  · exact ⟨3 / 10, by norm_num, by norm_num, by simp [n77_v2_c]⟩

lemma n77_v2_K_neg (j : Fin 2) (z : ℂ) : n77_v2_K j (-z) = n77_v2_K j z := by
  simp [n77_v2_K, mul_neg, cosh_neg]

lemma n77_v2_norm_K_le_four (j : Fin 2) {z : ℂ} (hz : 2 ≤ z.re) : ‖n77_v2_K j z‖ ≤ 4 := by
  obtain ⟨c, hc0, hc1, hc⟩ := n77_v2_c_real j
  set x := z.re with hx
  have hx0 : 0 ≤ x := by linarith
  have hex : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hneg : Real.exp (-x) ≤ 1 / 3 := by
    have := Real.exp_pos (-x); rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hnum : ‖2 * cosh (n77_v2_c j * z)‖ ≤ 2 * Real.exp x := by
    rw [two_cosh, hc]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp, neg_re, re_ofReal_mul]
    have h1 : Real.exp (c * x) ≤ Real.exp x := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (-(c * x)) ≤ Real.exp x := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hden : Real.exp x / 2 ≤ ‖2 * cosh z - 1‖ := by
    rw [two_cosh]
    have k1 := norm_sub_le (cexp z + cexp (-z) - 1) (cexp (-z) - 1)
    have k2 := norm_sub_le (cexp (-z)) 1
    rw [show cexp z + cexp (-z) - 1 - (cexp (-z) - 1) = cexp z by ring] at k1
    rw [Complex.norm_exp] at k1 k2
    rw [neg_re, norm_one] at k2
    rw [← hx] at k1 k2
    linarith
  have hpos : 0 < Real.exp x / 2 := by positivity
  rw [n77_v2_K, norm_div, div_le_iff₀ (hpos.trans_le hden)]
  nlinarith

lemma n77_v2_K_bdd (j : Fin 2) {m : ℝ} (hm : 0 < m) :
    ∃ C, 0 ≤ C ∧ ∀ z : ℂ, m * ‖z‖ ≤ z.re → ‖n77_v2_K j z‖ ≤ C := by
  set S := {z : ℂ | m * ‖z‖ ≤ z.re ∧ z.re ≤ 2}
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le (continuous_const.mul continuous_norm) continuous_re).inter
        (isClosed_le continuous_re continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 / m)).subset fun z hz ↦ ?_
      rw [mem_closedBall, dist_zero_right, le_div_iff₀ hm]
      nlinarith [hz.1, hz.2]
  have hc : ContinuousOn (n77_v2_K j) S :=
    (n77_v2_K_diffOn j).continuousOn.mono fun z hz ↦ n77_v2_mem_U_sector hm hz.1
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨max C 4, le_max_of_le_right (by norm_num), fun z hz ↦ ?_⟩
  by_cases h2 : z.re ≤ 2
  · exact (hC z ⟨hz, h2⟩).trans (le_max_left _ _)
  · exact (n77_v2_norm_K_le_four j (by linarith)).trans (le_max_right _ _)

/-- On the line `ℝe^{iφ}` (`|φ| < π/2`) `K_j` is bounded. -/
lemma n77_v2_K_line_bdd (j : Fin 2) {φ : ℝ} (hφ : |φ| < π / 2) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, ‖n77_v2_K j (r * cexp (φ * I))‖ ≤ C := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ],
    by linarith [le_abs_self φ]⟩
  obtain ⟨C, hC0, hC⟩ := n77_v2_K_bdd j hc
  refine ⟨C, hC0, fun r ↦ ?_⟩
  have key : ∀ s : ℝ, 0 ≤ s → ‖n77_v2_K j (s * cexp (φ * I))‖ ≤ C := fun s hs ↦ by
    apply hC
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, re_ofReal_mul,
      exp_ofReal_mul_I_re, Real.norm_of_nonneg hs]
    linarith
  rcases le_total 0 r with hr | hr
  · exact key r hr
  · have := key (-r) (by linarith)
    rwa [ofReal_neg, neg_mul, n77_v2_K_neg] at this

/-- On the closed sector spanned by `e^{iφ₁}`, `e^{iφ₂}` the points lie in a sector
`m|z| ≤ Re z`. -/
lemma n77_v2_sector_re {φ₁ φ₂ : ℝ} (h1 : 0 ≤ Real.cos φ₁) (h2 : 0 ≤ Real.cos φ₂) {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    min (Real.cos φ₁) (Real.cos φ₂) * ‖(a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)‖ ≤
      ((a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)).re := by
  have hn : ‖(a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)‖ ≤ a + c := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
    simp
  rw [add_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re]
  have h0 : 0 ≤ min (Real.cos φ₁) (Real.cos φ₂) := le_min h1 h2
  calc min (Real.cos φ₁) (Real.cos φ₂) * ‖(a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)‖
        ≤ min (Real.cos φ₁) (Real.cos φ₂) * (a + c) := mul_le_mul_of_nonneg_left hn h0
      _ ≤ _ := by nlinarith [min_le_left (Real.cos φ₁) (Real.cos φ₂),
          min_le_right (Real.cos φ₁) (Real.cos φ₂)]

/-! ### The Gaussian factor -/

/-- `Re(e^{iα}/t) = cos(α − arg t)/|t|`. -/
lemma n77_v2_re_exp_div (t : ℂ) (α : ℝ) :
    (cexp (α * I) / t).re = Real.cos (α - arg t) / ‖t‖ := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I t]
  rw [show cexp (α * I) / (‖t‖ * cexp (arg t * I)) = cexp ((α - arg t : ℝ) * I) / (‖t‖ : ℂ) by
    rw [div_mul_eq_div_div_swap, ofReal_sub, sub_mul, Complex.exp_sub]]
  rw [div_ofReal_re, exp_ofReal_mul_I_re]

/-- The integrand `f_t(z) = e^{−3z²/(20t)}K_j(z)`. -/
def n77_v2_f (j : Fin 2) (t z : ℂ) : ℂ := cexp (-(3 * z ^ 2 / (20 * t))) * n77_v2_K j z

lemma n77_v2_norm_gauss (t z : ℂ) :
    ‖cexp (-(3 * z ^ 2 / (20 * t)))‖ = Real.exp (-(3 / 20 * (z ^ 2 / t).re)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -(3 * z ^ 2 / (20 * t)) = ((-(3 / 20) : ℝ) : ℂ) * (z ^ 2 / t) by push_cast; ring,
    re_ofReal_mul]
  ring

lemma n77_v2_sq_div_re {t : ℂ} {φ₁ φ₂ a c κ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (k1 : κ ≤ (cexp (φ₁ * I) ^ 2 / t).re)
    (k2 : κ ≤ (cexp (φ₁ * I) * cexp (φ₂ * I) / t).re)
    (k3 : κ ≤ (cexp (φ₂ * I) ^ 2 / t).re) :
    κ * (a + c) ^ 2 ≤ (((a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)) ^ 2 / t).re := by
  rw [show ((a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)) ^ 2 / t =
      ((a ^ 2 : ℝ) : ℂ) * (cexp (φ₁ * I) ^ 2 / t) +
        ((2 * a * c : ℝ) : ℂ) * (cexp (φ₁ * I) * cexp (φ₂ * I) / t) +
        ((c ^ 2 : ℝ) : ℂ) * (cexp (φ₂ * I) ^ 2 / t) by push_cast; ring]
  rw [add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
  have h1 : 0 ≤ a ^ 2 := sq_nonneg a
  have h2 : 0 ≤ 2 * a * c := by positivity
  have h3 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith [mul_le_mul_of_nonneg_left k1 h1, mul_le_mul_of_nonneg_left k2 h2,
    mul_le_mul_of_nonneg_left k3 h3]

/-! ### Rotation of the ray -/

/-- `G_φ(t) = ∫₀^∞ f_t(re^{iφ})e^{iφ} dr`. -/
def n77_v2_G (j : Fin 2) (φ : ℝ) (t : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), n77_v2_f j t (r * cexp (φ * I)) * cexp (φ * I)

lemma n77_v2_f_diffAt (j : Fin 2) {t z : ℂ} (ht : t ≠ 0) (hz : z ∈ n77_v2_U) :
    DifferentiableAt ℂ (n77_v2_f j t) z := by
  have h20 : (20 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht
  unfold n77_v2_f
  exact DifferentiableAt.mul (by fun_prop)
    ((n77_v2_K_diffOn j).differentiableAt (n77_v2_U_open.mem_nhds hz))

/-- **Rotation**: `G_{φ₁}(t) = G_{φ₂}(t)`, both absolutely convergent. -/
theorem n77_v2_rot (j : Fin 2) {t : ℂ} (ht : t ≠ 0) {φ₁ φ₂ : ℝ} (h1 : |φ₁| < π / 2)
    (h2 : |φ₂| < π / 2) (k1 : 0 < Real.cos (2 * φ₁ - arg t))
    (k2 : 0 < Real.cos (φ₁ + φ₂ - arg t)) (k3 : 0 < Real.cos (2 * φ₂ - arg t)) :
    IntegrableOn (fun r : ℝ ↦ n77_v2_f j t (r * cexp (φ₁ * I)) * cexp (φ₁ * I)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_v2_f j t (r * cexp (φ₂ * I)) * cexp (φ₂ * I)) (Ioi 0) ∧
      n77_v2_G j φ₁ t = n77_v2_G j φ₂ t := by
  have hc1 : 0 < Real.cos φ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ₁],
    by linarith [le_abs_self φ₁]⟩
  have hc2 : 0 < Real.cos φ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ₂],
    by linarith [le_abs_self φ₂]⟩
  set m := min (Real.cos φ₁) (Real.cos φ₂)
  have hm : 0 < m := lt_min hc1 hc2
  obtain ⟨C, hC0, hC⟩ := n77_v2_K_bdd j hm
  have hnt := norm_pos_iff.2 ht
  have e1 : cexp (φ₁ * I) ^ 2 = cexp ((2 * φ₁ : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (φ₁ * I) * cexp (φ₂ * I) = cexp ((φ₁ + φ₂ : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : cexp (φ₂ * I) ^ 2 = cexp ((2 * φ₂ : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  set κ := min (min (Real.cos (2 * φ₁ - arg t)) (Real.cos (φ₁ + φ₂ - arg t)))
    (Real.cos (2 * φ₂ - arg t)) / ‖t‖
  have hκ : 0 < κ := div_pos (lt_min (lt_min k1 k2) k3) hnt
  have l1 : κ ≤ (cexp (φ₁ * I) ^ 2 / t).re := by
    rw [e1, n77_v2_re_exp_div]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hnt.le
  have l2 : κ ≤ (cexp (φ₁ * I) * cexp (φ₂ * I) / t).re := by
    rw [e2, n77_v2_re_exp_div]
    exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hnt.le
  have l3 : κ ≤ (cexp (φ₂ * I) ^ 2 / t).re := by
    rw [e3, n77_v2_re_exp_div]
    exact div_le_div_of_nonneg_right (min_le_right _ _) hnt.le
  have hrot := ray_rotate_of_sector_bound (f := n77_v2_f j t) (g := 0) (v := cexp (φ₁ * I))
    (w := cexp (φ₂ * I)) (C := C) (κ := 3 / 20 * κ) (L := 0) (R₀ := 0)
    (fun a ha c hc ↦ by
      rw [zero_add]
      exact n77_v2_f_diffAt j ht (n77_v2_mem_U_sector hm (n77_v2_sector_re hc1.le hc2.le ha hc)))
    (by positivity)
    (fun a c ha hc _ ↦ by
      rw [zero_add, n77_v2_f, norm_mul, n77_v2_norm_gauss, zero_mul, add_zero]
      have hK := hC _ (n77_v2_sector_re hc1.le hc2.le ha hc)
      have hg : Real.exp (-(3 / 20 * (((a : ℂ) * cexp (φ₁ * I) + c * cexp (φ₂ * I)) ^ 2 /
          t).re)) ≤ Real.exp (-(3 / 20 * κ * (a + c) ^ 2)) := by
        apply Real.exp_le_exp.2
        have := n77_v2_sq_div_re ha hc l1 l2 l3
        nlinarith
      calc _ ≤ Real.exp (-(3 / 20 * κ * (a + c) ^ 2)) * C :=
            mul_le_mul hg hK (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by ring)
  simp only [zero_add] at hrot
  exact ⟨hrot.1, hrot.2.1, hrot.2.2⟩

/-! ### Holomorphy of `G_φ` -/

/-- The domain `{t ≠ 0 : Re(e^{2iφ}/t) > 0}` of `G_φ`. -/
def n77_v2_V (φ : ℝ) : Set ℂ := {t : ℂ | t ≠ 0 ∧ 0 < (cexp (φ * I) ^ 2 / t).re}

lemma n77_v2_V_open (φ : ℝ) : IsOpen (n77_v2_V φ) := by
  have h : ContinuousOn (fun t : ℂ ↦ (cexp (φ * I) ^ 2 / t).re) {t : ℂ | t ≠ 0} :=
    (continuous_re.comp_continuousOn (continuousOn_const.div continuousOn_id fun _ h ↦ h))
  exact h.isOpen_inter_preimage isOpen_ne (isOpen_Ioi (a := (0 : ℝ)))

theorem n77_v2_G_diffOn (j : Fin 2) {φ : ℝ} (hφ : |φ| < π / 2) :
    DifferentiableOn ℂ (n77_v2_G j φ) (n77_v2_V φ) := by
  obtain ⟨C, hC0, hC⟩ := n77_v2_K_line_bdd j hφ
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le φ],
    by linarith [le_abs_self φ]⟩
  have hU : ∀ r : ℝ, (r : ℂ) * cexp (φ * I) ∈ n77_v2_U := fun r ↦ by
    intro h
    have := n77_v2_re_eq_zero_of_den h
    rw [re_ofReal_mul, exp_ofReal_mul_I_re] at this
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [h0] at h; simp at h; norm_num at h
    · linarith
  have hKc : Continuous fun r : ℝ ↦ n77_v2_K j (r * cexp (φ * I)) :=
    (n77_v2_K_diffOn j).continuousOn.comp_continuous (by fun_prop) hU
  unfold n77_v2_G
  refine differentiableOn_integral_of_locally_bounded_complex (n77_v2_V_open φ)
    (fun t _ ↦ ?_) (fun r ↦ ?_) (fun t ht ↦ ?_)
  · unfold n77_v2_f
    refine Continuous.aestronglyMeasurable ?_
    change Continuous fun r : ℝ ↦ cexp (-(3 * ((r : ℂ) * cexp (φ * I)) ^ 2 / (20 * t))) *
      n77_v2_K j (r * cexp (φ * I)) * cexp (φ * I)
    exact ((Continuous.cexp (by fun_prop)).mul hKc).mul continuous_const
  · intro t ht
    have h20 : (20 : ℂ) * t ≠ 0 := mul_ne_zero (by norm_num) ht.1
    unfold n77_v2_f
    exact (DifferentiableAt.mul (DifferentiableAt.mul (by fun_prop) (differentiableAt_const _))
      (differentiableAt_const _)).differentiableWithinAt
  · obtain ⟨ht0, hre⟩ := ht
    set κ := (cexp (φ * I) ^ 2 / t).re
    have hcont : ContinuousAt (fun y : ℂ ↦ (cexp (φ * I) ^ 2 / y).re) t :=
      continuous_re.continuousAt.comp (continuousAt_const.div continuousAt_id ht0)
    have hev : ∀ᶠ y in 𝓝 t, κ / 2 < (cexp (φ * I) ^ 2 / y).re :=
      hcont.eventually (lt_mem_nhds (by linarith))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨ρ, hρ, fun r ↦ C * Real.exp (-(3 / 40 * κ) * r ^ 2), ?_, fun y hy r ↦ ?_⟩
    · exact ((integrable_exp_neg_mul_sq (by positivity)).const_mul C).integrableOn
    · have hy' := hball y hy
      unfold n77_v2_f
      rw [norm_mul, norm_mul, n77_v2_norm_gauss, Complex.norm_exp_ofReal_mul_I, mul_one,
        show ((r : ℂ) * cexp (φ * I)) ^ 2 / y = ((r ^ 2 : ℝ) : ℂ) * (cexp (φ * I) ^ 2 / y) by
          push_cast; ring, re_ofReal_mul]
      have hg : Real.exp (-(3 / 20 * (r ^ 2 * (cexp (φ * I) ^ 2 / y).re))) ≤
          Real.exp (-(3 / 40 * κ) * r ^ 2) := by
        apply Real.exp_le_exp.2
        have := sq_nonneg r
        nlinarith [mul_le_mul_of_nonneg_left hy'.le this]
      calc _ ≤ Real.exp (-(3 / 40 * κ) * r ^ 2) * C :=
            mul_le_mul hg (hC r) (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := mul_comm _ _

end MockTheta.N77
