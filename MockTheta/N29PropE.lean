module

public import MockTheta.N29Glue
public import MockTheta.N29Bound
public import MockTheta.N28P58
public import QSeries.Analytic.ParamHolo
import Mathlib.Tactic

/-!
# The kernel integrals `I` and `J` across the positive real axis (Proposition E of v30)
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N29

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N28

lemma n29_arg_b_real {a : ℝ} (ha : 0 < a) : arg (z9_b (a : ℂ)) = 0 := by
  rw [n29_b_real ha]; exact arg_ofReal_of_nonneg (Real.sqrt_nonneg _)

/-- Near `a > 0`: the hypotheses hold, `Ψ` is bounded on the whole line `e^{−iδ}ℝ` and the
kernel `1 + e^{2πy/b}` is bounded below there. -/
theorem n29_line_bound {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) :
    ∃ ρ > 0, ∃ C > 0, ∃ K > 0, ∀ x ∈ ball (a : ℂ) ρ, 0 < x.re ∧ c < (x⁻¹).re ∧
      δ < π / 2 - |arg (z9_b x)| ∧ ∀ r : ℝ, ‖n29_Psi x c (r * cexp (-(δ * I)))‖ ≤ C ∧
        K⁻¹ ≤ ‖1 + cexp (2 * π * (r * cexp (-(δ * I))) / z9_b x)‖ := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  set e := cexp (-(δ * I))
  obtain ⟨C, hC, s₀, hev⟩ := n29_bound_neg ha hδ hδ2 hc hc1 hca
  obtain ⟨K, hK, hevK⟩ := n29_kernel_bound ha hδ hδ2
  have hb := n29_b_ne ha'
  have hslit : z9_b (a : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg, n29_arg_b_real ha]; exact ⟨by linarith, hb⟩
  have hargc : ContinuousAt (fun x' ↦ π / 2 - |arg (z9_b x')|) (a : ℂ) :=
    continuousAt_const.sub (((continuousAt_arg hslit).comp
      (n29_differentiableAt_b ha').continuousAt).abs)
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ev1 : ∀ᶠ x' in 𝓝 (a : ℂ), 0 < x'.re :=
    continuousAt_const.eventually_lt continuous_re.continuousAt ha'
  have ev2 : ∀ᶠ x' in 𝓝 (a : ℂ), c < (x'⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp (continuousAt_inv₀ hane))
      hca
  have ev3 : ∀ᶠ x' in 𝓝 (a : ℂ), δ < π / 2 - |arg (z9_b x')| :=
    continuousAt_const.eventually_lt hargc (by rw [n29_arg_b_real ha]; simpa using hδ2)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and
    (hev.and hevK))))
  -- the compact part: a lower bound on `closedBall a (ρ/2) × [−s₀, 0]`
  set S := closedBall (a : ℂ) (ρ / 2) ×ˢ Icc (min (-s₀) 0) 0
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : ∀ x ∈ closedBall (a : ℂ) (ρ / 2), dist x a < ρ := fun x hx ↦
    lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith)
  have hcont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖n29_Psi q.1 c (q.2 * e)‖) S := by
    intro q hq
    obtain ⟨h1, h2, h3, -⟩ := hball (hsub q.1 hq.1)
    have hg := n29_good_line h1 hδ (by linarith) q.2
    have := (n29_continuousAt_Psi h1 hc hc1 h2 hg).comp (f := fun q : ℂ × ℝ ↦ (q.1, q.2 * e))
      (x := q) (by fun_prop)
    exact (continuous_norm.continuousAt.comp this).continuousWithinAt
  have hne : S.Nonempty := ⟨((a : ℂ), 0), mem_closedBall_self (by linarith),
    ⟨min_le_right _ _, le_rfl⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne hcont
  set L := ‖n29_Psi q₀.1 c (q₀.2 * e)‖
  have hL : 0 < L := by
    obtain ⟨h1, h2, h3, -⟩ := hball (hsub q₀.1 hq₀.1)
    exact norm_pos_iff.2 (n29_Psi_ne_zero h1 (n29_good_line h1 hδ (by linarith) q₀.2)
      (n29_good_line_neg h1 hδ (by linarith) q₀.2))
  set L₀ := min L C⁻¹
  have hL₀ : 0 < L₀ := lt_min hL (inv_pos.2 hC)
  refine ⟨ρ / 2, by positivity, C + C ^ 2 / L₀, by positivity, K, hK, fun x hx ↦ ?_⟩
  have hx' : dist x a < ρ := lt_trans (mem_ball.1 hx) (by linarith)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hball hx'
  refine ⟨h1, h2, h3, fun r ↦ ⟨?_, h5 r⟩⟩
  -- lower bound for `s ≤ 0`
  have hlow : ∀ s : ℝ, s ≤ 0 → L₀ ≤ ‖n29_Psi x c (s * e)‖ := by
    intro s hs
    rcases le_or_gt s (-s₀) with hs0 | hs0
    · exact (min_le_right _ _).trans ((h4 s hs).2 hs0)
    · have hm : (x, s) ∈ S := ⟨mem_closedBall.2 (mem_ball.1 hx).le,
        ⟨(min_le_left _ _).trans hs0.le, hs⟩⟩
      have h6 := isMinOn_iff.1 hmin _ hm
      exact (min_le_left _ _).trans h6
  rcases le_or_gt r 0 with hr | hr
  · exact ((h4 r hr).1).trans (by have : 0 ≤ C ^ 2 / L₀ := by positivity
                                  linarith)
  · have hinv := n29_Psi_inversion h1 hc hc1 h2 hδ h3 r
    have hneg : -((r : ℂ) * e) = ((-r : ℝ) : ℂ) * e := by push_cast; ring
    rw [hneg] at hinv
    have hl := hlow (-r) (by linarith)
    have h0 : ‖n29_Psi x c 0‖ ≤ C := by
      have := (h4 0 le_rfl).1; rwa [ofReal_zero, zero_mul] at this
    have hE : ‖cexp (-(π * I * (r * e) ^ 2))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      have : (-(π * I * (r * e) ^ 2)).re = -(π * r ^ 2 * Real.sin (2 * δ)) := by
        have : (r * e) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * cexp (((-(2 * δ)) : ℝ) * I) := by
          simp only [e]; push_cast; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
        rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [neg_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
          Real.sin_neg, Real.cos_neg]
        ring
      rw [this]
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * δ by linarith) (by linarith)
      have : 0 ≤ π * r ^ 2 * Real.sin (2 * δ) := by positivity
      linarith
    have hpos : 0 < ‖n29_Psi x c (((-r : ℝ) : ℂ) * e)‖ := lt_of_lt_of_le hL₀ hl
    have key : ‖n29_Psi x c (r * e)‖ * ‖n29_Psi x c (((-r : ℝ) : ℂ) * e)‖ ≤ C ^ 2 := by
      rw [← norm_mul, hinv, norm_mul, norm_pow]
      calc ‖n29_Psi x c 0‖ ^ 2 * ‖cexp (-(π * I * (r * e) ^ 2))‖ ≤ C ^ 2 * 1 := by
            gcongr
        _ = C ^ 2 := mul_one _
    have : ‖n29_Psi x c (r * e)‖ ≤ C ^ 2 / L₀ := by
      rw [le_div_iff₀ hL₀]
      calc _ ≤ ‖n29_Psi x c (r * e)‖ * ‖n29_Psi x c (((-r : ℝ) : ℂ) * e)‖ :=
            mul_le_mul_of_nonneg_left hl (norm_nonneg _)
        _ ≤ C ^ 2 := key
    linarith

/-! ### The integrands and local holomorphy -/

/-- `g_u(y)·e^{−iδ} = e^{−πiy² + 2πuy}·Ψ(y)·e^{−iδ}` at `y = r·e^{−iδ}`. -/
def n29_gI (x : ℂ) (c δ : ℝ) (u : ℂ) (r : ℝ) : ℂ :=
  cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (r * cexp (-(δ * I)))) *
    n29_Psi x c (r * cexp (-(δ * I))) * cexp (-(δ * I))

/-- The kernel `1/(1 + e^{2πy/b})` at `y = r·e^{−iδ}`. -/
def n29_ker (x : ℂ) (δ : ℝ) (r : ℝ) : ℂ := (1 + cexp (2 * π * (r * cexp (-(δ * I))) / z9_b x))⁻¹

lemma n29_norm_e (δ : ℝ) : ‖cexp (-(δ * I))‖ = 1 := by
  rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

lemma n29_re_sq (r δ : ℝ) :
    (-(π * I * (r * cexp (-(δ * I))) ^ 2)).re = -(π * Real.sin (2 * δ) * r ^ 2) := by
  have : ((r : ℂ) * cexp (-(δ * I))) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * cexp (((-(2 * δ)) : ℝ) * I) := by
    push_cast; rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [neg_re, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    Real.sin_neg, Real.cos_neg]
  ring

lemma n29_norm_gauss (r δ : ℝ) (u : ℂ) :
    ‖cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (r * cexp (-(δ * I))))‖ ≤
      Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + 2 * π * ‖u‖ * |r|) := by
  rw [Complex.norm_exp, add_re, n29_re_sq]
  apply Real.exp_le_exp.2
  have h := re_le_norm (2 * π * u * (r * cexp (-(δ * I))))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, n29_norm_e, Complex.norm_real, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs] at h
  linarith

lemma n29_quad_le {b L t : ℝ} (hb : 0 < b) :
    -(b * t ^ 2) + L * |t| ≤ -(b / 2 * t ^ 2) + L ^ 2 / (2 * b) := by
  have h : 0 ≤ (b * |t| - L) ^ 2 / (2 * b) := by positivity
  have e : (b * |t| - L) ^ 2 / (2 * b) = b / 2 * t ^ 2 - L * |t| + L ^ 2 / (2 * b) := by
    field_simp; rw [← sq_abs t]; ring
  linarith

/-- **Local holomorphy**: near `a > 0`, `∫ g_u(y)·Ψ·h dy` along `e^{−iδ}ℝ` is holomorphic in
`(x, u)`, for a bounded factor `h(x, r)` holomorphic in `x` and continuous in `r`. -/
theorem n29_holo_local {a δ c ρ C K : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) {h : ℂ → ℝ → ℂ}
    (hball : ∀ x ∈ ball (a : ℂ) ρ, 0 < x.re ∧ c < (x⁻¹).re ∧ δ < π / 2 - |arg (z9_b x)| ∧
      ∀ r : ℝ, ‖n29_Psi x c (r * cexp (-(δ * I)))‖ ≤ C)
    (hh : ∀ x ∈ ball (a : ℂ) ρ, ∀ r, DifferentiableAt ℂ (fun x' ↦ h x' r) x)
    (hhc : ∀ x ∈ ball (a : ℂ) ρ, Continuous (h x))
    (hhb : ∀ x ∈ ball (a : ℂ) ρ, ∀ r, ‖h x r‖ ≤ K) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r, n29_gI p.1 c δ p.2 r * h p.1 r)
      (ball (a : ℂ) ρ ×ˢ univ) := by
  have hpi := Real.pi_pos
  set e := cexp (-(δ * I))
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * δ by linarith) (by linarith)
  have hPsi_cont : ∀ x ∈ ball (a : ℂ) ρ, Continuous (fun r : ℝ ↦ n29_Psi x c (r * e)) := by
    intro x hx
    obtain ⟨h1, h2, h3, -⟩ := hball x hx
    refine continuous_iff_continuousAt.2 fun r ↦ ?_
    have hg := n29_good_line h1 hδ (by linarith) r
    exact (n29_continuousAt_Psi h1 hc hc1 h2 hg).comp (f := fun r : ℝ ↦ (x, (r : ℂ) * e))
      (x := r) (by fun_prop)
  refine differentiableOn_integral_of_locally_bounded (isOpen_ball.prod isOpen_univ) ?_ ?_ ?_
  · rintro ⟨x, u⟩ ⟨hx, -⟩
    refine Continuous.aestronglyMeasurable ?_
    simp only [n29_gI]
    exact ((by fun_prop : Continuous fun r : ℝ ↦ cexp (-(π * I * (r * e) ^ 2) +
      2 * π * u * (r * e))).mul (hPsi_cont x hx)).mul continuous_const |>.mul (hhc x hx)
  · intro r
    rintro ⟨x, u⟩ ⟨hx, -⟩
    obtain ⟨h1, h2, h3, -⟩ := hball x hx
    have hg := n29_good_line h1 hδ (by linarith) r
    have hP := (n29_differentiableAt_Psi h1 hc hc1 h2 hg).comp (x, u)
      (f := fun p : ℂ × ℂ ↦ (p.1, (r : ℂ) * e)) (by fun_prop)
    have hH := (hh x hx r).comp (x, u) (f := fun p : ℂ × ℂ ↦ p.1) differentiableAt_fst
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [n29_gI]
    exact (((by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ cexp (-(π * I * (r * e) ^ 2) +
      2 * π * p.2 * (r * e))) (x, u)).mul hP).mul (differentiableAt_const _)).mul hH
  · rintro ⟨x, u⟩ ⟨hx, -⟩
    have hd : 0 < ρ - dist x a := by rw [mem_ball] at hx; linarith
    set b := π * Real.sin (2 * δ)
    have hb : 0 < b := by positivity
    set L := 2 * π * (‖u‖ + 1)
    have hC : 0 ≤ C := (norm_nonneg _).trans ((hball x hx).2.2.2 0)
    have hK : 0 ≤ K := (norm_nonneg _).trans (hhb x hx 0)
    refine ⟨min (ρ - dist x a) 1, lt_min hd one_pos,
      fun t ↦ C * K * Real.exp (L ^ 2 / (2 * b)) * Real.exp (-(b / 2) * t ^ 2), ?_, ?_⟩
    · exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    · rintro ⟨x', u'⟩ hy t
      have hy' := mem_ball.1 hy
      have hx' : x' ∈ ball (a : ℂ) ρ := by
        rw [mem_ball]
        have h1 : dist x' x < ρ - dist x a := by
          refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hy' (min_le_left _ _))
          exact le_of_eq_of_le rfl (by simp [Prod.dist_eq])
        linarith [dist_triangle x' x a]
      have hu' : ‖u'‖ ≤ ‖u‖ + 1 := by
        have h1 : dist u' u < 1 := by
          refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hy' (min_le_right _ _))
          simp [Prod.dist_eq]
        have := norm_le_norm_add_norm_sub' u' u
        rw [← dist_eq_norm] at this
        linarith
      simp only [n29_gI]
      rw [norm_mul, norm_mul, norm_mul, n29_norm_e, mul_one]
      have hG := n29_norm_gauss t δ u'
      have hG2 : Real.exp (-(π * Real.sin (2 * δ) * t ^ 2) + 2 * π * ‖u'‖ * |t|) ≤
          Real.exp (L ^ 2 / (2 * b)) * Real.exp (-(b / 2) * t ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2
        have := n29_quad_le (b := b) (L := L) (t := t) hb
        have : 2 * π * ‖u'‖ * |t| ≤ L * |t| :=
          mul_le_mul_of_nonneg_right (by simp only [L]; nlinarith) (abs_nonneg t)
        simp only [b] at *; nlinarith
      have hP := (hball x' hx').2.2.2 t
      have hH := hhb x' hx' t
      calc _ ≤ (Real.exp (L ^ 2 / (2 * b)) * Real.exp (-(b / 2) * t ^ 2)) * C * K := by
            gcongr; exact hG.trans hG2
        _ = _ := by ring

/-! ### Gluing with the integrals above and below the axis -/

lemma n29_e_ne (δ : ℝ) : cexp (-(δ * I)) ≠ 0 := Complex.exp_ne_zero _

lemma n29_im_inv_pos {x : ℂ} (hx : x.im < 0) : 0 < (x⁻¹).im := by
  rw [inv_im]; exact div_pos (by linarith) (normSq_pos.2 fun h ↦ by rw [h] at hx; simp at hx)

theorem n29_glue_I_upper {x : ℂ} {c δ : ℝ} (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (u : ℂ) :
    n21_I x δ u = ∫ r, n29_gI x c δ u r * 1 := by
  unfold n21_I
  refine integral_congr_ae ?_
  filter_upwards [n29_ae_N_ne_zero hxi (n29_e_ne δ)] with r hr
  rw [n21_g, div_eq_mul_inv, n29_inv_Phi_upper hxi hx hc hc1 hcx hr, n29_gI, mul_one]

theorem n29_glue_I_lower {x : ℂ} {c δ : ℝ} (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (u : ℂ) :
    n21_I x⁻¹ δ u = ∫ r, n29_gI x c δ u r * 1 := by
  unfold n21_I
  refine integral_congr_ae ?_
  filter_upwards [n29_ae_N_ne_zero (n29_im_inv_pos hxi) (n29_e_ne δ)] with r hr
  rw [n21_g, div_eq_mul_inv, n29_inv_Phi_lower hxi hx hc hc1 hcx hr, n29_gI, mul_one]

theorem n29_glue_J_upper {x : ℂ} {c δ : ℝ} (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (u : ℂ) :
    n21_J x δ u = ∫ r, n29_gI x c δ u r * n29_ker x δ r := by
  unfold n21_J
  refine integral_congr_ae ?_
  filter_upwards [n29_ae_N_ne_zero hxi (n29_e_ne δ)] with r hr
  rw [div_eq_mul_inv _ (1 + _), n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _),
    n29_inv_Phi_upper hxi hx hc hc1 hcx hr, n29_gI, n29_ker, n21_w]
  ring_nf

theorem n29_glue_J_lower {x : ℂ} {c δ : ℝ} (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (u : ℂ) :
    n28_Jline x 1 δ 0 u = ∫ r, n29_gI x c δ u r * n29_ker x δ r := by
  unfold n28_Jline
  refine integral_congr_ae ?_
  filter_upwards [n29_ae_N_ne_zero (n29_im_inv_pos hxi) (n29_e_ne δ)] with r hr
  have e1 : cexp (-(δ * I)) * (r + (0 : ℝ) * I) = r * cexp (-(δ * I)) := by push_cast; ring
  rw [e1, div_one, div_eq_mul_inv _ (1 + _), n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _),
    n29_inv_Phi_lower hxi hx hc hc1 hcx hr, n29_gI, n29_ker, n29_b_inv hx]
  ring_nf

/-! ### The glued functions -/

/-- A contour height valid at `x`: `c(x) = min(1, Re(1/x))/2`. -/
def n29_c (x : ℂ) : ℝ := min 1 (x⁻¹).re / 2

lemma n29_c_valid {x : ℂ} (h : 0 < (x⁻¹).re) : 0 < n29_c x ∧ n29_c x < 1 ∧ n29_c x < (x⁻¹).re := by
  have h1 : 0 < min 1 (x⁻¹).re := lt_min one_pos h
  have h2 := min_le_left 1 (x⁻¹).re
  have h3 := min_le_right 1 (x⁻¹).re
  refine ⟨by unfold n29_c; positivity, ?_, ?_⟩ <;> unfold n29_c <;> linarith

/-- The continuation of `I(u)`: `n21_I x δ u` above the axis, `n21_I x⁻¹ δ u` below it, and the
integral of `e^{−πiy²+2πuy}·Ψ(y)` along `e^{−iδ}ℝ` on it. -/
def n29_FI (δ : ℝ) (x u : ℂ) : ℂ :=
  if 0 < x.im then n21_I x δ u else if x.im < 0 then n21_I x⁻¹ δ u
  else ∫ r, n29_gI x (n29_c x) δ u r * 1

/-- The continuation of `J(u)`: `n21_J x δ u` above the axis, `n28_Jline x 1 δ 0 u` below it
(the kernel integral at the modulus `1/x`, kernel `1/(1 + e^{2πy/b})`), and the integral of
`e^{−πiy²+2πuy}·Ψ(y)/(1 + e^{2πy/b})` along `e^{−iδ}ℝ` on it. -/
def n29_FJ (δ : ℝ) (x u : ℂ) : ℂ :=
  if 0 < x.im then n21_J x δ u else if x.im < 0 then n28_Jline x 1 δ 0 u
  else ∫ r, n29_gI x (n29_c x) δ u r * n29_ker x δ r

/-- Near `a > 0` both local integrals are holomorphic in `(x, u)`. -/
theorem n29_pre {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) :
    ∃ ρ > 0, (∀ x ∈ ball (a : ℂ) ρ, 0 < x.re ∧ c < (x⁻¹).re) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r, n29_gI p.1 c δ p.2 r * 1)
        (ball (a : ℂ) ρ ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r, n29_gI p.1 c δ p.2 r * n29_ker p.1 δ r)
        (ball (a : ℂ) ρ ×ˢ univ) := by
  obtain ⟨ρ, hρ, C, hC, K, hK, hb⟩ := n29_line_bound ha hδ hδ2 hc hc1 hca
  have hb' : ∀ x ∈ ball (a : ℂ) ρ, 0 < x.re ∧ c < (x⁻¹).re ∧ δ < π / 2 - |arg (z9_b x)| ∧
      ∀ r : ℝ, ‖n29_Psi x c (r * cexp (-(δ * I)))‖ ≤ C := fun x hx ↦
    ⟨(hb x hx).1, (hb x hx).2.1, (hb x hx).2.2.1, fun r ↦ ((hb x hx).2.2.2 r).1⟩
  have hden : ∀ x ∈ ball (a : ℂ) ρ, ∀ r : ℝ,
      1 + cexp (2 * π * (r * cexp (-(δ * I))) / z9_b x) ≠ 0 := fun x hx r h0 ↦ by
    have := ((hb x hx).2.2.2 r).2
    rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hK))
  refine ⟨ρ, hρ, fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2.1⟩, ?_, ?_⟩
  · exact n29_holo_local (K := 1) hδ hδ2 hc hc1 hb' (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by simp)
  · refine n29_holo_local (K := K) (h := fun x r ↦ n29_ker x δ r) hδ hδ2 hc hc1 hb'
      (fun x hx r ↦ ?_) (fun x hx ↦ ?_) (fun x hx r ↦ ?_)
    · show DifferentiableAt ℂ (fun x' ↦ n29_ker x' δ r) x
      have hbx := n29_differentiableAt_b (hb x hx).1
      have hb0 := n29_b_ne (hb x hx).1
      unfold n29_ker
      refine ((differentiableAt_const _).add (DifferentiableAt.cexp
        ((differentiableAt_const _).div hbx hb0))).inv (hden x hx r)
    · show Continuous (fun r ↦ n29_ker x δ r)
      unfold n29_ker
      refine Continuous.inv₀ (by fun_prop) (hden x hx)
    · show ‖n29_ker x δ r‖ ≤ K
      rw [n29_ker, norm_inv]
      have := ((hb x hx).2.2.2 r).2
      calc _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hK) this
        _ = K := inv_inv K

/-- Two functions continuous at a real point that agree above the axis near it agree there. -/
lemma n29_eq_of_upper {f g : ℂ → ℂ} {x₀ : ℂ} (hx₀ : x₀.im = 0) (hf : ContinuousAt f x₀)
    (hg : ContinuousAt g x₀)
    (h : ∀ᶠ x in 𝓝 x₀, 0 < x.im → f x = g x) :
    f x₀ = g x₀ := by
  have hne : (𝓝[{z : ℂ | 0 < z.im}] x₀).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_setOfPred_lt_im]; exact hx₀.ge
  have h1 := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.im}))
  have h2 := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.im}))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with x hx hx'
  exact (hx hx').symm

lemma n29_real_of_im {x : ℂ} (h : x.im = 0) : x = ((x.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [h]

lemma n29_inv_re_real {a : ℝ} (ha : 0 < a) : 0 < ((a : ℂ)⁻¹).re := by
  rw [← ofReal_inv, ofReal_re]; exact inv_pos.2 ha

/-- Near `a > 0` the glued functions are the local integrals with the fixed height `c(a)`. -/
theorem n29_local {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ ρ > 0,
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r, n29_gI p.1 (n29_c a) δ p.2 r * 1)
        (ball (a : ℂ) ρ ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∫ r, n29_gI p.1 (n29_c a) δ p.2 r * n29_ker p.1 δ r)
        (ball (a : ℂ) ρ ×ˢ univ) ∧
      ∀ x ∈ ball (a : ℂ) ρ, ∀ u,
        n29_FI δ x u = ∫ r, n29_gI x (n29_c a) δ u r * 1 ∧
        n29_FJ δ x u = ∫ r, n29_gI x (n29_c a) δ u r * n29_ker x δ r := by
  obtain ⟨hc, hc1, hca⟩ := n29_c_valid (n29_inv_re_real ha)
  obtain ⟨ρ, hρ, hval, hdI, hdJ⟩ := n29_pre ha hδ hδ2 hc hc1 hca
  refine ⟨ρ, hρ, hdI, hdJ, fun x hxB u ↦ ?_⟩
  obtain ⟨hx, hcx⟩ := hval x hxB
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · simp only [n29_FI, n29_FJ, if_neg (not_lt.2 hi.le), if_pos hi]
    exact ⟨n29_glue_I_lower hi hx hc hc1 hcx u, n29_glue_J_lower hi hx hc hc1 hcx u⟩
  · -- a real point: compare the heights `c(x)` and `c(a)` by continuity from above
    have hx' := n29_real_of_im hi
    set a' := x.re
    have ha' : 0 < a' := hx
    obtain ⟨hc', hc1', hca'⟩ := n29_c_valid (n29_inv_re_real ha')
    obtain ⟨ρ', hρ', hval', hdI', hdJ'⟩ := n29_pre ha' hδ hδ2 hc' hc1' hca'
    have hxb' : x ∈ ball (a' : ℂ) ρ' := by rw [← hx']; exact mem_ball_self hρ'
    have hcxa : n29_c x = n29_c (a' : ℂ) := by rw [← hx']
    simp only [n29_FI, n29_FJ, if_neg (lt_irrefl _), hi, hcxa]
    have hn : ball (a : ℂ) ρ ∩ ball (a' : ℂ) ρ' ∈ 𝓝 x :=
      inter_mem (isOpen_ball.mem_nhds hxB) (isOpen_ball.mem_nhds hxb')
    have cont : ∀ {G : ℂ × ℂ → ℂ} {V : Set ℂ}, DifferentiableOn ℂ G (V ×ˢ univ) → IsOpen V →
        x ∈ V → ContinuousAt (fun x' ↦ G (x', u)) x := fun hG hV hxV ↦
      ((hG.differentiableAt ((hV.prod isOpen_univ).mem_nhds ⟨hxV, mem_univ u⟩)).continuousAt).comp
        (f := fun x' ↦ (x', u)) (by fun_prop)
    constructor
    · refine n29_eq_of_upper (f := fun x' ↦ ∫ r, n29_gI x' (n29_c (a' : ℂ)) δ u r * 1)
        (g := fun x' ↦ ∫ r, n29_gI x' (n29_c a) δ u r * 1) hi
        (cont hdI' isOpen_ball hxb') (cont hdI isOpen_ball hxB) ?_
      filter_upwards [hn] with x' hx'' hpos
      obtain ⟨h1, h2⟩ := hval x' hx''.1
      obtain ⟨-, h2'⟩ := hval' x' hx''.2
      exact (n29_glue_I_upper hpos h1 hc' hc1' h2' u).symm.trans
        (n29_glue_I_upper hpos h1 hc hc1 h2 u)
    · refine n29_eq_of_upper
        (f := fun x' ↦ ∫ r, n29_gI x' (n29_c (a' : ℂ)) δ u r * n29_ker x' δ r)
        (g := fun x' ↦ ∫ r, n29_gI x' (n29_c a) δ u r * n29_ker x' δ r) hi
        (cont hdJ' isOpen_ball hxb') (cont hdJ isOpen_ball hxB) ?_
      filter_upwards [hn] with x' hx'' hpos
      obtain ⟨h1, h2⟩ := hval x' hx''.1
      obtain ⟨-, h2'⟩ := hval' x' hx''.2
      exact (n29_glue_J_upper hpos h1 hc' hc1' h2' u).symm.trans
        (n29_glue_J_upper hpos h1 hc hc1 h2 u)
  · simp only [n29_FI, n29_FJ, if_pos hi]
    exact ⟨n29_glue_I_upper hi hx hc hc1 hcx u, n29_glue_J_upper hi hx hc hc1 hcx u⟩

/-- **Proposition E of v30 across the positive real axis.** For `0 < δ < π/2` there is an open
neighbourhood `U` of `(0, ∞)` on which `I(u)` and `J(u)` along `e^{−iδ}ℝ` — `n21_I x δ u`,
`n21_J x δ u` for `Im x > 0` and `n21_I x⁻¹ δ u`, `n28_Jline x 1 δ 0 u` for `Im x < 0` — are
restrictions of functions holomorphic in `(x, u)` on `U × ℂ`.

Scope: Proposition E near the positive real axis. `x` runs through a neighbourhood `U` of
`(0, ∞)` (not the whole cut plane), `δ ∈ (0, π/2)` is fixed (every such `δ` is admissible near
the axis), and the integrals below the axis are those at the modulus `1/x` (`Φ_b = Φ_{1/b}`;
the kernel of `J` is `1/(1 + e^{2πy/b})`, `b = √x`, written with `√(1/x) = 1/b` as in
`n28_Jline`). On the axis the functions are the integrals of `e^{−πiy²+2πuy}·Ψ(y)` with `Ψ` the
continuation of `1/Φ_b` built from Faddeev's integral (`n29_Psi`). The independence of `δ`,
absolute convergence on the whole cut plane and the consequences for `𝐒` are not formalised.
[formalises: v30 Proposition E (across the positive real axis)] -/
theorem n29_propE {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ U : Set ℂ, IsOpen U ∧ (∀ a : ℝ, 0 < a → (a : ℂ) ∈ U) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FI δ p.1 p.2) (U ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FJ δ p.1 p.2) (U ×ˢ univ) ∧
      ∀ x ∈ U, ∀ u : ℂ,
        (0 < x.im → n29_FI δ x u = n21_I x δ u ∧ n29_FJ δ x u = n21_J x δ u) ∧
        (x.im < 0 → n29_FI δ x u = n21_I x⁻¹ δ u ∧ n29_FJ δ x u = n28_Jline x 1 δ 0 u) := by
  choose ρ hρ hdI hdJ heq using fun a : {a : ℝ // 0 < a} ↦ n29_local a.2 hδ hδ2
  refine ⟨⋃ a : {a : ℝ // 0 < a}, ball (a : ℂ) (ρ a), isOpen_iUnion fun _ ↦ isOpen_ball,
    fun a ha ↦ mem_iUnion.2 ⟨⟨a, ha⟩, mem_ball_self (hρ _)⟩, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨hx, -⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    have hn : ball (a : ℂ) (ρ a) ×ˢ univ ∈ 𝓝 (x, u) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨ha, mem_univ u⟩
    refine (((hdI a).differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with p hp
    exact (heq a p.1 hp.1 p.2).1
  · rintro ⟨x, u⟩ ⟨hx, -⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    have hn : ball (a : ℂ) (ρ a) ×ˢ univ ∈ 𝓝 (x, u) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨ha, mem_univ u⟩
    refine (((hdJ a).differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with p hp
    exact (heq a p.1 hp.1 p.2).2
  · intro x _ u
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · simp only [n29_FI, n29_FJ, if_pos hi, and_self]
    · simp only [n29_FI, n29_FJ, if_neg (not_lt.2 hi.le), if_pos hi, and_self]

end MockTheta.N29
