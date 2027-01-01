module

public import MockTheta.N75C2Zeros
public import MockTheta.Z6P240bc
public import MockTheta.N48FP245
public import QSeries.Analytic.ProperLocalInverse
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Tactic

/-!
# v222 Lemma P281 (b): the coordinate `𝗌` on `G′` and its inverse on `|𝗌|²/2 < 0.482`

As `N71BMorse` (v212 Lemma P248) with `G′ = (−1.54, 0.75) × (−1.4, 1.2)` and `ρ′ = 0.482`:
`2f = 𝗌²` with `𝗌` holomorphic on the convex `G′` (`f` has in `Ḡ′` only the zero `x₀`,
`N75C2Zeros`), `𝗌′ ≠ 0` (`f′ ≠ 0` off `x₀`, `n71_b_fD_ne`), `𝗌(x₀) = 0`, `𝗌′(x₀) = c`,
`c² = f″(x₀)`. On `E = {w ∈ G′ : |f(w)| < 0.482}`, `𝗌` is proper onto `|𝗌| < (2·0.482)^{1/2}`
(as `|f| ≥ 0.482` on `∂G′`), and `E` is connected (maximum principle for `1/f`); the covering
lemma `QSeries.Analytic.pli_exists_inverse_conn` gives the inverse `u`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N71

/-! ### The rectangle -/

lemma n75_c2_isOpen_G : IsOpen n75_c2_G := by
  have h1 : IsOpen {u : ℂ | -1.54 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {u : ℂ | u.re < 0.75} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {u : ℂ | -1.4 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {u : ℂ | u.im < 1.2} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma n75_c2_convex_G : Convex ℝ n75_c2_G := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  simp only [n75_c2_G, mem_setOf_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.re + 1.54),
      mul_nonneg hb (by linarith : 0 ≤ y.re + 1.54)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 0.75 - x.re),
      mul_nonneg hb (by linarith : 0 ≤ 0.75 - y.re)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.im + 1.4),
      mul_nonneg hb (by linarith : 0 ≤ y.im + 1.4)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1.2 - x.im),
      mul_nonneg hb (by linarith : 0 ≤ 1.2 - y.im)]

lemma n75_c2_x0_mem : n71_b_x0 ∈ n75_c2_G := by
  have := Real.pi_gt_d2; have := Real.pi_lt_d2
  simp only [n75_c2_G, n71_b_x0, mem_setOf_eq, ofReal_re, ofReal_im]
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

lemma n75_c2_simply_G : IsSimplyConnected n75_c2_G := by
  have := n75_c2_convex_G.contractibleSpace ⟨n71_b_x0, n75_c2_x0_mem⟩
  change SimplyConnectedSpace n75_c2_G
  infer_instance

lemma n75_c2_G_sub {u : ℂ} (hu : u ∈ n75_c2_G) : u ∈ n75_c2_Gbar :=
  ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩

lemma n75_c2_Gbar_strip {u : ℂ} (hu : u ∈ n75_c2_Gbar) : u ∈ n71_b_strip := by
  have := Real.pi_gt_d2
  exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩

lemma n75_c2_isCompact_Gbar : IsCompact n75_c2_Gbar := by
  have hc : IsClosed n75_c2_Gbar :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hc ((isBounded_closedBall (x := (0 : ℂ))
    (r := 3)).subset fun u hu ↦ ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
  have := abs_le.2 (⟨by linarith, by linarith⟩ : -1.54 ≤ u.re ∧ u.re ≤ 1.54)
  have := abs_le.2 (⟨by linarith, by linarith⟩ : -1.4 ≤ u.im ∧ u.im ≤ 1.4)
  linarith

lemma n75_c2_continuousOn_fi : ContinuousOn n71_fi n75_c2_Gbar :=
  n71_b_differentiableOn_fi.continuousOn.mono fun _ hu ↦ n75_c2_Gbar_strip hu

lemma n75_c2_differentiableOn_G : DifferentiableOn ℂ n71_fi n75_c2_G :=
  n71_b_differentiableOn_fi.mono fun _ hu ↦ n75_c2_Gbar_strip (n75_c2_G_sub hu)

/-! ### `2f/(u − x₀)²` -/

/-- `2f(u)/(u − x₀)²`, extended to `u = x₀` (by `dslope` twice). -/
def n75_c2_g (w : ℂ) : ℂ := 2 * dslope (dslope n71_fi n71_b_x0) n71_b_x0 w

lemma n75_c2_G_nhds : n75_c2_G ∈ 𝓝 n71_b_x0 := n75_c2_isOpen_G.mem_nhds n75_c2_x0_mem

lemma n75_c2_D1_diff : DifferentiableOn ℂ (dslope n71_fi n71_b_x0) n75_c2_G :=
  (differentiableOn_dslope n75_c2_G_nhds).2 n75_c2_differentiableOn_G

lemma n75_c2_g_diff : DifferentiableOn ℂ n75_c2_g n75_c2_G :=
  ((differentiableOn_dslope n75_c2_G_nhds).2 n75_c2_D1_diff).const_mul 2

lemma n75_c2_D1_x0 : dslope n71_fi n71_b_x0 n71_b_x0 = 0 := by
  rw [dslope_same, (n71_b_hasDerivAt_fi (n75_c2_Gbar_strip (n75_c2_G_sub n75_c2_x0_mem))).deriv,
    n71_b_fD_zero_x0]

lemma n75_c2_fi_eq (w : ℂ) : 2 * n71_fi w = (w - n71_b_x0) ^ 2 * n75_c2_g w := by
  have e1 := sub_smul_dslope n71_fi n71_b_x0 w
  have e2 := sub_smul_dslope (dslope n71_fi n71_b_x0) n71_b_x0 w
  rw [smul_eq_mul, n71_b_fi_zero_x0, sub_zero] at e1
  rw [smul_eq_mul, n75_c2_D1_x0, sub_zero] at e2
  rw [n75_c2_g, ← e1, ← e2]; ring

lemma n75_c2_g_x0 : n75_c2_g n71_b_x0 = V211.cc ^ 2 := by
  set D1 := dslope n71_fi n71_b_x0
  have hG := n75_c2_isOpen_G
  have hD1 := n75_c2_D1_diff
  -- `f′ = D1 + (w − x₀)·D1′` on `G′`
  have hev : n71_b_fD =ᶠ[𝓝 n71_b_x0] fun w ↦ D1 w + (w - n71_b_x0) * deriv D1 w := by
    filter_upwards [n75_c2_G_nhds] with w hw
    have hd := (hD1.differentiableAt (hG.mem_nhds hw)).hasDerivAt
    have h1 : HasDerivAt n71_fi (1 * D1 w + (w - n71_b_x0) * deriv D1 w) w := by
      have := ((hasDerivAt_id w).sub_const n71_b_x0).mul hd
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      have e := sub_smul_dslope n71_fi n71_b_x0 z
      rw [smul_eq_mul, n71_b_fi_zero_x0, sub_zero] at e
      simp only [id, D1]; exact e.symm
    rw [one_mul] at h1
    exact (n71_b_hasDerivAt_fi (n75_c2_Gbar_strip (n75_c2_G_sub hw))).unique h1
  have hdd : DifferentiableAt ℂ (deriv D1) n71_b_x0 :=
    (hD1.deriv hG).differentiableAt n75_c2_G_nhds
  have h2 : HasDerivAt (fun w ↦ D1 w + (w - n71_b_x0) * deriv D1 w)
      (deriv D1 n71_b_x0 + (1 * deriv D1 n71_b_x0 + (n71_b_x0 - n71_b_x0) *
        deriv (deriv D1) n71_b_x0)) n71_b_x0 :=
    (hD1.differentiableAt n75_c2_G_nhds).hasDerivAt.add
      (((hasDerivAt_id _).sub_const n71_b_x0).mul hdd.hasDerivAt)
  have h3 := n71_b_f2_x0.unique (h2.congr_of_eventuallyEq hev)
  rw [n75_c2_g, dslope_same, V211.cc_sq, V211.F2_zero, h3]; ring

lemma n75_c2_g_ne {w : ℂ} (hw : w ∈ n75_c2_G) : n75_c2_g w ≠ 0 := by
  rcases eq_or_ne w n71_b_x0 with rfl | hne
  · rw [n75_c2_g_x0]; exact pow_ne_zero 2 V211.cc_ne
  · intro h
    have := n75_c2_fi_eq w
    rw [h, mul_zero] at this
    exact hne ((n75_c2_zero_iff (n75_c2_G_sub hw)).1 (by linear_combination this / 2))

/-! ### The function `σ` -/

/-- A holomorphic `σ` on `G′` with `σ² = 2f`, `σ(x₀) = 0`, `σ′(x₀) = c`. -/
theorem n75_c2_sigma : ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n75_c2_G ∧
    (∀ w, σ w ^ 2 = 2 * n71_fi w) ∧ σ n71_b_x0 = 0 ∧ HasDerivAt σ V211.cc n71_b_x0 := by
  have hgc : ContinuousOn n75_c2_g n75_c2_G := n75_c2_g_diff.continuousOn
  obtain ⟨h, hhc, hsq⟩ := Complex.exists_continuousOn_pow_eq n75_c2_simply_G n75_c2_isOpen_G hgc
    (fun ⟨w, hw, h0⟩ ↦ n75_c2_g_ne hw h0) two_ne_zero
  have hh0 : ∀ w ∈ n75_c2_G, h w ≠ 0 := fun w hw h0 ↦
    n75_c2_g_ne hw (by rw [← hsq, h0]; ring)
  have hhd : ∀ w ∈ n75_c2_G, HasDerivAt h (deriv n75_c2_g w / (2 * h w)) w := fun w hw ↦
    Z6.z6_sqrt_hasDerivAt (n75_c2_g_diff.differentiableAt (n75_c2_isOpen_G.mem_nhds hw)).hasDerivAt
      (hhc.continuousAt (n75_c2_isOpen_G.mem_nhds hw)) (Eventually.of_forall hsq) (hh0 w hw)
  set k := h n71_b_x0
  have hk2 : k ^ 2 = V211.cc ^ 2 := by rw [hsq, n75_c2_g_x0]
  have hk0 : k ≠ 0 := hh0 _ n75_c2_x0_mem
  set ε := V211.cc / k
  have hε2 : ε ^ 2 = 1 := by simp only [ε]; rw [div_pow, ← hk2, div_self (pow_ne_zero 2 hk0)]
  refine ⟨fun w ↦ ε * ((w - n71_b_x0) * h w), fun w hw ↦ ?_, fun w ↦ ?_, by simp, ?_⟩
  · exact (((hasDerivAt_id w).sub_const n71_b_x0).mul (hhd w hw)).differentiableAt.const_mul ε
      |>.differentiableWithinAt
  · have e : (ε * ((w - n71_b_x0) * h w)) ^ 2 = ε ^ 2 * ((w - n71_b_x0) ^ 2 * h w ^ 2) := by ring
    rw [e, hε2, hsq, n75_c2_fi_eq]; ring
  · have := (((hasDerivAt_id n71_b_x0).sub_const n71_b_x0).mul (hhd _ n75_c2_x0_mem)).const_mul ε
    refine this.congr_deriv ?_
    simp only [id, sub_self, zero_mul, add_zero, one_mul, ε, k]
    exact div_mul_cancel₀ _ hk0

/-- A choice of `σ`. -/
def n75_c2_sg : ℂ → ℂ := n75_c2_sigma.choose

lemma n75_c2_sg_diff : DifferentiableOn ℂ n75_c2_sg n75_c2_G := n75_c2_sigma.choose_spec.1
lemma n75_c2_sg_sq (w : ℂ) : n75_c2_sg w ^ 2 = 2 * n71_fi w := n75_c2_sigma.choose_spec.2.1 w
lemma n75_c2_sg_x0 : n75_c2_sg n71_b_x0 = 0 := n75_c2_sigma.choose_spec.2.2.1
lemma n75_c2_sg_d0 : HasDerivAt n75_c2_sg V211.cc n71_b_x0 := n75_c2_sigma.choose_spec.2.2.2

lemma n75_c2_sg_norm (w : ℂ) : ‖n75_c2_sg w‖ ^ 2 = 2 * ‖n71_fi w‖ := by
  rw [← norm_pow, n75_c2_sg_sq, norm_mul]; norm_num

lemma n75_c2_sg_deriv_ne {w : ℂ} (hw : w ∈ n75_c2_G) : deriv n75_c2_sg w ≠ 0 := by
  rcases eq_or_ne w n71_b_x0 with rfl | hne
  · rw [n75_c2_sg_d0.deriv]; exact V211.cc_ne
  intro h0
  have hd := (n75_c2_sg_diff.differentiableAt (n75_c2_isOpen_G.mem_nhds hw)).hasDerivAt
  have h1 : HasDerivAt (fun w ↦ n75_c2_sg w ^ 2) (2 * n71_b_fD w) w := by
    have e : (fun w ↦ n75_c2_sg w ^ 2) = fun w ↦ 2 * n71_fi w := funext n75_c2_sg_sq
    rw [e]; exact (n71_b_hasDerivAt_fi (n75_c2_Gbar_strip (n75_c2_G_sub hw))).const_mul 2
  have h2 := (hd.pow 2).unique h1
  rw [h0, mul_zero] at h2
  have := Real.pi_gt_d2
  exact n71_b_fD_ne (by linarith [hw.1]) (by linarith [hw.2.1]) hne
    (by linear_combination -h2 / 2)

/-! ### The set `E` -/

/-- `ρ′ = 0.482`. -/
def n75_c2_rho : ℝ := 0.482

/-- `E = {w ∈ G′ : |f(w)| < ρ′}`. -/
def n75_c2_E : Set ℂ := n75_c2_G ∩ (fun w ↦ ‖n71_fi w‖) ⁻¹' Iio n75_c2_rho

lemma n75_c2_isOpen_E : IsOpen n75_c2_E :=
  (n75_c2_differentiableOn_G.continuousOn.norm).isOpen_inter_preimage n75_c2_isOpen_G isOpen_Iio

lemma n75_c2_x0_E : n71_b_x0 ∈ n75_c2_E := by
  refine ⟨n75_c2_x0_mem, ?_⟩
  simp only [mem_preimage, mem_Iio, n71_b_fi_zero_x0, norm_zero, n75_c2_rho]; norm_num

lemma n75_c2_sg_maps : MapsTo n75_c2_sg n75_c2_E (ball 0 (√(2 * n75_c2_rho))) := fun w hw ↦ by
  rw [mem_ball_zero_iff]
  have h := n75_c2_sg_norm w
  have h2 : ‖n71_fi w‖ < n75_c2_rho := hw.2
  rw [← Real.sqrt_sq (norm_nonneg (n75_c2_sg w)), h]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

lemma n75_c2_proper {r : ℝ} (hr : r < √(2 * n75_c2_rho)) :
    IsCompact (n75_c2_E ∩ n75_c2_sg ⁻¹' closedBall 0 r) := by
  rcases lt_or_ge r 0 with h0 | h0
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    have := mem_closedBall_zero_iff.1 hw.2
    linarith [norm_nonneg (n75_c2_sg w)]
  have hr2 : r ^ 2 < 2 * n75_c2_rho := by
    have := (Real.lt_sqrt h0).1 hr; linarith
  have e : n75_c2_E ∩ n75_c2_sg ⁻¹' closedBall 0 r =
      n75_c2_Gbar ∩ (fun w ↦ ‖n71_fi w‖) ⁻¹' Iic (r ^ 2 / 2) := by
    ext w
    simp only [n75_c2_E, mem_inter_iff, mem_preimage, mem_Iio, mem_Iic, mem_closedBall_zero_iff]
    have hn := n75_c2_sg_norm w
    constructor
    · rintro ⟨⟨hG, -⟩, hs⟩
      refine ⟨n75_c2_G_sub hG, ?_⟩
      have : ‖n75_c2_sg w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      linarith
    · rintro ⟨hG, hf⟩
      have hlt : ‖n71_fi w‖ < 0.482 := by simp only [n75_c2_rho] at hr2; linarith
      have hGi : w ∈ n75_c2_G := by
        by_contra hn'
        exact absurd (n75_c2_bdry hG hn') (not_le.2 hlt)
      refine ⟨⟨hGi, by simp only [n75_c2_rho] at hr2 ⊢; linarith⟩, ?_⟩
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 (by linarith)
  rw [e]
  exact n75_c2_isCompact_Gbar.of_isClosed_subset
    ((n75_c2_continuousOn_fi.norm).preimage_isClosed_of_isClosed
      n75_c2_isCompact_Gbar.isClosed isClosed_Iic) inter_subset_left

/-! ### `E` is connected -/

lemma n75_c2_cl_mem {y z : ℂ} (hz : z ∈ closure (connectedComponentIn n75_c2_E y))
    (hzE : z ∈ n75_c2_E) : z ∈ connectedComponentIn n75_c2_E y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 n75_c2_isOpen_E z hzE
  obtain ⟨b, hbC, hzb⟩ := Metric.mem_closure_iff.1 hz ε hε
  have hbb : b ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hzb
  have := (convex_ball z ε).isPreconnected.subset_connectedComponentIn hbb hb
  rw [← connectedComponentIn_eq hbC] at this
  exact this (mem_ball_self hε)

lemma n75_c2_ge_of_notE {z : ℂ} (hz : z ∈ n75_c2_Gbar) (hzE : z ∉ n75_c2_E) :
    n75_c2_rho ≤ ‖n71_fi z‖ := by
  by_cases hG : z ∈ n75_c2_G
  · by_contra h
    exact hzE ⟨hG, not_le.1 h⟩
  · have := n75_c2_bdry hz hG; simp only [n75_c2_rho]; linarith

lemma n75_c2_x0_comp {y : ℂ} (hy : y ∈ n75_c2_E) : n71_b_x0 ∈ connectedComponentIn n75_c2_E y := by
  set C := connectedComponentIn n75_c2_E y
  by_contra hx
  have hCo : IsOpen C := n75_c2_isOpen_E.connectedComponentIn
  have hCE : C ⊆ n75_c2_E := connectedComponentIn_subset _ _
  have hGc : IsClosed n75_c2_Gbar := n75_c2_isCompact_Gbar.isClosed
  have hcl : closure C ⊆ n75_c2_Gbar :=
    closure_minimal (fun w hw ↦ n75_c2_G_sub (hCE hw).1) hGc
  have hne : ∀ z ∈ closure C, n71_fi z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzE : z ∈ n75_c2_E
    · exact hx (((n75_c2_zero_iff (hcl hz)).1 h0) ▸ n75_c2_cl_mem hz hzE)
    · have := n75_c2_ge_of_notE (hcl hz) hzE
      rw [h0, norm_zero] at this; norm_num [n75_c2_rho] at this
  have hd : DiffContOnCl ℂ (fun w ↦ (n71_fi w)⁻¹) C := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact ((n75_c2_differentiableOn_G.differentiableAt (n75_c2_isOpen_G.mem_nhds
        (hCE hw).1)).inv (hne w (subset_closure hw))).differentiableWithinAt
    · exact ((n75_c2_continuousOn_fi w (hcl hw)).mono hcl).inv₀ (hne w hw)
  have hbd : Bornology.IsBounded C :=
    n75_c2_isCompact_Gbar.isBounded.subset (subset_closure.trans hcl)
  have hfr : ∀ z ∈ frontier C, ‖(n71_fi z)⁻¹‖ ≤ n75_c2_rho⁻¹ := fun z hz ↦ by
    rw [hCo.frontier_eq] at hz
    have hzE : z ∉ n75_c2_E := fun h ↦ hz.2 (n75_c2_cl_mem hz.1 h)
    have := n75_c2_ge_of_notE (hcl hz.1) hzE
    rw [norm_inv]
    exact inv_anti₀ (by norm_num [n75_c2_rho]) this
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd hfr (subset_closure hyC)
  have h2 : ‖n71_fi y‖ < n75_c2_rho := hy.2
  have h3 : 0 < ‖n71_fi y‖ := norm_pos_iff.2 (hne y (subset_closure hyC))
  rw [norm_inv] at h1
  have := (inv_le_inv₀ h3 (by norm_num [n75_c2_rho])).1 h1
  linarith

lemma n75_c2_E_conn : IsPreconnected n75_c2_E := by
  have e : n75_c2_E = connectedComponentIn n75_c2_E n71_b_x0 := by
    refine (Subset.antisymm (fun y hy ↦ ?_) (connectedComponentIn_subset _ _))
    rw [← connectedComponentIn_eq (n75_c2_x0_comp hy)]
    exact mem_connectedComponentIn hy
  rw [e]; exact isPreconnected_connectedComponentIn

/-! ### The inverse -/

/-- The inverse `u` of `σ` on `|𝗌| < (2ρ′)^{1/2}`, with `u ∘ σ = id` on `E`. -/
theorem n75_c2_inverse : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 (√(2 * n75_c2_rho))) ∧
    MapsTo u (ball 0 (√(2 * n75_c2_rho))) n75_c2_E ∧
    (∀ s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho)), n75_c2_sg (u s) = s) ∧ u 0 = n71_b_x0 ∧
    ∀ w ∈ n75_c2_E, u (n75_c2_sg w) = w :=
  QSeries.Analytic.pli_exists_inverse_conn n75_c2_isOpen_E n75_c2_E_conn n75_c2_x0_E n75_c2_sg_x0
    (n75_c2_sg_diff.mono inter_subset_left) (fun w hw ↦ n75_c2_sg_deriv_ne hw.1) n75_c2_sg_maps
    (fun _ hr ↦ n75_c2_proper hr)

/-- The chosen inverse `u(𝗌)`. -/
def n75_c2_U : ℂ → ℂ := n75_c2_inverse.choose

lemma n75_c2_U_diff : DifferentiableOn ℂ n75_c2_U (ball 0 (√(2 * n75_c2_rho))) :=
  n75_c2_inverse.choose_spec.1

lemma n75_c2_U_E {s : ℂ} (hs : s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho))) : n75_c2_U s ∈ n75_c2_E :=
  n75_c2_inverse.choose_spec.2.1 hs

lemma n75_c2_sg_U {s : ℂ} (hs : s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho))) :
    n75_c2_sg (n75_c2_U s) = s :=
  n75_c2_inverse.choose_spec.2.2.1 s hs

lemma n75_c2_U_zero : n75_c2_U 0 = n71_b_x0 := n75_c2_inverse.choose_spec.2.2.2.1

lemma n75_c2_U_sg {w : ℂ} (hw : w ∈ n75_c2_E) : n75_c2_U (n75_c2_sg w) = w :=
  n75_c2_inverse.choose_spec.2.2.2.2 w hw

lemma n75_c2_f_U {s : ℂ} (hs : s ∈ ball (0 : ℂ) (√(2 * n75_c2_rho))) :
    n71_fi (n75_c2_U s) = s ^ 2 / 2 := by
  have h := n75_c2_sg_sq (n75_c2_U s)
  rw [n75_c2_sg_U hs] at h
  linear_combination -h / 2

lemma n75_c2_sqrt_pos : (0 : ℝ) < √(2 * n75_c2_rho) := Real.sqrt_pos.2 (by norm_num [n75_c2_rho])

lemma n75_c2_U_hasDerivAt : HasDerivAt n75_c2_U V211.cc⁻¹ 0 := by
  have hb : ball (0 : ℂ) (√(2 * n75_c2_rho)) ∈ 𝓝 0 := ball_mem_nhds 0 n75_c2_sqrt_pos
  have hu := (n75_c2_U_diff.differentiableAt hb).hasDerivAt
  have hσ' : HasDerivAt n75_c2_sg V211.cc (n75_c2_U 0) := by rw [n75_c2_U_zero]; exact n75_c2_sg_d0
  have h1 := hσ'.comp 0 hu
  have h2 : HasDerivAt (n75_c2_sg ∘ n75_c2_U) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
      filter_upwards [hb] with s hs; exact n75_c2_sg_U hs)
  have h3 := h1.unique h2
  have e : deriv n75_c2_U 0 = V211.cc⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h3)
  rw [← e]; exact hu

/-! ### Uniqueness of the coordinate -/

/-- If `w` maps a disc `|𝗌| < r` into `G′` with `f(w(𝗌)) = 𝗌²/2`, `w(0) = x₀`, `w′(0) = c⁻¹`,
then `σ(w(𝗌)) = 𝗌` there. -/
lemma n75_c2_sigma_comp {w : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hwd : DifferentiableOn ℂ w (ball 0 r))
    (hwm : MapsTo w (ball 0 r) n75_c2_G) (hwf : ∀ s ∈ ball (0 : ℂ) r, n71_fi (w s) = s ^ 2 / 2)
    (hw0 : w 0 = n71_b_x0) (hwc : HasDerivAt w V211.cc⁻¹ 0) :
    ∀ s ∈ ball (0 : ℂ) r, n75_c2_sg (w s) = s := by
  have hb : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hr
  set F := fun s ↦ n75_c2_sg (w s) with hFdef
  have hFd : DifferentiableOn ℂ F (ball 0 r) := n75_c2_sg_diff.comp hwd hwm
  have hF0 : F 0 = 0 := by simp [F, hw0, n75_c2_sg_x0]
  have hFsq : ∀ s ∈ ball (0 : ℂ) r, F s ^ 2 = s ^ 2 := fun s hs ↦ by
    simp only [F]; rw [n75_c2_sg_sq, hwf s hs]; ring
  have hk' : HasDerivAt n75_c2_sg V211.cc (w 0) := by rw [hw0]; exact n75_c2_sg_d0
  have hFd0 : HasDerivAt F 1 0 := by
    have := hk'.comp 0 hwc
    refine this.congr_deriv ?_
    exact mul_inv_cancel₀ V211.cc_ne
  set F1 := dslope F 0
  have hF1c : ContinuousOn F1 (ball 0 r) := ((differentiableOn_dslope hb).2 hFd).continuousOn
  have hF10 : F1 0 = 1 := by simp [F1, dslope_same, hFd0.deriv]
  have hFe : ∀ s, F s = s * F1 s := fun s ↦ by
    have := sub_smul_dslope F 0 s
    rw [sub_zero, smul_eq_mul, hF0, sub_zero] at this
    exact this.symm
  have hall : ∀ s ∈ ball (0 : ℂ) r, F1 s ^ 2 = 1 := fun s hs ↦ by
    rcases eq_or_ne s 0 with rfl | h0
    · rw [hF10, one_pow]
    · have := hFsq s hs
      rw [hFe, mul_pow] at this
      exact mul_left_cancel₀ (pow_ne_zero 2 h0) (by rw [this, mul_one])
  have hconst : EqOn F1 (fun _ ↦ 1) (ball 0 r) :=
    (convex_ball (0 : ℂ) r).isPreconnected.eq_of_sq_eq hF1c continuousOn_const
      (fun s hs ↦ by simp [hall s hs]) (fun _ ↦ one_ne_zero) (mem_ball_self hr) hF10
  intro s hs
  change F s = s
  rw [hFe, hconst hs, mul_one]

/-- Such a `w` agrees with the inverse `u(𝗌)` (where `|𝗌|²/2 < ρ′`). -/
lemma n75_c2_U_eq_of {w : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hr2 : r ≤ √(2 * n75_c2_rho))
    (hwd : DifferentiableOn ℂ w (ball 0 r)) (hwm : MapsTo w (ball 0 r) n75_c2_G)
    (hwf : ∀ s ∈ ball (0 : ℂ) r, n71_fi (w s) = s ^ 2 / 2) (hw0 : w 0 = n71_b_x0)
    (hwc : HasDerivAt w V211.cc⁻¹ 0) : ∀ s ∈ ball (0 : ℂ) r, n75_c2_U s = w s := by
  intro s hs
  have hσ := n75_c2_sigma_comp hr hwd hwm hwf hw0 hwc s hs
  have hE : w s ∈ n75_c2_E := by
    refine ⟨hwm hs, ?_⟩
    simp only [mem_preimage, mem_Iio]
    rw [hwf s hs, norm_div, norm_pow, Complex.norm_ofNat]
    have h1 : ‖s‖ < √(2 * n75_c2_rho) := (mem_ball_zero_iff.1 hs).trans_le hr2
    have h2 : ‖s‖ ^ 2 < 2 * n75_c2_rho := by
      have := pow_lt_pow_left₀ h1 (norm_nonneg s) two_ne_zero
      rwa [Real.sq_sqrt (by norm_num [n75_c2_rho])] at this
    linarith
  calc n75_c2_U s = n75_c2_U (n75_c2_sg (w s)) := by rw [hσ]
    _ = w s := n75_c2_U_sg hE

lemma n75_c2_cc_inv :
    V211.cc⁻¹ = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(((Real.pi / 12 : ℝ) : ℂ) * I)) := by
  rw [N48.n48_fcc_inv, neg_mul]

/-- `u(𝗌)` is the explicit Morse map `x₀ + h(𝗌)` of v211/v212 on `|𝗌| < 0.4`. -/
lemma n75_c2_U_eq_n48 : ∀ s ∈ ball (0 : ℂ) 0.4, n75_c2_U s = N48.n48_fu s := by
  have h04 : (0.4 : ℝ) ≤ √(2 * n75_c2_rho) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num [n75_c2_rho])]; norm_num [n75_c2_rho]
  refine n75_c2_U_eq_of (by norm_num) h04 (N48.n48_fdiff.mono (ball_subset_ball (by norm_num)))
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) ?_ ?_
  · have h := N48.n48_fu_mem (mem_ball_zero_iff.1 hs)
    rw [mem_ball, dist_eq_norm] at h
    have h1 := Complex.abs_re_le_norm (N48.n48_fu s - N48.n48_fx0)
    have h2 := Complex.abs_im_le_norm (N48.n48_fu s - N48.n48_fx0)
    have := Real.pi_gt_d2; have := Real.pi_lt_d2
    obtain ⟨a1, a2⟩ := abs_le.1 (h1.trans h.le)
    obtain ⟨b1, b2⟩ := abs_le.1 (h2.trans h.le)
    simp only [N48.n48_fx0, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at a1 a2 b1 b2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have h := N48.n48_fphi (s := s) (by have := mem_ball_zero_iff.1 hs; linarith)
    simp only [n71_fi]; rw [h]; ring
  · simp [N48.n48_fu, N48.n48_ffpL_zero, N48.n48_fx0, n71_b_x0]
  · rw [N48.n48_fcc_inv]; exact N48.n48_fhasDerivAt

/-- `u(𝗌)` continues the inverse of Lemma P248 (b) of v212 (any `n71_MorseInv ρ`, `ρ ≤ ρ′`). -/
lemma n75_c2_U_eq_P248 {ρ : ℝ} (M : n71_MorseInv ρ) (hρ : ρ ≤ n75_c2_rho) :
    ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), n75_c2_U s = M.u s := by
  intro s hs
  have hr : 0 < √(2 * ρ) := lt_of_le_of_lt (norm_nonneg s) (mem_ball_zero_iff.1 hs)
  have hb : ball (0 : ℂ) (√(2 * ρ)) ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have hd := (M.diff.differentiableAt hb).hasDerivAt
  rw [M.deriv_zero, ← n75_c2_cc_inv] at hd
  refine n75_c2_U_eq_of hr (Real.sqrt_le_sqrt (by linarith)) M.diff (fun t ht ↦ ?_)
    M.eq M.zero hd s hs
  obtain ⟨h1, h2, h3, h4⟩ := M.mapsTo ht
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end MockTheta.N75
