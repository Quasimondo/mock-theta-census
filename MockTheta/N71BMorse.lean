module

public import MockTheta.N71BZeros
public import MockTheta.Z6P240bc
public import MockTheta.N48FP245
public import QSeries.Analytic.ProperLocalInverse
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Tactic

/-!
# The Morse inverse of `f_i` on `|𝗌|²/2 < 0.3855` (v212 Lemma P248, v218 Lemma P269 (a))

`f_i = A₁ − Φ_i` has, in `Ḡ_i`, the only zero `x₀ = −π/6`, a double zero (`N71BZeros`,
`N71BAnalytic`), and `|f_i| ≥ 0.3856` on `∂G_i` (`n71_b_bdry`). Hence `2f_i = σ²` with `σ`
holomorphic on the convex `G_i`, `σ′ ≠ 0` (as `f_i′ ≠ 0` off `x₀`), and `σ(x₀) = 0`,
`σ′(x₀) = c = f_i″(x₀)^{1/2}` (`n71_b_sigma`). On `E = {w ∈ G_i : |f_i(w)| < 0.3855}`, `σ` is a
proper map onto `|𝗌| < R = (2·0.3855)^{1/2}` with no critical point, and `E` is connected (every
component of `E` contains a zero of `f_i` by the maximum principle for `1/f_i`). The covering
lemma `QSeries.Analytic.pli_exists_inverse_conn` gives the inverse `u` (`n71_b_M`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N71

/-! ### The rectangle -/

lemma n71_b_isOpen_Gi : IsOpen n71_Gi := by
  have h1 : IsOpen {u : ℂ | -1.42 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {u : ℂ | u.re < 0.55} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {u : ℂ | -1.1 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {u : ℂ | u.im < 1.0} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma n71_b_convex_Gi : Convex ℝ n71_Gi := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3, h4⟩ := hx
  obtain ⟨k1, k2, k3, k4⟩ := hy
  simp only [n71_Gi, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.re + 1.42),
      mul_nonneg hb (by linarith : 0 ≤ y.re + 1.42)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 0.55 - x.re),
      mul_nonneg hb (by linarith : 0 ≤ 0.55 - y.re)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.im + 1.1),
      mul_nonneg hb (by linarith : 0 ≤ y.im + 1.1)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1.0 - x.im),
      mul_nonneg hb (by linarith : 0 ≤ 1.0 - y.im)]

lemma n71_b_x0_mem : n71_b_x0 ∈ n71_Gi := by
  have := Real.pi_gt_d2; have := Real.pi_lt_d2
  simp only [n71_Gi, n71_b_x0, mem_ofPred_eq, ofReal_re, ofReal_im]
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

lemma n71_b_simply_Gi : IsSimplyConnected n71_Gi := by
  have := n71_b_convex_Gi.contractibleSpace ⟨n71_b_x0, n71_b_x0_mem⟩
  change SimplyConnectedSpace n71_Gi
  infer_instance

lemma n71_b_Gi_sub {u : ℂ} (hu : u ∈ n71_Gi) : u ∈ n71_b_Gbar :=
  ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩

lemma n71_b_Gbar_strip {u : ℂ} (hu : u ∈ n71_b_Gbar) : u ∈ n71_b_strip := by
  have := Real.pi_gt_three
  exact ⟨by linarith [hu.1], by linarith [hu.2.1]⟩

lemma n71_b_isCompact_Gbar : IsCompact n71_b_Gbar := by
  have hc : IsClosed n71_b_Gbar :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hc ((isBounded_closedBall (x := (0 : ℂ))
    (r := 3)).subset fun u hu ↦ ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hu
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
  have := abs_le.2 (⟨by linarith, by linarith⟩ : -1.42 ≤ u.re ∧ u.re ≤ 1.42)
  have := abs_le.2 (⟨by linarith, by linarith⟩ : -1.1 ≤ u.im ∧ u.im ≤ 1.1)
  linarith

lemma n71_b_continuousOn_fi : ContinuousOn n71_fi n71_b_Gbar :=
  n71_b_differentiableOn_fi.continuousOn.mono fun _ hu ↦ n71_b_Gbar_strip hu

lemma n71_b_differentiableOn_Gi : DifferentiableOn ℂ n71_fi n71_Gi :=
  n71_b_differentiableOn_fi.mono fun _ hu ↦ n71_b_Gbar_strip (n71_b_Gi_sub hu)

/-! ### `2f_i/(u − x₀)²` -/

/-- `2f_i(u)/(u − x₀)²`, extended to `u = x₀` (by `dslope` twice). -/
def n71_b_g (w : ℂ) : ℂ := 2 * dslope (dslope n71_fi n71_b_x0) n71_b_x0 w

lemma n71_b_Gi_nhds : n71_Gi ∈ 𝓝 n71_b_x0 := n71_b_isOpen_Gi.mem_nhds n71_b_x0_mem

lemma n71_b_D1_diff : DifferentiableOn ℂ (dslope n71_fi n71_b_x0) n71_Gi :=
  (differentiableOn_dslope n71_b_Gi_nhds).2 n71_b_differentiableOn_Gi

lemma n71_b_g_diff : DifferentiableOn ℂ n71_b_g n71_Gi :=
  ((differentiableOn_dslope n71_b_Gi_nhds).2 n71_b_D1_diff).const_mul 2

lemma n71_b_D1_x0 : dslope n71_fi n71_b_x0 n71_b_x0 = 0 := by
  rw [dslope_same, (n71_b_hasDerivAt_fi (n71_b_Gbar_strip (n71_b_Gi_sub n71_b_x0_mem))).deriv,
    n71_b_fD_zero_x0]

lemma n71_b_fi_eq (w : ℂ) : 2 * n71_fi w = (w - n71_b_x0) ^ 2 * n71_b_g w := by
  have e1 := sub_smul_dslope n71_fi n71_b_x0 w
  have e2 := sub_smul_dslope (dslope n71_fi n71_b_x0) n71_b_x0 w
  rw [smul_eq_mul, n71_b_fi_zero_x0, sub_zero] at e1
  rw [smul_eq_mul, n71_b_D1_x0, sub_zero] at e2
  rw [n71_b_g, ← e1, ← e2]; ring

lemma n71_b_g_x0 : n71_b_g n71_b_x0 = V211.cc ^ 2 := by
  set D1 := dslope n71_fi n71_b_x0
  have hG := n71_b_isOpen_Gi
  have hD1 := n71_b_D1_diff
  -- `f′ = D1 + (w − x₀)·D1′` on `G_i`
  have hev : n71_b_fD =ᶠ[𝓝 n71_b_x0] fun w ↦ D1 w + (w - n71_b_x0) * deriv D1 w := by
    filter_upwards [n71_b_Gi_nhds] with w hw
    have hd := (hD1.differentiableAt (hG.mem_nhds hw)).hasDerivAt
    have h1 : HasDerivAt n71_fi (1 * D1 w + (w - n71_b_x0) * deriv D1 w) w := by
      have := ((hasDerivAt_id w).sub_const n71_b_x0).mul hd
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      have e := sub_smul_dslope n71_fi n71_b_x0 z
      rw [smul_eq_mul, n71_b_fi_zero_x0, sub_zero] at e
      simp only [id]; exact e.symm
    rw [one_mul] at h1
    exact (n71_b_hasDerivAt_fi (n71_b_Gbar_strip (n71_b_Gi_sub hw))).unique h1
  have hdd : DifferentiableAt ℂ (deriv D1) n71_b_x0 :=
    (hD1.deriv hG).differentiableAt n71_b_Gi_nhds
  have h2 : HasDerivAt (fun w ↦ D1 w + (w - n71_b_x0) * deriv D1 w)
      (deriv D1 n71_b_x0 + (1 * deriv D1 n71_b_x0 + (n71_b_x0 - n71_b_x0) *
        deriv (deriv D1) n71_b_x0)) n71_b_x0 :=
    (hD1.differentiableAt n71_b_Gi_nhds).hasDerivAt.add
      (((hasDerivAt_id _).sub_const n71_b_x0).mul hdd.hasDerivAt)
  have h3 := n71_b_f2_x0.unique (h2.congr_of_eventuallyEq hev)
  rw [n71_b_g, dslope_same, V211.cc_sq, V211.F2_zero, h3]; ring

lemma n71_b_g_ne {w : ℂ} (hw : w ∈ n71_Gi) : n71_b_g w ≠ 0 := by
  rcases eq_or_ne w n71_b_x0 with rfl | hne
  · rw [n71_b_g_x0]; exact pow_ne_zero 2 V211.cc_ne
  · intro h
    have := n71_b_fi_eq w
    rw [h, mul_zero] at this
    exact hne ((n71_b_zero_iff (n71_b_Gi_sub hw)).1 (by linear_combination this / 2))

/-! ### The function `σ` -/

/-- A holomorphic `σ` on `G_i` with `σ² = 2f_i`, `σ(x₀) = 0`, `σ′(x₀) = c`. -/
theorem n71_b_sigma : ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n71_Gi ∧
    (∀ w, σ w ^ 2 = 2 * n71_fi w) ∧ σ n71_b_x0 = 0 ∧ HasDerivAt σ V211.cc n71_b_x0 := by
  have hgc : ContinuousOn n71_b_g n71_Gi := n71_b_g_diff.continuousOn
  obtain ⟨h, hhc, hsq⟩ := Complex.exists_continuousOn_pow_eq n71_b_simply_Gi n71_b_isOpen_Gi hgc
    (fun ⟨w, hw, h0⟩ ↦ n71_b_g_ne hw h0) two_ne_zero
  have hh0 : ∀ w ∈ n71_Gi, h w ≠ 0 := fun w hw h0 ↦
    n71_b_g_ne hw (by rw [← hsq, h0]; ring)
  have hhd : ∀ w ∈ n71_Gi, HasDerivAt h (deriv n71_b_g w / (2 * h w)) w := fun w hw ↦
    Z6.z6_sqrt_hasDerivAt (n71_b_g_diff.differentiableAt (n71_b_isOpen_Gi.mem_nhds hw)).hasDerivAt
      (hhc.continuousAt (n71_b_isOpen_Gi.mem_nhds hw)) (Eventually.of_forall hsq) (hh0 w hw)
  set k := h n71_b_x0
  have hk2 : k ^ 2 = V211.cc ^ 2 := by rw [hsq, n71_b_g_x0]
  have hk0 : k ≠ 0 := hh0 _ n71_b_x0_mem
  set ε := V211.cc / k
  have hε2 : ε ^ 2 = 1 := by simp only [ε]; rw [div_pow, ← hk2, div_self (pow_ne_zero 2 hk0)]
  refine ⟨fun w ↦ ε * ((w - n71_b_x0) * h w), fun w hw ↦ ?_, fun w ↦ ?_, by simp, ?_⟩
  · exact (((hasDerivAt_id w).sub_const n71_b_x0).mul (hhd w hw)).differentiableAt.const_mul ε
      |>.differentiableWithinAt
  · have e : (ε * ((w - n71_b_x0) * h w)) ^ 2 = ε ^ 2 * ((w - n71_b_x0) ^ 2 * h w ^ 2) := by ring
    rw [e, hε2, hsq, n71_b_fi_eq]; ring
  · have := (((hasDerivAt_id n71_b_x0).sub_const n71_b_x0).mul (hhd _ n71_b_x0_mem)).const_mul ε
    refine this.congr_deriv ?_
    simp only [id, sub_self, zero_mul, add_zero, one_mul, ε, k]
    exact div_mul_cancel₀ _ hk0

/-- A choice of `σ`. -/
def n71_b_sg : ℂ → ℂ := n71_b_sigma.choose

lemma n71_b_sg_diff : DifferentiableOn ℂ n71_b_sg n71_Gi := n71_b_sigma.choose_spec.1
lemma n71_b_sg_sq (w : ℂ) : n71_b_sg w ^ 2 = 2 * n71_fi w := n71_b_sigma.choose_spec.2.1 w
lemma n71_b_sg_x0 : n71_b_sg n71_b_x0 = 0 := n71_b_sigma.choose_spec.2.2.1
lemma n71_b_sg_d0 : HasDerivAt n71_b_sg V211.cc n71_b_x0 := n71_b_sigma.choose_spec.2.2.2

lemma n71_b_sg_norm (w : ℂ) : ‖n71_b_sg w‖ ^ 2 = 2 * ‖n71_fi w‖ := by
  rw [← norm_pow, n71_b_sg_sq, norm_mul]; norm_num

lemma n71_b_sg_deriv_ne {w : ℂ} (hw : w ∈ n71_Gi) : deriv n71_b_sg w ≠ 0 := by
  rcases eq_or_ne w n71_b_x0 with rfl | hne
  · rw [n71_b_sg_d0.deriv]; exact V211.cc_ne
  intro h0
  have hd := (n71_b_sg_diff.differentiableAt (n71_b_isOpen_Gi.mem_nhds hw)).hasDerivAt
  have h1 : HasDerivAt (fun w ↦ n71_b_sg w ^ 2) (2 * n71_b_fD w) w := by
    have e : (fun w ↦ n71_b_sg w ^ 2) = fun w ↦ 2 * n71_fi w := funext n71_b_sg_sq
    rw [e]; exact (n71_b_hasDerivAt_fi (n71_b_Gbar_strip (n71_b_Gi_sub hw))).const_mul 2
  have h2 := (hd.pow 2).unique h1
  rw [h0, mul_zero] at h2
  have := Real.pi_gt_three
  exact n71_b_fD_ne (by linarith [hw.1]) (by linarith [hw.2.1]) hne
    (by linear_combination -h2 / 2)

/-! ### The set `E` -/

/-- `ρ_G = 0.3855`. -/
def n71_b_rho : ℝ := 0.3855

/-- `E = {w ∈ G_i : |f_i(w)| < ρ_G}`. -/
def n71_b_E : Set ℂ := n71_Gi ∩ (fun w ↦ ‖n71_fi w‖) ⁻¹' Iio n71_b_rho

lemma n71_b_isOpen_E : IsOpen n71_b_E :=
  (n71_b_differentiableOn_Gi.continuousOn.norm).isOpen_inter_preimage n71_b_isOpen_Gi isOpen_Iio

lemma n71_b_x0_E : n71_b_x0 ∈ n71_b_E := by
  refine ⟨n71_b_x0_mem, ?_⟩
  simp only [mem_preimage, mem_Iio, n71_b_fi_zero_x0, norm_zero, n71_b_rho]; norm_num

lemma n71_b_sg_maps : MapsTo n71_b_sg n71_b_E (ball 0 (√(2 * n71_b_rho))) := fun w hw ↦ by
  rw [mem_ball_zero_iff]
  have h := n71_b_sg_norm w
  have h2 : ‖n71_fi w‖ < n71_b_rho := hw.2
  rw [← Real.sqrt_sq (norm_nonneg (n71_b_sg w)), h]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

lemma n71_b_proper {r : ℝ} (hr : r < √(2 * n71_b_rho)) :
    IsCompact (n71_b_E ∩ n71_b_sg ⁻¹' closedBall 0 r) := by
  rcases lt_or_ge r 0 with h0 | h0
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    have := mem_closedBall_zero_iff.1 hw.2
    linarith [norm_nonneg (n71_b_sg w)]
  have hr2 : r ^ 2 < 2 * n71_b_rho := by
    have := (Real.lt_sqrt h0).1 hr; linarith
  have e : n71_b_E ∩ n71_b_sg ⁻¹' closedBall 0 r =
      n71_b_Gbar ∩ (fun w ↦ ‖n71_fi w‖) ⁻¹' Iic (r ^ 2 / 2) := by
    ext w
    simp only [n71_b_E, mem_inter_iff, mem_preimage, mem_Iio, mem_Iic, mem_closedBall_zero_iff]
    have hn := n71_b_sg_norm w
    constructor
    · rintro ⟨⟨hG, -⟩, hs⟩
      refine ⟨n71_b_Gi_sub hG, ?_⟩
      have : ‖n71_b_sg w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      linarith
    · rintro ⟨hG, hf⟩
      have hlt : ‖n71_fi w‖ < 0.3856 := by simp only [n71_b_rho] at hr2; linarith
      have hGi : w ∈ n71_Gi := by
        by_contra hn'
        exact absurd (n71_b_bdry hG hn') (not_le.2 hlt)
      refine ⟨⟨hGi, by simp only [n71_b_rho] at hr2 ⊢; linarith⟩, ?_⟩
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 (by linarith)
  rw [e]
  exact n71_b_isCompact_Gbar.of_isClosed_subset
    ((n71_b_continuousOn_fi.norm).preimage_isClosed_of_isClosed
      n71_b_isCompact_Gbar.isClosed isClosed_Iic) inter_subset_left

/-! ### `E` is connected -/

lemma n71_b_cl_mem {y z : ℂ} (hz : z ∈ closure (connectedComponentIn n71_b_E y))
    (hzE : z ∈ n71_b_E) : z ∈ connectedComponentIn n71_b_E y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 n71_b_isOpen_E z hzE
  obtain ⟨b, hbC, hzb⟩ := Metric.mem_closure_iff.1 hz ε hε
  have hbb : b ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hzb
  have := (convex_ball z ε).isPreconnected.subset_connectedComponentIn hbb hb
  rw [← connectedComponentIn_eq hbC] at this
  exact this (mem_ball_self hε)

lemma n71_b_ge_of_notE {z : ℂ} (hz : z ∈ n71_b_Gbar) (hzE : z ∉ n71_b_E) :
    n71_b_rho ≤ ‖n71_fi z‖ := by
  by_cases hG : z ∈ n71_Gi
  · by_contra h
    exact hzE ⟨hG, not_le.1 h⟩
  · have := n71_b_bdry hz hG; simp only [n71_b_rho]; linarith

lemma n71_b_x0_comp {y : ℂ} (hy : y ∈ n71_b_E) : n71_b_x0 ∈ connectedComponentIn n71_b_E y := by
  set C := connectedComponentIn n71_b_E y
  by_contra hx
  have hCo : IsOpen C := n71_b_isOpen_E.connectedComponentIn
  have hCE : C ⊆ n71_b_E := connectedComponentIn_subset _ _
  have hGc : IsClosed n71_b_Gbar := n71_b_isCompact_Gbar.isClosed
  have hcl : closure C ⊆ n71_b_Gbar :=
    closure_minimal (fun w hw ↦ n71_b_Gi_sub (hCE hw).1) hGc
  have hne : ∀ z ∈ closure C, n71_fi z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzE : z ∈ n71_b_E
    · exact hx (((n71_b_zero_iff (hcl hz)).1 h0) ▸ n71_b_cl_mem hz hzE)
    · have := n71_b_ge_of_notE (hcl hz) hzE
      rw [h0, norm_zero] at this; norm_num [n71_b_rho] at this
  have hd : DiffContOnCl ℂ (fun w ↦ (n71_fi w)⁻¹) C := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact ((n71_b_differentiableOn_Gi.differentiableAt (n71_b_isOpen_Gi.mem_nhds
        (hCE hw).1)).inv (hne w (subset_closure hw))).differentiableWithinAt
    · exact ((n71_b_continuousOn_fi w (hcl hw)).mono hcl).inv₀ (hne w hw)
  have hbd : Bornology.IsBounded C :=
    n71_b_isCompact_Gbar.isBounded.subset (subset_closure.trans hcl)
  have hfr : ∀ z ∈ frontier C, ‖(n71_fi z)⁻¹‖ ≤ n71_b_rho⁻¹ := fun z hz ↦ by
    rw [hCo.frontier_eq] at hz
    have hzE : z ∉ n71_b_E := fun h ↦ hz.2 (n71_b_cl_mem hz.1 h)
    have := n71_b_ge_of_notE (hcl hz.1) hzE
    rw [norm_inv]
    exact inv_anti₀ (by norm_num [n71_b_rho]) this
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd hfr (subset_closure hyC)
  have h2 : ‖n71_fi y‖ < n71_b_rho := hy.2
  have h3 : 0 < ‖n71_fi y‖ := norm_pos_iff.2 (hne y (subset_closure hyC))
  rw [norm_inv] at h1
  have := (inv_le_inv₀ h3 (by norm_num [n71_b_rho])).1 h1
  linarith

lemma n71_b_E_conn : IsPreconnected n71_b_E := by
  have e : n71_b_E = connectedComponentIn n71_b_E n71_b_x0 := by
    refine (Subset.antisymm (fun y hy ↦ ?_) (connectedComponentIn_subset _ _))
    rw [← connectedComponentIn_eq (n71_b_x0_comp hy)]
    exact mem_connectedComponentIn hy
  rw [e]; exact isPreconnected_connectedComponentIn

/-! ### The inverse -/

/-- The inverse `u` of `σ` on `|𝗌| < (2ρ_G)^{1/2}`, with `u ∘ σ = id` on `E`. -/
theorem n71_b_inverse : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 (√(2 * n71_b_rho))) ∧
    MapsTo u (ball 0 (√(2 * n71_b_rho))) n71_b_E ∧
    (∀ s ∈ ball (0 : ℂ) (√(2 * n71_b_rho)), n71_b_sg (u s) = s) ∧ u 0 = n71_b_x0 ∧
    ∀ w ∈ n71_b_E, u (n71_b_sg w) = w :=
  QSeries.Analytic.pli_exists_inverse_conn n71_b_isOpen_E n71_b_E_conn n71_b_x0_E n71_b_sg_x0
    (n71_b_sg_diff.mono inter_subset_left) (fun _ hw ↦ n71_b_sg_deriv_ne hw.1) n71_b_sg_maps
    (fun _ hr ↦ n71_b_proper hr)

/-- The chosen inverse. -/
def n71_b_U : ℂ → ℂ := n71_b_inverse.choose

lemma n71_b_cc_inv :
    V211.cc⁻¹ = ((√(2 / √3) : ℝ) : ℂ) * cexp (-(((Real.pi / 12 : ℝ) : ℂ) * I)) := by
  rw [N48.n48_fcc_inv, neg_mul]

/-- **The Morse inverse** with `ρ_G = 0.3855`. -/
def n71_b_M : n71_MorseInv 0.3855 where
  u := n71_b_U
  diff := n71_b_inverse.choose_spec.1
  mapsTo := fun _ hs ↦ (n71_b_inverse.choose_spec.2.1 hs).1
  eq := fun s hs ↦ by
    have h := n71_b_sg_sq (n71_b_U s)
    have h2 : n71_b_sg (n71_b_U s) = s := n71_b_inverse.choose_spec.2.2.1 s hs
    rw [h2] at h
    change n71_fi (n71_b_U s) = s ^ 2 / 2
    linear_combination -h / 2
  zero := n71_b_inverse.choose_spec.2.2.2.1
  deriv_zero := by
    obtain ⟨hd, -, hσ, h0, -⟩ := n71_b_inverse.choose_spec
    have hR : (0 : ℝ) < √(2 * n71_b_rho) := Real.sqrt_pos.2 (by norm_num [n71_b_rho])
    have hb : ball (0 : ℂ) (√(2 * n71_b_rho)) ∈ 𝓝 0 := ball_mem_nhds 0 hR
    have hu := (hd.differentiableAt hb).hasDerivAt
    have hσ' : HasDerivAt n71_b_sg V211.cc (n71_b_U 0) := by
      change HasDerivAt n71_b_sg V211.cc (n71_b_inverse.choose 0); rw [h0]; exact n71_b_sg_d0
    have h1 := hσ'.comp 0 hu
    have h2 : HasDerivAt (n71_b_sg ∘ n71_b_U) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [hb] with s hs; exact hσ s hs)
    have h3 := h1.unique h2
    change deriv n71_b_U 0 = _
    rw [← n71_b_cc_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h3)
  surj := fun w hw hf ↦ by
    have hE : w ∈ n71_b_E := ⟨hw, hf⟩
    exact ⟨n71_b_sg w, n71_b_sg_maps hE, n71_b_inverse.choose_spec.2.2.2.2 w hE⟩

end MockTheta.N71
