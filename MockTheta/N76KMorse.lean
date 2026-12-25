module

public import MockTheta.N76KZeros
public import MockTheta.Z6P240bc
public import QSeries.Analytic.ProperLocalInverse
public import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Tactic

/-!
# v230 Lemma P299 (b): the coordinate `𝗌` on `G̃` and its inverse on `|𝗌|²/2 < 2.0`

As `N75C2Morse` (v222 Lemma P281 (b)) with `G̃ = (π − 2.45, π + 2.45) × (−3.2, 2.2)` and the
level `2.0`: `2f̃ = 𝗌²` with `𝗌` holomorphic on the convex `G̃` (`f̃` has in `Ḡ̃` only the zero
`û^σ`, `n76_kk_zero_iff`), `𝗌′ ≠ 0` (`f̃′ ≠ 0` off `û^σ`, `n76_kk_FD_ne`), `𝗌(û^σ) = 0`,
`𝗌′(û^σ) = c`, `c² = f̃″(û^σ) = 1 − 1/(2φ)`. On `E = {w ∈ G̃ : |f̃(w)| < 2}`, `𝗌` is proper onto
`|𝗌| < 2` (as `|f̃| > 2` on `∂G̃`, `n76_kk_bdry`), and `E` is connected (maximum principle for
`1/f̃`); the covering lemma `QSeries.Analytic.pli_exists_inverse_conn` gives the inverse `u`.
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open Real

/-! ### The rectangle -/

lemma n76_kk_isOpen_Gt : IsOpen n76_Gt := by
  have h1 : IsOpen {u : ℂ | |u.re - π| < 2.45} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const
  have h3 : IsOpen {u : ℂ | -3.2 < u.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {u : ℂ | u.im < 2.2} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h3.inter h4)

lemma n76_kk_convex_Gt : Convex ℝ n76_Gt := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h3, h4⟩ := hx
  obtain ⟨k1, k3, k4⟩ := hy
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨k1a, k1b⟩ := abs_lt.1 k1
  simp only [n76_Gt, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.re - π + 2.45),
      mul_nonneg hb (by linarith : 0 ≤ y.re - π + 2.45)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 2.45 - (x.re - π)),
      mul_nonneg hb (by linarith : 0 ≤ 2.45 - (y.re - π))]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.im + 3.2),
      mul_nonneg hb (by linarith : 0 ≤ y.im + 3.2)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 2.2 - x.im),
      mul_nonneg hb (by linarith : 0 ≤ 2.2 - y.im)]

lemma n76_kk_log_gold_lt : Real.log goldenRatio < 1 := by
  rw [Real.log_lt_iff_lt_exp goldenRatio_pos]
  have := Real.exp_one_gt_d9
  have : goldenRatio < 2 := goldenRatio_lt_two
  linarith

lemma n76_kk_u_mem : n76_kk_u ∈ n76_Gt := by
  have h0 := Real.log_pos one_lt_goldenRatio
  have h1 := n76_kk_log_gold_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [n76_kk_u_re, sub_self, abs_zero]; norm_num
  · rw [n76_kk_u_im]; linarith
  · rw [n76_kk_u_im]; linarith

lemma n76_kk_simply_Gt : IsSimplyConnected n76_Gt := by
  have := n76_kk_convex_Gt.contractibleSpace ⟨n76_kk_u, n76_kk_u_mem⟩
  change SimplyConnectedSpace n76_Gt
  infer_instance

lemma n76_kk_isCompact_Gc : IsCompact n76_kk_Gc := by
  have hc : IsClosed n76_kk_Gc :=
    (isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const))
  refine Metric.isCompact_of_isClosed_isBounded hc ((isBounded_closedBall (x := (0 : ℂ))
    (r := 10)).subset fun u hu ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := hu
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
  have := Real.pi_lt_d2
  have a := abs_le.1 h1
  have : |u.re| ≤ 6 := abs_le.2 ⟨by linarith [Real.pi_pos], by linarith⟩
  have : |u.im| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

lemma n76_kk_continuousOn_F : ContinuousOn n76_kk_F n76_kk_Gc :=
  n76_kk_differentiableOn_F.continuousOn.mono fun _ hu ↦ n76_kk_Gc_strip hu

lemma n76_kk_differentiableOn_Gt : DifferentiableOn ℂ n76_kk_F n76_Gt :=
  n76_kk_differentiableOn_F.mono fun _ hu ↦ n76_kk_Gc_strip (n76_kk_Gt_Gc hu)

lemma n76_kk_Gt_strip {w : ℂ} (hw : w ∈ n76_Gt) : w ∈ n76_kk_strip :=
  n76_kk_Gc_strip (n76_kk_Gt_Gc hw)

/-! ### `2f̃/(û − û^σ)²` -/

/-- `2f̃(û)/(û − û^σ)²`, extended to `û^σ` (by `dslope` twice). -/
def n76_kk_g (w : ℂ) : ℂ := 2 * dslope (dslope n76_kk_F n76_kk_u) n76_kk_u w

lemma n76_kk_G_nhds : n76_Gt ∈ 𝓝 n76_kk_u := n76_kk_isOpen_Gt.mem_nhds n76_kk_u_mem

lemma n76_kk_D1_diff : DifferentiableOn ℂ (dslope n76_kk_F n76_kk_u) n76_Gt :=
  (differentiableOn_dslope n76_kk_G_nhds).2 n76_kk_differentiableOn_Gt

lemma n76_kk_g_diff : DifferentiableOn ℂ n76_kk_g n76_Gt :=
  ((differentiableOn_dslope n76_kk_G_nhds).2 n76_kk_D1_diff).const_mul 2

lemma n76_kk_D1_u : dslope n76_kk_F n76_kk_u n76_kk_u = 0 := by
  rw [dslope_same, (n76_kk_hasDerivAt_F n76_kk_u_strip).deriv, n76_kk_FD_u]

lemma n76_kk_F_eq (w : ℂ) : 2 * n76_kk_F w = (w - n76_kk_u) ^ 2 * n76_kk_g w := by
  have e1 := sub_smul_dslope n76_kk_F n76_kk_u w
  have e2 := sub_smul_dslope (dslope n76_kk_F n76_kk_u) n76_kk_u w
  rw [smul_eq_mul, n76_kk_F_u, sub_zero] at e1
  rw [smul_eq_mul, n76_kk_D1_u, sub_zero] at e2
  rw [n76_kk_g, ← e1, ← e2]; ring

/-- `c² = f̃″(û^σ) = 1 − 1/(2φ)`. -/
def n76_kk_c : ℂ := ((√(1 - 1 / (2 * goldenRatio)) : ℝ) : ℂ)

lemma n76_kk_c_sq : n76_kk_c ^ 2 = n76_kk_F2 n76_kk_u := by
  rw [n76_kk_c, ← ofReal_pow, Real.sq_sqrt (by linarith [n76_kk_c2_ge]), n76_kk_F2_u]
  push_cast; ring

lemma n76_kk_c_ne : n76_kk_c ≠ 0 := by
  rw [n76_kk_c, ofReal_ne_zero]
  exact (Real.sqrt_pos.2 (by linarith [n76_kk_c2_ge])).ne'

lemma n76_kk_g_u : n76_kk_g n76_kk_u = n76_kk_c ^ 2 := by
  set D1 := dslope n76_kk_F n76_kk_u
  have hG := n76_kk_isOpen_Gt
  have hD1 := n76_kk_D1_diff
  have hev : n76_kk_FD =ᶠ[𝓝 n76_kk_u] fun w ↦ D1 w + (w - n76_kk_u) * deriv D1 w := by
    filter_upwards [n76_kk_G_nhds] with w hw
    have hd := (hD1.differentiableAt (hG.mem_nhds hw)).hasDerivAt
    have h1 : HasDerivAt n76_kk_F (1 * D1 w + (w - n76_kk_u) * deriv D1 w) w := by
      have := ((hasDerivAt_id w).sub_const n76_kk_u).mul hd
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      have e := sub_smul_dslope n76_kk_F n76_kk_u z
      rw [smul_eq_mul, n76_kk_F_u, sub_zero] at e
      simp only [id]; exact e.symm
    rw [one_mul] at h1
    exact (n76_kk_hasDerivAt_F (n76_kk_Gt_strip hw)).unique h1
  have hdd : DifferentiableAt ℂ (deriv D1) n76_kk_u :=
    (hD1.deriv hG).differentiableAt n76_kk_G_nhds
  have h2 : HasDerivAt (fun w ↦ D1 w + (w - n76_kk_u) * deriv D1 w)
      (deriv D1 n76_kk_u + (1 * deriv D1 n76_kk_u + (n76_kk_u - n76_kk_u) *
        deriv (deriv D1) n76_kk_u)) n76_kk_u :=
    (hD1.differentiableAt n76_kk_G_nhds).hasDerivAt.add
      (((hasDerivAt_id _).sub_const n76_kk_u).mul hdd.hasDerivAt)
  have h3 := (n76_kk_hasDerivAt_FD n76_kk_u_strip).unique (h2.congr_of_eventuallyEq hev)
  rw [n76_kk_g, dslope_same, n76_kk_c_sq, h3]; ring

lemma n76_kk_g_ne {w : ℂ} (hw : w ∈ n76_Gt) : n76_kk_g w ≠ 0 := by
  rcases eq_or_ne w n76_kk_u with rfl | hne
  · rw [n76_kk_g_u]; exact pow_ne_zero 2 n76_kk_c_ne
  · intro h
    have := n76_kk_F_eq w
    rw [h, mul_zero] at this
    exact hne ((n76_kk_zero_iff (n76_kk_Gt_Gc hw)).1 (by linear_combination this / 2))

/-! ### The function `𝗌` -/

/-- A holomorphic `𝗌` on `G̃` with `𝗌² = 2f̃`, `𝗌(û^σ) = 0`, `𝗌′(û^σ) = c`. -/
theorem n76_kk_sigma : ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n76_Gt ∧
    (∀ w, σ w ^ 2 = 2 * n76_kk_F w) ∧ σ n76_kk_u = 0 ∧ HasDerivAt σ n76_kk_c n76_kk_u := by
  have hgc : ContinuousOn n76_kk_g n76_Gt := n76_kk_g_diff.continuousOn
  obtain ⟨h, hhc, hsq⟩ := Complex.exists_continuousOn_pow_eq n76_kk_simply_Gt n76_kk_isOpen_Gt
    hgc (fun ⟨w, hw, h0⟩ ↦ n76_kk_g_ne hw h0) two_ne_zero
  have hh0 : ∀ w ∈ n76_Gt, h w ≠ 0 := fun w hw h0 ↦
    n76_kk_g_ne hw (by rw [← hsq, h0]; ring)
  have hhd : ∀ w ∈ n76_Gt, HasDerivAt h (deriv n76_kk_g w / (2 * h w)) w := fun w hw ↦
    Z6.z6_sqrt_hasDerivAt
      (n76_kk_g_diff.differentiableAt (n76_kk_isOpen_Gt.mem_nhds hw)).hasDerivAt
      (hhc.continuousAt (n76_kk_isOpen_Gt.mem_nhds hw)) (Eventually.of_forall hsq) (hh0 w hw)
  set k := h n76_kk_u
  have hk2 : k ^ 2 = n76_kk_c ^ 2 := by rw [hsq, n76_kk_g_u]
  have hk0 : k ≠ 0 := hh0 _ n76_kk_u_mem
  set ε := n76_kk_c / k
  have hε2 : ε ^ 2 = 1 := by simp only [ε]; rw [div_pow, ← hk2, div_self (pow_ne_zero 2 hk0)]
  refine ⟨fun w ↦ ε * ((w - n76_kk_u) * h w), fun w hw ↦ ?_, fun w ↦ ?_, by simp, ?_⟩
  · exact (((hasDerivAt_id w).sub_const n76_kk_u).mul (hhd w hw)).differentiableAt.const_mul ε
      |>.differentiableWithinAt
  · have e : (ε * ((w - n76_kk_u) * h w)) ^ 2 = ε ^ 2 * ((w - n76_kk_u) ^ 2 * h w ^ 2) := by
      ring
    rw [e, hε2, hsq, n76_kk_F_eq]; ring
  · have := (((hasDerivAt_id n76_kk_u).sub_const n76_kk_u).mul
      (hhd _ n76_kk_u_mem)).const_mul ε
    refine this.congr_deriv ?_
    simp only [id, sub_self, zero_mul, add_zero, one_mul, ε, k]
    exact div_mul_cancel₀ _ hk0

/-- A choice of `𝗌`. -/
def n76_kk_sg : ℂ → ℂ := n76_kk_sigma.choose

lemma n76_kk_sg_diff : DifferentiableOn ℂ n76_kk_sg n76_Gt := n76_kk_sigma.choose_spec.1

lemma n76_kk_sg_sq (w : ℂ) : n76_kk_sg w ^ 2 = 2 * n76_kk_F w :=
  n76_kk_sigma.choose_spec.2.1 w

lemma n76_kk_sg_u : n76_kk_sg n76_kk_u = 0 := n76_kk_sigma.choose_spec.2.2.1

lemma n76_kk_sg_d0 : HasDerivAt n76_kk_sg n76_kk_c n76_kk_u := n76_kk_sigma.choose_spec.2.2.2

lemma n76_kk_sg_norm (w : ℂ) : ‖n76_kk_sg w‖ ^ 2 = 2 * ‖n76_kk_F w‖ := by
  rw [← norm_pow, n76_kk_sg_sq, norm_mul]; norm_num

lemma n76_kk_sg_deriv_ne {w : ℂ} (hw : w ∈ n76_Gt) : deriv n76_kk_sg w ≠ 0 := by
  rcases eq_or_ne w n76_kk_u with rfl | hne
  · rw [n76_kk_sg_d0.deriv]; exact n76_kk_c_ne
  intro h0
  have hd := (n76_kk_sg_diff.differentiableAt (n76_kk_isOpen_Gt.mem_nhds hw)).hasDerivAt
  have h1 : HasDerivAt (fun w ↦ n76_kk_sg w ^ 2) (2 * n76_kk_FD w) w := by
    have e : (fun w ↦ n76_kk_sg w ^ 2) = fun w ↦ 2 * n76_kk_F w := funext n76_kk_sg_sq
    rw [e]; exact (n76_kk_hasDerivAt_F (n76_kk_Gt_strip hw)).const_mul 2
  have h2 := (hd.pow 2).unique h1
  rw [h0, mul_zero] at h2
  exact n76_kk_FD_ne (n76_kk_Gt_strip hw) hne (by linear_combination -h2 / 2)

/-! ### The set `E` -/

/-- `E = {w ∈ G̃ : |f̃(w)| < 2}`. -/
def n76_kk_E : Set ℂ := n76_Gt ∩ (fun w ↦ ‖n76_kk_F w‖) ⁻¹' Iio 2

lemma n76_kk_isOpen_E : IsOpen n76_kk_E :=
  (n76_kk_differentiableOn_Gt.continuousOn.norm).isOpen_inter_preimage n76_kk_isOpen_Gt
    isOpen_Iio

lemma n76_kk_u_E : n76_kk_u ∈ n76_kk_E := by
  refine ⟨n76_kk_u_mem, ?_⟩
  simp only [mem_preimage, mem_Iio, n76_kk_F_u, norm_zero]; norm_num

lemma n76_kk_sg_maps : MapsTo n76_kk_sg n76_kk_E (ball 0 2) := fun w hw ↦ by
  rw [mem_ball_zero_iff]
  have h := n76_kk_sg_norm w
  have h2 : ‖n76_kk_F w‖ < 2 := hw.2
  have : ‖n76_kk_sg w‖ ^ 2 < 2 ^ 2 := by linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this

lemma n76_kk_proper {r : ℝ} (hr : r < 2) :
    IsCompact (n76_kk_E ∩ n76_kk_sg ⁻¹' closedBall 0 r) := by
  rcases lt_or_ge r 0 with h0 | h0
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    have := mem_closedBall_zero_iff.1 hw.2
    linarith [norm_nonneg (n76_kk_sg w)]
  have hr2 : r ^ 2 < 4 := by nlinarith
  have e : n76_kk_E ∩ n76_kk_sg ⁻¹' closedBall 0 r =
      n76_kk_Gc ∩ (fun w ↦ ‖n76_kk_F w‖) ⁻¹' Iic (r ^ 2 / 2) := by
    ext w
    simp only [n76_kk_E, mem_inter_iff, mem_preimage, mem_Iio, mem_Iic, mem_closedBall_zero_iff]
    have hn := n76_kk_sg_norm w
    constructor
    · rintro ⟨⟨hG, -⟩, hs⟩
      refine ⟨n76_kk_Gt_Gc hG, ?_⟩
      have : ‖n76_kk_sg w‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      linarith
    · rintro ⟨hG, hf⟩
      have hlt : ‖n76_kk_F w‖ < 2 := by linarith
      have hGi : w ∈ n76_Gt := by
        by_contra hn'
        exact absurd (n76_kk_bdry hG hn') (not_lt.2 hlt.le)
      refine ⟨⟨hGi, hlt⟩, ?_⟩
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 (by linarith)
  rw [e]
  exact n76_kk_isCompact_Gc.of_isClosed_subset
    ((n76_kk_continuousOn_F.norm).preimage_isClosed_of_isClosed
      n76_kk_isCompact_Gc.isClosed isClosed_Iic) inter_subset_left

/-! ### `E` is connected -/

lemma n76_kk_cl_mem {y z : ℂ} (hz : z ∈ closure (connectedComponentIn n76_kk_E y))
    (hzE : z ∈ n76_kk_E) : z ∈ connectedComponentIn n76_kk_E y := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 n76_kk_isOpen_E z hzE
  obtain ⟨b, hbC, hzb⟩ := Metric.mem_closure_iff.1 hz ε hε
  have hbb : b ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hzb
  have := (convex_ball z ε).isPreconnected.subset_connectedComponentIn hbb hb
  rw [← connectedComponentIn_eq hbC] at this
  exact this (mem_ball_self hε)

lemma n76_kk_ge_of_notE {z : ℂ} (hz : z ∈ n76_kk_Gc) (hzE : z ∉ n76_kk_E) :
    2 ≤ ‖n76_kk_F z‖ := by
  by_cases hG : z ∈ n76_Gt
  · by_contra h
    exact hzE ⟨hG, not_le.1 h⟩
  · exact (n76_kk_bdry hz hG).le

lemma n76_kk_u_comp {y : ℂ} (hy : y ∈ n76_kk_E) :
    n76_kk_u ∈ connectedComponentIn n76_kk_E y := by
  set C := connectedComponentIn n76_kk_E y
  by_contra hx
  have hCo : IsOpen C := n76_kk_isOpen_E.connectedComponentIn
  have hCE : C ⊆ n76_kk_E := connectedComponentIn_subset _ _
  have hGc : IsClosed n76_kk_Gc := n76_kk_isCompact_Gc.isClosed
  have hcl : closure C ⊆ n76_kk_Gc :=
    closure_minimal (fun w hw ↦ n76_kk_Gt_Gc (hCE hw).1) hGc
  have hne : ∀ z ∈ closure C, n76_kk_F z ≠ 0 := fun z hz h0 ↦ by
    by_cases hzE : z ∈ n76_kk_E
    · exact hx (((n76_kk_zero_iff (hcl hz)).1 h0) ▸ n76_kk_cl_mem hz hzE)
    · have := n76_kk_ge_of_notE (hcl hz) hzE
      rw [h0, norm_zero] at this; norm_num at this
  have hd : DiffContOnCl ℂ (fun w ↦ (n76_kk_F w)⁻¹) C := by
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · exact ((n76_kk_differentiableOn_Gt.differentiableAt (n76_kk_isOpen_Gt.mem_nhds
        (hCE hw).1)).inv (hne w (subset_closure hw))).differentiableWithinAt
    · exact ((n76_kk_continuousOn_F w (hcl hw)).mono hcl).inv₀ (hne w hw)
  have hbd : Bornology.IsBounded C :=
    n76_kk_isCompact_Gc.isBounded.subset (subset_closure.trans hcl)
  have hfr : ∀ z ∈ frontier C, ‖(n76_kk_F z)⁻¹‖ ≤ (2 : ℝ)⁻¹ := fun z hz ↦ by
    rw [hCo.frontier_eq] at hz
    have hzE : z ∉ n76_kk_E := fun h ↦ hz.2 (n76_kk_cl_mem hz.1 h)
    have := n76_kk_ge_of_notE (hcl hz.1) hzE
    rw [norm_inv]
    exact inv_anti₀ (by norm_num) this
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hd hfr (subset_closure hyC)
  have h2 : ‖n76_kk_F y‖ < 2 := hy.2
  have h3 : 0 < ‖n76_kk_F y‖ := norm_pos_iff.2 (hne y (subset_closure hyC))
  rw [norm_inv] at h1
  have := (inv_le_inv₀ h3 (by norm_num)).1 h1
  linarith

lemma n76_kk_E_conn : IsPreconnected n76_kk_E := by
  have e : n76_kk_E = connectedComponentIn n76_kk_E n76_kk_u := by
    refine (Subset.antisymm (fun y hy ↦ ?_) (connectedComponentIn_subset _ _))
    rw [← connectedComponentIn_eq (n76_kk_u_comp hy)]
    exact mem_connectedComponentIn hy
  rw [e]; exact isPreconnected_connectedComponentIn

/-! ### The inverse -/

/-- The inverse `u` of `𝗌` on `|𝗌| < 2`, with `u ∘ 𝗌 = id` on `E`. -/
theorem n76_kk_inverse : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 2) ∧
    MapsTo u (ball 0 2) n76_kk_E ∧ (∀ s ∈ ball (0 : ℂ) 2, n76_kk_sg (u s) = s) ∧
    u 0 = n76_kk_u ∧ ∀ w ∈ n76_kk_E, u (n76_kk_sg w) = w :=
  QSeries.Analytic.pli_exists_inverse_conn n76_kk_isOpen_E n76_kk_E_conn n76_kk_u_E n76_kk_sg_u
    (n76_kk_sg_diff.mono inter_subset_left) (fun w hw ↦ n76_kk_sg_deriv_ne hw.1) n76_kk_sg_maps
    (fun _ hr ↦ n76_kk_proper hr)

/-- The chosen inverse `u(𝗌)`. -/
def n76_kk_U : ℂ → ℂ := n76_kk_inverse.choose

lemma n76_kk_U_diff : DifferentiableOn ℂ n76_kk_U (ball 0 2) := n76_kk_inverse.choose_spec.1

lemma n76_kk_U_E {s : ℂ} (hs : s ∈ ball (0 : ℂ) 2) : n76_kk_U s ∈ n76_kk_E :=
  n76_kk_inverse.choose_spec.2.1 hs

lemma n76_kk_sg_U {s : ℂ} (hs : s ∈ ball (0 : ℂ) 2) : n76_kk_sg (n76_kk_U s) = s :=
  n76_kk_inverse.choose_spec.2.2.1 s hs

lemma n76_kk_U_zero : n76_kk_U 0 = n76_kk_u := n76_kk_inverse.choose_spec.2.2.2.1

lemma n76_kk_U_sg {w : ℂ} (hw : w ∈ n76_kk_E) : n76_kk_U (n76_kk_sg w) = w :=
  n76_kk_inverse.choose_spec.2.2.2.2 w hw

lemma n76_kk_F_U {s : ℂ} (hs : s ∈ ball (0 : ℂ) 2) : n76_kk_F (n76_kk_U s) = s ^ 2 / 2 := by
  have h := n76_kk_sg_sq (n76_kk_U s)
  rw [n76_kk_sg_U hs] at h
  linear_combination -h / 2

lemma n76_kk_U_Gt {s : ℂ} (hs : s ∈ ball (0 : ℂ) 2) : n76_kk_U s ∈ n76_Gt := (n76_kk_U_E hs).1

end MockTheta.N76
