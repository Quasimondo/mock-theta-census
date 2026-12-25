module

public import MockTheta.N76PEOm
public import MockTheta.N52P303
public import MockTheta.N76MP298
public import QSeries.Analytic.RealAnalyticExt
import Mathlib.Tactic

/-!
# v232 Lemma P304 (a): `𝔟` on `[0, γ₀]` along the path of Lemma P303

The path of v232 §2: `u(𝗌) = u(𝗌)` of Lemma P240 of v210 for `|𝗌| < 0.7` and `u(±𝗌) = u_±(𝗌²/2)`
of Lemma P303 (d) for `𝗌 > 0` (`n76_qd_Ur`; the two agree by Lemma P303 (d)). It is real-analytic
on `[−𝗌₀, 𝗌₀]`, `𝗌₀ = (2γ₀)^{1/2}`, `γ₀ = A₀`, so it extends holomorphically to a thickening `N` of
that segment (`QSeries.Analytic.exists_holo_ext_Icc`); we shrink `N` so that `Im u > 0` on `N`
(`n76_qd_HypU`). With this `u`, the function `Bw u` (`𝔟(w²/2)` by the formulas of v210 §4) is
holomorphic on a convex thickening of the segment, because `E` is holomorphic on `Ω′`
(`n76_qd_Econv_diff`), and equals `Σ_j 𝔟_j(w²/2)^j` (the continuation `n76_fB` of Theorem 240 of
v230) near `0`; by the identity theorem `𝔟 = n76_fB` on `[0, γ₀]` (`n76_qd_bB_eq`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-! ### Constants -/

/-- `𝗌₀ = (2γ₀)^{1/2}`, `γ₀ = A₀`. -/
def n76_qd_S : ℝ := √(2 * A0)

lemma n76_qd_A0_bounds : 0.4934 < A0 ∧ A0 < 0.4935 := by
  have h1 := Real.pi_gt_d6; have h2 := Real.pi_lt_d6
  unfold A0; constructor <;> nlinarith

lemma n76_qd_A0_pos : 0 < A0 := by linarith [n76_qd_A0_bounds.1]

lemma n76_qd_S_sq : n76_qd_S ^ 2 = 2 * A0 := Real.sq_sqrt (by linarith [n76_qd_A0_pos])

lemma n76_qd_S_bounds : 0.99 < n76_qd_S ∧ n76_qd_S < 1 := by
  have h := n76_qd_A0_bounds
  constructor
  · rw [n76_qd_S, Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [n76_qd_S, Real.sqrt_lt' (by norm_num)]; nlinarith

lemma n76_qd_S_pos : 0 < n76_qd_S := by linarith [n76_qd_S_bounds.1]

lemma n76_qd_A0_lt : A0 < 71 * π ^ 2 / 120 := by
  have := n76_qd_A0_bounds; have := Real.pi_gt_three; nlinarith

lemma n76_qd_sq_lt {s : ℝ} (hs : |s| ≤ n76_qd_S) : s ^ 2 / 2 ≤ A0 := by
  have h := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs, n76_qd_S_sq] at h; linarith

/-- The segment `[−𝗌₀, 𝗌₀] ⊂ ℂ`. -/
def n76_qd_K : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Icc (-n76_qd_S) n76_qd_S

/-- Its `δ`-thickening. -/
def n76_qd_N (δ : ℝ) : Set ℂ := thickening δ n76_qd_K

lemma n76_qd_mem_K {s : ℝ} (hs : |s| ≤ n76_qd_S) : (s : ℂ) ∈ n76_qd_K := ⟨s, abs_le.1 hs, rfl⟩

lemma n76_qd_mem_N {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : |s| ≤ n76_qd_S) : (s : ℂ) ∈ n76_qd_N δ :=
  self_subset_thickening hδ _ (n76_qd_mem_K hs)

lemma n76_qd_isOpen_N (δ : ℝ) : IsOpen (n76_qd_N δ) := isOpen_thickening

lemma n76_qd_convex_N (δ : ℝ) : Convex ℝ (n76_qd_N δ) :=
  QSeries.Analytic.convex_thickening_Icc _ _ δ

lemma n76_qd_neg_mem_N {δ : ℝ} {z : ℂ} (hz : z ∈ n76_qd_N δ) : -z ∈ n76_qd_N δ := by
  obtain ⟨k, ⟨x, hx, rfl⟩, hd⟩ := mem_thickening_iff.1 hz
  refine mem_thickening_iff.2 ⟨((-x : ℝ) : ℂ), ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, rfl⟩,
    ?_⟩
  rw [dist_eq_norm] at hd ⊢
  rw [show -z - ((-x : ℝ) : ℂ) = -(z - x) by push_cast; ring, norm_neg]; exact hd

lemma n76_qd_norm_N {δ : ℝ} {z : ℂ} (hz : z ∈ n76_qd_N δ) : ‖z‖ < 1 + δ := by
  obtain ⟨k, ⟨x, hx, rfl⟩, hd⟩ := mem_thickening_iff.1 hz
  rw [dist_eq_norm] at hd
  have h1 : ‖(x : ℂ)‖ ≤ n76_qd_S := by
    rw [norm_real, Real.norm_eq_abs]; exact abs_le.2 hx
  have := norm_le_insert' z (x : ℂ)
  linarith [n76_qd_S_bounds.2, norm_sub_norm_le z (x : ℂ)]

/-! ### The real path -/

/-- The path: `u(𝗌)` of Lemma P240 (`uL`) for `|𝗌| < 0.7`, `u₊(𝗌²/2)` for `𝗌 ≥ 0.7`,
`u₋(𝗌²/2)` for `𝗌 ≤ −0.7`. -/
def n76_qd_Ur (s : ℝ) : ℂ :=
  if |s| < 0.7 then uL s else if 0 < s then N52.n52_ift_up (s ^ 2 / 2)
    else N52.n52_ift_um (s ^ 2 / 2)

lemma n76_qd_RG : (0.7 : ℝ) < RG := by
  rw [RG, Real.lt_sqrt (by norm_num)]; norm_num

lemma n76_qd_Ur_pos {s : ℝ} (h0 : 0 < s) : n76_qd_Ur s = N52.n52_ift_up (s ^ 2 / 2) := by
  unfold n76_qd_Ur
  split_ifs with h1
  · have h2 : s ^ 2 / 2 < 0.27 := by
      have := abs_lt.1 h1; nlinarith
    have h := (N52.n52_ift_u240 hyp240_uL (r := s ^ 2 / 2) (by nlinarith) h2).1
    rwa [show √(2 * (s ^ 2 / 2)) = s by
      rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, Real.sqrt_sq h0.le]] at h
  · rfl

lemma n76_qd_Ur_neg {s : ℝ} (h0 : s < 0) : n76_qd_Ur s = N52.n52_ift_um (s ^ 2 / 2) := by
  unfold n76_qd_Ur
  split_ifs with h1 h2
  · have h3 : s ^ 2 / 2 < 0.27 := by
      have := abs_lt.1 h1; nlinarith
    have h := (N52.n52_ift_u240 hyp240_uL (r := s ^ 2 / 2) (by nlinarith) h3).2
    rwa [show -√(2 * (s ^ 2 / 2)) = s by
      rw [show 2 * (s ^ 2 / 2) = s ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]] at h
  · exact absurd h2 (not_lt.2 h0.le)
  · rfl

lemma n76_qd_Ur_zero : n76_qd_Ur 0 = uL 0 := by
  simp only [n76_qd_Ur, abs_zero, show (0 : ℝ) < 0.7 by norm_num, ↓reduceIte, ofReal_zero]

lemma n76_qd_mem_range {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ n76_qd_S) :
    s ^ 2 / 2 ∈ Ioo 0 (71 * π ^ 2 / 120) :=
  ⟨by have := pow_pos (abs_pos.2 hs0) 2; rw [sq_abs] at this; linarith,
    (n76_qd_sq_lt hs).trans_lt n76_qd_A0_lt⟩

lemma n76_qd_Ur_analyticAt {s : ℝ} (hs : |s| ≤ n76_qd_S) : AnalyticAt ℝ n76_qd_Ur s := by
  have hq : ∀ x : ℝ, AnalyticAt ℝ (fun x : ℝ ↦ x ^ 2 / 2) x := fun x ↦ by fun_prop
  rcases lt_trichotomy s 0 with h | h | h
  · have hr := n76_qd_mem_range h.ne hs
    have ha : AnalyticAt ℝ (fun x : ℝ ↦ N52.n52_ift_um (x ^ 2 / 2)) s :=
      AnalyticAt.comp (g := N52.n52_ift_um) (N52.n52_ift_um_analyticAt hr) (hq s)
    refine ha.congr ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact (n76_qd_Ur_neg hx).symm
  · subst h
    have hA : AnalyticAt ℂ uL ((0 : ℝ) : ℂ) :=
      hyp240_uL.diff.analyticAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; simpa using lt_trans (by norm_num) n76_qd_RG))
    have ha : AnalyticAt ℝ (fun x : ℝ ↦ uL x) 0 :=
      AnalyticAt.comp (g := uL) (hA.restrictScalars (𝕜 := ℝ))
        (Complex.ofRealCLM.analyticAt 0)
    refine ha.congr ?_
    filter_upwards [Ioo_mem_nhds (show (-0.7 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 0.7 by norm_num)] with x hx
    have : |x| < 0.7 := abs_lt.2 hx
    simp [n76_qd_Ur, this]
  · have hr := n76_qd_mem_range h.ne' hs
    have ha : AnalyticAt ℝ (fun x : ℝ ↦ N52.n52_ift_up (x ^ 2 / 2)) s :=
      AnalyticAt.comp (g := N52.n52_ift_up) (N52.n52_ift_up_analyticAt hr) (hq s)
    refine ha.congr ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact (n76_qd_Ur_pos hx).symm

lemma n76_qd_up_im_pos {r : ℝ} (hr : r ∈ Ioo 0 (71 * π ^ 2 / 120)) :
    0 < (N52.n52_ift_up r).im := by
  obtain ⟨hx, -⟩ := N52.n52_ift_xr_spec hr
  simp only [N52.n52_ift_up, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
    mul_zero, add_zero, zero_add]
  exact (N52.n52_ift_y_spec hx.1 hx.2).1

lemma n76_qd_um_im {r : ℝ} : (N52.n52_ift_um r).im = (N52.n52_ift_up r).im := by
  simp [N52.n52_ift_um]

lemma n76_qd_Ur_im_pos {s : ℝ} (hs : |s| ≤ n76_qd_S) : 0 < (n76_qd_Ur s).im := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [n76_qd_Ur_neg h, n76_qd_um_im]; exact n76_qd_up_im_pos (n76_qd_mem_range h.ne hs)
  · subst h
    rw [n76_qd_Ur_zero, hyp240_uL.zero]
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact Real.log_pos Real.one_lt_goldenRatio
  · rw [n76_qd_Ur_pos h]; exact n76_qd_up_im_pos (n76_qd_mem_range h.ne' hs)

lemma n76_qd_Ur_phi {s : ℝ} (hs : |s| ≤ n76_qd_S) :
    Phi (n76_qd_Ur s) = A0 - (s : ℂ) ^ 2 / 2 := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [n76_qd_Ur_neg h, N52.n52_ift_Phi_um (n76_qd_mem_range h.ne hs)]; push_cast; ring
  · subst h
    have h0 := hyp240_uL.phi 0 (mem_ball_self (lt_trans (by norm_num) n76_qd_RG))
    rw [n76_qd_Ur_zero]; simpa using h0
  · rw [n76_qd_Ur_pos h, N52.n52_ift_Phi_up (n76_qd_mem_range h.ne' hs)]; push_cast; ring

/-! ### The holomorphic extension -/

/-- What is used of the extension `u` of the path to a thickening `N` of `[−𝗌₀, 𝗌₀]`. -/
structure n76_qd_HypU (U : ℂ → ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 2
  diff : DifferentiableOn ℂ U (n76_qd_N δ)
  im_pos : ∀ z ∈ n76_qd_N δ, 0 < (U z).im
  real : ∀ s : ℝ, |s| ≤ n76_qd_S → U s = n76_qd_Ur s
  near0 : ∀ z ∈ ball (0 : ℂ) (min δ 0.7), U z = uL z

theorem n76_qd_exists_U : ∃ U δ, n76_qd_HypU U δ := by
  obtain ⟨δ0, hδ0, g, hg, hgf⟩ := QSeries.Analytic.exists_holo_ext_Icc (f := n76_qd_Ur)
    (a := -n76_qd_S) (b := n76_qd_S) (fun x hx ↦ n76_qd_Ur_analyticAt (abs_le.2 hx))
  set O := n76_qd_N δ0 ∩ g ⁻¹' {z | 0 < z.im}
  have hO : IsOpen O := hg.continuousOn.isOpen_inter_preimage (n76_qd_isOpen_N δ0)
    (isOpen_lt continuous_const continuous_im)
  have hKO : n76_qd_K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨self_subset_thickening hδ0 _ ⟨x, hx, rfl⟩, ?_⟩
    change 0 < (g x).im
    rw [hgf x hx]; exact n76_qd_Ur_im_pos (abs_le.2 hx)
  obtain ⟨δ1, hδ1, hsub⟩ := (QSeries.Analytic.isCompact_image_Icc _ _).exists_thickening_subset_open
    hO hKO
  set δ := min δ1 (1 / 2)
  have hδ : 0 < δ := lt_min hδ1 (by norm_num)
  have hNsub : n76_qd_N δ ⊆ O := (thickening_mono (min_le_left _ _) _).trans hsub
  refine ⟨g, δ, hδ, min_le_right _ _, hg.mono fun z hz ↦ (hNsub hz).1,
    fun z hz ↦ (hNsub hz).2, fun s hs ↦ hgf s (abs_le.1 hs), ?_⟩
  have hρ : 0 < min δ 0.7 := lt_min hδ (by norm_num)
  have h0K : ((0 : ℝ) : ℂ) ∈ n76_qd_K := n76_qd_mem_K (by simp [n76_qd_S_pos.le])
  have hball : ball (0 : ℂ) (min δ 0.7) ⊆ n76_qd_N δ := by
    have := ball_subset_thickening h0K δ
    rw [ofReal_zero] at this
    exact (ball_subset_ball (min_le_left _ _)).trans this
  have hRG : ball (0 : ℂ) (min δ 0.7) ⊆ ball 0 RG :=
    ball_subset_ball ((min_le_right _ _).trans n76_qd_RG.le)
  refine QSeries.Analytic.eqOn_of_eq_real isOpen_ball (convex_ball _ _).isPreconnected
    (hg.mono (hball.trans fun z hz ↦ (hNsub hz).1)) (hyp240_uL.diff.mono hRG) (c := 0)
    (by rw [ofReal_zero]; exact mem_ball_self hρ) hρ (fun x hx1 hx2 ↦ ?_)
  have hx7 : x < 0.7 := by linarith [min_le_right δ 0.7]
  have hxS : x ≤ n76_qd_S := by linarith [n76_qd_S_bounds.1]
  rw [hgf x ⟨by linarith, hxS⟩]
  have : |x| < 0.7 := by rw [abs_of_pos hx1]; exact hx7
  simp [n76_qd_Ur, this]

/-- The extension `u` (a choice). -/
def n76_qd_U : ℂ → ℂ := Classical.choose n76_qd_exists_U

/-- The thickening radius (a choice). -/
def n76_qd_δ : ℝ := Classical.choose (Classical.choose_spec n76_qd_exists_U)

lemma n76_qd_hU : n76_qd_HypU n76_qd_U n76_qd_δ :=
  Classical.choose_spec (Classical.choose_spec n76_qd_exists_U)

section

variable {U : ℂ → ℂ} {δ : ℝ}

lemma n76_qd_HypU.phi (hU : n76_qd_HypU U δ) {s : ℝ} (hs : |s| ≤ n76_qd_S) :
    Phi (U s) = A0 - (s : ℂ) ^ 2 / 2 := by
  rw [hU.real s hs]; exact n76_qd_Ur_phi hs

lemma n76_qd_HypU.U_S (hU : n76_qd_HypU U δ) : U n76_qd_S = N52.n52_ift_up A0 := by
  rw [hU.real _ (by rw [abs_of_pos n76_qd_S_pos]), n76_qd_Ur_pos n76_qd_S_pos, n76_qd_S_sq]
  ring_nf

lemma n76_qd_HypU.U_negS (hU : n76_qd_HypU U δ) :
    U ((-n76_qd_S : ℝ) : ℂ) = N52.n52_ift_um A0 := by
  rw [hU.real _ (by rw [abs_neg, abs_of_pos n76_qd_S_pos]), n76_qd_Ur_neg (by
    linarith [n76_qd_S_pos]), neg_sq, n76_qd_S_sq]
  ring_nf

lemma n76_qd_HypU.diffAt (hU : n76_qd_HypU U δ) {z : ℂ} (hz : z ∈ n76_qd_N δ) :
    DifferentiableAt ℂ U z :=
  hU.diff.differentiableAt ((n76_qd_isOpen_N δ).mem_nhds hz)

lemma n76_qd_HypU.diffAt_aS (hU : n76_qd_HypU U δ) {z : ℂ} (hz : z ∈ n76_qd_N δ) :
    DifferentiableAt ℂ (aS U) z := by
  have h1 : DifferentiableAt ℂ (fun s ↦ Aamp (U s)) z :=
    DifferentiableAt.comp (g := Aamp) (f := U) z (differentiableAt_Aamp (hU.im_pos z hz))
      (hU.diffAt hz)
  exact h1.mul (((hU.diff.deriv (n76_qd_isOpen_N δ)) z hz).differentiableAt
    ((n76_qd_isOpen_N δ).mem_nhds hz))

/-! ### Holomorphy of `𝔟(w²/2)` near the segment -/

/-- The set where the integrand `kJ` of `𝔟` is holomorphic. -/
def n76_qd_V (U : ℂ → ℂ) (δ : ℝ) : Set (ℂ × ℂ) :=
  {p | p.2 * p.1 ∈ n76_qd_N δ ∧ -(p.2 * p.1) ∈ n76_qd_N δ ∧
    ((U (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ n76_qd_Om ∧
    ((U (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ n76_qd_Om}

lemma n76_qd_isOpen_V (hU : n76_qd_HypU U δ) : IsOpen (n76_qd_V U δ) := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hc1 : ContinuousAt (fun q : ℂ × ℂ ↦ q.2 * q.1) p := by fun_prop
  have hc2 : ContinuousAt (fun q : ℂ × ℂ ↦ -(q.2 * q.1)) p := by fun_prop
  have hcx : ContinuousAt (fun q : ℂ × ℂ ↦ (1 - q.2 ^ 2) * q.1 ^ 2 / 2) p := by fun_prop
  have e1 := hc1.preimage_mem_nhds ((n76_qd_isOpen_N δ).mem_nhds h1)
  have e2 := hc2.preimage_mem_nhds ((n76_qd_isOpen_N δ).mem_nhds h2)
  have hf3 : ContinuousAt (fun q : ℂ × ℂ ↦ ((U (q.2 * q.1), (1 - q.2 ^ 2) * q.1 ^ 2 / 2) :
      ℂ × ℂ)) p :=
    (ContinuousAt.comp (g := U) (f := fun q : ℂ × ℂ ↦ q.2 * q.1)
      (hU.diffAt h1).continuousAt hc1).prodMk hcx
  have hf4 : ContinuousAt (fun q : ℂ × ℂ ↦ ((U (-(q.2 * q.1)), (1 - q.2 ^ 2) * q.1 ^ 2 / 2) :
      ℂ × ℂ)) p :=
    (ContinuousAt.comp (g := U) (f := fun q : ℂ × ℂ ↦ -(q.2 * q.1))
      (hU.diffAt h2).continuousAt hc2).prodMk hcx
  have e3 := hf3.preimage_mem_nhds (n76_qd_isOpen_Om.mem_nhds h3)
  have e4 := hf4.preimage_mem_nhds (n76_qd_isOpen_Om.mem_nhds h4)
  filter_upwards [e1, e2, e3, e4] with q q1 q2 q3 q4
  exact ⟨q1, q2, q3, q4⟩

lemma n76_qd_diff_kJ (hU : n76_qd_HypU U δ) : DifferentiableOn ℂ (kJ U) (n76_qd_V U δ) := by
  rintro p ⟨hs1, hs2, hO1, hO2⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have hE := n76_qd_Econv_diff
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ U (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := U) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p (hU.diffAt hs1) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ U (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := U) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p (hU.diffAt hs2) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS U (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := aS U) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p (hU.diffAt_aS hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS U (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := aS U) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (hU.diffAt_aS hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (U (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((U (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO1).differentiableAt (n76_qd_isOpen_Om.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (U (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((U (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO2).differentiableAt (n76_qd_isOpen_Om.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

lemma n76_qd_mem_V (hU : n76_qd_HypU U δ) {w y : ℝ} (hw : |w| ≤ n76_qd_S) (hy : y ∈ Icc (0 : ℝ) 1) :
    (((w : ℂ), (y : ℂ)) : ℂ × ℂ) ∈ n76_qd_V U δ := by
  have hyw : |y * w| ≤ n76_qd_S := by
    rw [abs_mul, abs_of_nonneg hy.1]
    calc y * |w| ≤ 1 * |w| := by gcongr; exact hy.2
      _ ≤ n76_qd_S := by rw [one_mul]; exact hw
  have e1 : (y : ℂ) * (w : ℂ) = ((y * w : ℝ) : ℂ) := by push_cast; ring
  have e3 : (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2 = (((1 - y ^ 2) * w ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have m1 : (((y * w : ℝ)) : ℂ) ∈ n76_qd_N δ := n76_qd_mem_N hU.pos hyw
  have m2 := n76_qd_neg_mem_N m1
  change (y : ℂ) * (w : ℂ) ∈ n76_qd_N δ ∧ -((y : ℂ) * (w : ℂ)) ∈ n76_qd_N δ ∧
    ((U ((y : ℂ) * (w : ℂ)), (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2) : ℂ × ℂ) ∈ n76_qd_Om ∧
    ((U (-((y : ℂ) * (w : ℂ))), (1 - (y : ℂ) ^ 2) * (w : ℂ) ^ 2 / 2) : ℂ × ℂ) ∈ n76_qd_Om
  rw [e1, e3]
  exact ⟨m1, m2, n76_qd_mem_Om_real (hU.im_pos _ m1) _, n76_qd_mem_Om_real (hU.im_pos _ m2) _⟩

/-- `𝔟(w²/2) = Bw u w` is holomorphic on a thickening of `[−𝗌₀, 𝗌₀]`. -/
lemma n76_qd_exists_Bw_diff (hU : n76_qd_HypU U δ) :
    ∃ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ ∧ DifferentiableOn ℂ (Bw U) (n76_qd_N δ₂) := by
  set C := (fun q : ℝ × ℝ ↦ (((q.1 : ℂ), (q.2 : ℂ)) : ℂ × ℂ)) ''
    (Icc (-n76_qd_S) n76_qd_S ×ˢ Icc 0 1)
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hCV : C ⊆ n76_qd_V U δ := by
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩; exact n76_qd_mem_V hU (abs_le.2 h1) h2
  obtain ⟨δ1, hδ1, hδV⟩ := hC.exists_thickening_subset_open (n76_qd_isOpen_V hU) hCV
  set δ₂ := min δ1 δ
  have hδ₂ : 0 < δ₂ := lt_min hδ1 hU.pos
  refine ⟨δ₂, hδ₂, min_le_right _ _, ?_⟩
  have hUV : ∀ w ∈ n76_qd_N δ₂, ∀ y ∈ Icc (0 : ℝ) 1,
      ((w, (y : ℂ)) : ℂ × ℂ) ∈ n76_qd_V U δ := by
    intro w hw y hy
    obtain ⟨k, ⟨x, hx, rfl⟩, hd⟩ := mem_thickening_iff.1 hw
    refine hδV (mem_thickening_iff.2 ⟨((x : ℂ), (y : ℂ)), ⟨(x, y), ⟨hx, hy⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hd.trans_le (min_le_left _ _)
  have hJ : DifferentiableOn ℂ (Jf U) (n76_qd_N δ₂) :=
    integral_holo (n76_qd_isOpen_V hU) (n76_qd_diff_kJ hU) (n76_qd_isOpen_N δ₂) hUV
  have hsub : n76_qd_N δ₂ ⊆ n76_qd_N δ := thickening_mono (min_le_right _ _) _
  have ha : DifferentiableOn ℂ (aS U) (n76_qd_N δ₂) := fun w hw ↦
    (hU.diffAt_aS (hsub hw)).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ aS U (-w)) (n76_qd_N δ₂) := fun w hw ↦
    (DifferentiableAt.comp (g := aS U) (f := fun w : ℂ ↦ -w) w
      (hU.diffAt_aS (n76_qd_neg_mem_N (hsub hw))) (by fun_prop)).differentiableWithinAt
  rw [Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _

/-- Near `0`, `Bw u = Bw uL` (`u = uL` near `0`). -/
lemma n76_qd_Bw_near0 (hU : n76_qd_HypU U δ) {w : ℂ} (hw : ‖w‖ < min δ 0.7) :
    Bw U w = Bw uL w := by
  have hρ : 0 < min δ 0.7 := (norm_nonneg _).trans_lt hw
  have hEq : ∀ z : ℂ, ‖z‖ < min δ 0.7 → U z = uL z := fun z hz ↦
    hU.near0 z (mem_ball_zero_iff.2 hz)
  have hD : ∀ z : ℂ, ‖z‖ < min δ 0.7 → deriv U z = deriv uL z := fun z hz ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with v hv
    exact hEq v (mem_ball_zero_iff.1 hv)
  have hA : ∀ z : ℂ, ‖z‖ < min δ 0.7 → aS U z = aS uL z := fun z hz ↦ by
    rw [aS, aS, hEq z hz, hD z hz]
  have hm : ∀ y : ℝ, y ∈ Icc (0 : ℝ) 1 → ∀ x : ℂ, mS U ((y : ℂ) * w) x = mS uL ((y : ℂ) * w) x := by
    intro y hy x
    have h1 : ‖(y : ℂ) * w‖ < min δ 0.7 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hy.1]
      calc y * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact hy.2
        _ < _ := by rw [one_mul]; exact hw
    have h2 : ‖-((y : ℂ) * w)‖ < min δ 0.7 := by rwa [norm_neg]
    rw [mS, mS, hA _ h1, hA _ h2, hEq _ h1, hEq _ h2]
  have hw' : ‖-w‖ < min δ 0.7 := by rwa [norm_neg]
  rw [Bw, Bw, hA w hw, hA (-w) hw']
  congr 2
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  simp only [hm y hy]

/-- **(a)**: `𝔟 = Σ_j 𝔟_jσ^j` (`n76_fB`) on `[0, γ₀]`, through `Bw u w = n76_fB(w²/2)` on a
thickening of `[−𝗌₀, 𝗌₀]`. -/
theorem n76_qd_Bw_eq (hU : n76_qd_HypU U δ) :
    ∃ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ ∧ DifferentiableOn ℂ (Bw U) (n76_qd_N δ₂) ∧
      ∀ w ∈ n76_qd_N δ₂, Bw U w = n76_fB (w ^ 2 / 2) := by
  obtain ⟨δ₂, hδ₂, hle, hd⟩ := n76_qd_exists_Bw_diff hU
  refine ⟨δ₂, hδ₂, hle, hd, ?_⟩
  obtain ⟨K, -, -, hfB, hfBeq, -⟩ := n76_thm240_full.2.1
  have hG : DifferentiableOn ℂ (fun w : ℂ ↦ n76_fB (w ^ 2 / 2)) (n76_qd_N δ₂) := by
    intro w hw
    have hn := n76_qd_norm_N hw
    have hδ1 : δ₂ ≤ 1 / 2 := hle.trans hU.le
    have hb : w ^ 2 / 2 ∈ ball (0 : ℂ) n76_fR := by
      rw [mem_ball_zero_iff, norm_div, norm_pow, Complex.norm_ofNat, n76_fR]
      have : ‖w‖ ^ 2 < (3 / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero
      linarith
    exact (DifferentiableAt.comp (g := n76_fB) (f := fun w : ℂ ↦ w ^ 2 / 2) w
      ((hfB _ hb).differentiableAt) (by fun_prop)).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ n76_qd_N δ₂ := by
    have := n76_qd_mem_N hδ₂ (s := 0) (by simp [n76_qd_S_pos.le]); simpa using this
  have hρ : 0 < min δ₂ 0.7 := lt_min hδ₂ (by norm_num)
  have hev : Bw U =ᶠ[𝓝 0] fun w : ℂ ↦ n76_fB (w ^ 2 / 2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with w hw
    rw [mem_ball_zero_iff] at hw
    have hw1 : ‖w‖ < min δ 0.7 := hw.trans_le (min_le_min hle le_rfl)
    rw [n76_qd_Bw_near0 hU hw1]
    have hw2 : w ^ 2 / 2 ∈ ball (0 : ℂ) rhoB := by
      rw [mem_ball_zero_iff, norm_div, norm_pow, Complex.norm_ofNat, rhoB]
      have h7 : ‖w‖ < 0.7 := hw.trans_le (min_le_right _ _)
      have : ‖w‖ ^ 2 < 0.7 ^ 2 := pow_lt_pow_left₀ h7 (norm_nonneg _) two_ne_zero
      linarith
    rw [hfBeq _ hw2, bB, Bw_of_sq uL (show w ^ 2 = 2 * (w ^ 2 / 2) by ring)]
  exact (hd.analyticOnNhd (n76_qd_isOpen_N δ₂)).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd (n76_qd_isOpen_N δ₂)) (n76_qd_convex_N δ₂).isPreconnected h0 hev

/-- **(a)** on `[0, γ₀]`: `𝔟(σ) = Σ_j 𝔟_jσ^j`. -/
theorem n76_qd_bB_eq (hU : n76_qd_HypU U δ) {σ : ℝ} (hσ : σ ∈ Icc 0 A0) :
    bB U σ = n76_fB σ := by
  obtain ⟨δ₂, hδ₂, -, -, heq⟩ := n76_qd_Bw_eq hU
  have h2 : 0 ≤ 2 * σ := by linarith [hσ.1]
  have hw : |√(2 * σ)| ≤ n76_qd_S := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), n76_qd_S]
    exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e : (2 * (σ : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * σ) : ℝ) : ℂ) := by
    rw [show (2 * (σ : ℂ)) = ((2 * σ : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h2, ← Real.sqrt_eq_rpow]
  rw [bB, e, heq _ (n76_qd_mem_N hδ₂ hw)]
  congr 1
  rw [← ofReal_pow, Real.sq_sqrt h2]; push_cast; ring

end

end MockTheta.N76
