module

public import MockTheta.N76MWatson
public import MockTheta.N76FP299d
import Mathlib.Tactic

/-!
# The local integral of a saddle in the variable `𝗌` (v230 §1, Lemma P298 (a))

For an inverse `u` as in `n76_HypSad` (radius `R ≥ 5/4`), the main term
`∫₀^{σ₁} e^{−σ/t}σ^{−1/2}𝔟(σ) dσ` of Lemma P242 (b) of v210 (`mainI`) equals
`∫_{−𝗌₁}^{𝗌₁} H(t, 𝗌) d𝗌`, `H(t, 𝗌) = e^{−𝗌²/(2t)}a(𝗌)(1 + ∫₀^{σ₁−𝗌²/2} e^{−s/t}E(u(𝗌), s) ds)`
(`n76_mH`, the inner integral taken along the segment, `n76_mSeg`), and `H(t, ·)` is holomorphic
on `|𝗌| < 1`. The Fubini part is that of Lemma P242 of v210, with the continuity of the integrand
as the hypothesis.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-! ### The Fubini step of Lemma P242 with the continuity as a hypothesis -/

lemma n76_m_integrable_ind {u : ℂ → ℂ} {τ : ℂ} (hc : ContinuousOn (Fz u τ) Rset) :
    Integrable (Sset.indicator (Fz u τ))
      ((volume.restrict (Ioc (0 : ℝ) s1)).prod (volume.restrict (Ioc (0 : ℝ) sig1))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := isCompact_Rset.exists_bound_of_continuousOn hc
  have hsub : Tbox ⊆ Icc 0 s1 ×ˢ Icc 0 sig1 := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume Tbox < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := isClosed_Sset.measurableSet
  have hmT : MeasurableSet Tbox := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ Tbox ⊆ Rset := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact (hc.mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

lemma n76_m_near_eq {u : ℂ → ℂ} {τ : ℂ} (hc : ContinuousOn (Fz u τ) Rset) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W) volume 0 s1 ∧
    IntervalIntegrable (hS u τ) volume 0 sig1 ∧
    ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W =
      ∫ σ in (0 : ℝ)..sig1, hS u τ σ := by
  have hI := n76_m_integrable_ind hc
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) s1)),
      ∫ σ in Ioc (0 : ℝ) sig1, Sset.indicator (Fz u τ) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ slice_W τ hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) sig1)),
      ∫ W in Ioc (0 : ℝ) s1, Sset.indicator (Fz u τ) (W, σ) = hS u τ σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ slice_sigma τ hσ
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le s1_pos.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le s1_pos.le, intervalIntegral.integral_of_le sig1_pos.le,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (Fz u τ) (W, σ)) hI

lemma n76_m_near_eq_J {u : ℂ → ℂ} {τ : ℂ} (hc : ContinuousOn (Fz u τ) Rset) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W) volume 0 s1 ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W))
      volume 0 s1 ∧
    ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * Nf u τ W =
      ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := by
  obtain ⟨h1, h2, h3⟩ := n76_m_near_eq hc
  obtain ⟨h4, h5⟩ := subst_sq (g := hS u τ)
  have hc : ∀ W ∈ [[(0 : ℝ), s1]], (W : ℝ) • hS u τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := fun W hW ↦ by
    rw [uIcc_of_le s1_pos.le] at hW; exact hS_sq τ hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

/-! ### The integrand `H(t, 𝗌)` -/

/-- `H(t, 𝗌) = e^{−𝗌²/(2t)}a(𝗌)(1 + ∫_{[0, σ₁−𝗌²/2]} e^{−s/t}E(u(𝗌), s) ds)`. -/
def n76_mH (u : ℂ → ℂ) (t : ℝ) (s : ℂ) : ℂ :=
  cexp (-s ^ 2 / (2 * t)) * (aS u s * (1 + n76_mSeg (fun z ↦ Econv (u s, z)) t (sig1 - s ^ 2 / 2)))

variable {u : ℂ → ℂ} {Rs R : ℝ}

lemma n76_m_norm_c_le {s : ℂ} : ‖(sig1 : ℂ) - s ^ 2 / 2‖ ≤ 1 / 4 + ‖s‖ ^ 2 / 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg sig1_pos.le, norm_div, norm_pow]
  norm_num [sig1]

lemma n76_m_omega_c (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ 1) {y : ℂ}
    (hy : ‖y‖ ≤ 1) : ((u s, ((sig1 : ℂ) - s ^ 2 / 2) * y) : ℂ × ℂ) ∈ Omega := by
  have hs2 : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
  refine n76_hs_omega h (by linarith) ?_
  rw [norm_mul]
  calc ‖(sig1 : ℂ) - s ^ 2 / 2‖ * ‖y‖ ≤ (1 / 4 + ‖s‖ ^ 2 / 2) * 1 :=
        mul_le_mul n76_m_norm_c_le hy (norm_nonneg _) (by positivity)
    _ ≤ R - ‖s‖ ^ 2 / 2 := by linarith

lemma n76_m_ball_Rs (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    s ∈ ball (0 : ℂ) Rs :=
  n76_hs_ball h (by nlinarith [norm_nonneg s])

/-- `H(t, ·)` is holomorphic on `|𝗌| < 1`. -/
lemma n76_m_H_diff (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) (t : ℝ) :
    DifferentiableOn ℂ (n76_mH u t) (ball 0 1) := by
  set c : ℂ → ℂ := fun w ↦ (sig1 : ℂ) - w ^ 2 / 2
  set φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (u p.1, c p.1 * p.2)
  set S : Set (ℂ × ℂ) := Prod.fst ⁻¹' ball (0 : ℂ) Rs
  have hS : IsOpen S := isOpen_ball.preimage continuous_fst
  have hφd : DifferentiableOn ℂ φ S := by
    refine DifferentiableOn.prodMk ?_ (by simp only [c]; fun_prop)
    exact h.diff.comp differentiableOn_fst fun p hp ↦ hp
  set V := S ∩ φ ⁻¹' Omega
  have hV : IsOpen V := hφd.continuousOn.isOpen_inter_preimage hS isOpen_Omega
  set k : ℂ × ℂ → ℂ := fun p ↦ cexp (-(c p.1 * p.2) / t) * Econv (φ p)
  have hk : DifferentiableOn ℂ k V := by
    refine DifferentiableOn.mul (by simp only [c]; fun_prop) ?_
    exact Econv_differentiableOn.comp (hφd.mono inter_subset_left) fun p hp ↦ hp.2
  have hUV : ∀ w ∈ ball (0 : ℂ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ((w, (y : ℂ)) : ℂ × ℂ) ∈ V := by
    intro w hw y hy
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
    refine ⟨n76_m_ball_Rs h hR hw1, n76_m_omega_c h hR hw1 ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  have hI := integral_holo hV hk isOpen_ball hUV
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
  have haS := n76_hs_aS h (n76_m_ball_Rs h hR hw1)
  have hM : DifferentiableAt ℂ (fun w ↦ n76_mSeg (fun z ↦ Econv (u w, z)) t (c w)) w := by
    have e : (fun w ↦ n76_mSeg (fun z ↦ Econv (u w, z)) t (c w)) =
        fun w ↦ c w * ∫ y in (0 : ℝ)..1, k (w, (y : ℂ)) := by
      funext w; rfl
    rw [e]
    exact (by simp only [c]; fun_prop : DifferentiableAt ℂ c w).mul
      ((hI w hw).differentiableAt (isOpen_ball.mem_nhds hw))
  exact ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ cexp (-s ^ 2 / (2 * t))) w).mul
    (haS.mul (hM.const_add 1))).differentiableWithinAt

/-! ### The local integral -/

lemma n76_m_cont_E (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) {e : ℂ} (he : e = 1 ∨ e = -1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Econv (u (e * p.1), (p.2 : ℂ)))
      {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 / 2} := by
  intro p hp
  have hn : ‖e * (p.1 : ℂ)‖ ≤ 1 := by
    rcases he with rfl | rfl <;> simpa [Complex.norm_real] using hp.1
  have hb := n76_m_ball_Rs h hR hn
  have hO : ((u (e * p.1), (p.2 : ℂ)) : ℂ × ℂ) ∈ Omega := by
    refine n76_hs_omega h (by nlinarith [norm_nonneg (e * (p.1 : ℂ))]) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hp.2, norm_nonneg (e * (p.1 : ℂ))]
  have hu : ContinuousAt u (e * p.1) :=
    (h.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp (g := Econv) (f := fun p : ℝ × ℝ ↦ ((u (e * p.1), (p.2 : ℂ)) : ℂ × ℂ))
    (continuousAt_Econv hO) ((ContinuousAt.comp (g := u) (f := fun p : ℝ × ℝ ↦ e * (p.1 : ℂ))
      hu (by fun_prop)).prodMk (by fun_prop))

lemma n76_m_cont_aS (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) :
    ContinuousOn (aS u) (closedBall 0 1) := fun s hs ↦
  (n76_hs_aS h (n76_m_ball_Rs h hR (mem_closedBall_zero_iff.1 hs))).continuousAt.continuousWithinAt

lemma n76_m_Fz_cont (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) (τ : ℂ) :
    ContinuousOn (Fz u τ) Rset := by
  have hsub : ∀ p ∈ Rset, |p.1| ≤ 1 ∧ |p.2 - p.1 ^ 2 / 2| ≤ 1 / 2 := by
    rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
    have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
    have hs1 : s1 ≤ 1 := by
      rw [s1, Real.sqrt_le_one]; norm_num [sig1]
    refine ⟨by rw [abs_of_nonneg h1]; linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    have : p.2 ≤ 1 / 4 := by simpa [sig1] using h4
    nlinarith [sq_nonneg p.1]
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1 ^ 2 / 2)) Rset := by fun_prop
  have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1 ^ 2 / 2)) Rset
      {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 / 2} := fun p hp ↦ hsub p hp
  have hmn : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1 ^ 2 / 2)) Rset
      {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 / 2} := hm
  have c1 := (n76_m_cont_E h hR (Or.inl rfl)).comp hg hm
  have c2 := (n76_m_cont_E h hR (Or.inr rfl)).comp hg hmn
  have a1 : ContinuousOn (fun p : ℝ × ℝ ↦ aS u (p.1 : ℂ)) Rset :=
    (n76_m_cont_aS h hR).comp (by fun_prop) fun p hp ↦ by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (hsub p hp).1
  have a2 : ContinuousOn (fun p : ℝ × ℝ ↦ aS u (-(p.1 : ℂ))) Rset :=
    (n76_m_cont_aS h hR).comp (by fun_prop) fun p hp ↦ by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact (hsub p hp).1
  have e : Fz u τ = fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ) *
      (aS u (p.1 : ℂ) * Econv (u (1 * p.1), ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)) +
        aS u (-(p.1 : ℂ)) * Econv (u (-1 * p.1), ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ))) := by
    funext p; simp only [Fz, mS, one_mul, neg_one_mul]
  rw [e]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ)).continuousOn.mul
    ((a1.mul c1).add (a2.mul c2))

lemma n76_m_seg_real0 (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    n76_mSeg f t r = ∫ s in (0 : ℝ)..r, cexp (-(s : ℂ) / t) * f s := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [n76_mSeg]
  · rw [n76_mSeg]
    have h := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ cexp (-(s : ℂ) / t) * f s) hr.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one] at h
    have e : (∫ x in (0 : ℝ)..1, cexp (-((r : ℂ) * x) / t) * f (r * x)) =
        ∫ x in (0 : ℝ)..1, cexp (-((r * x : ℝ) : ℂ) / t) * f ((r * x : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; push_cast; rfl
    rw [e, h, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one,
      one_mul]

/-- **The local integral in the variable `𝗌`**:
`∫₀^{σ₁} e^{−σ/t}σ^{−1/2}𝔟(σ) dσ = ∫_{−𝗌₁}^{𝗌₁} H(t, 𝗌) d𝗌`. -/
theorem n76_m_mainI_eq (h : n76_HypSad u Rs R) (hR : 5 / 4 ≤ R) (t : ℝ) :
    mainI u t = ∫ s in (-s1)..s1, n76_mH u t s := by
  have hs1 : s1 ≤ 1 := by rw [s1, Real.sqrt_le_one]; norm_num [sig1]
  have hHc : ContinuousOn (fun s : ℝ ↦ n76_mH u t s) (Icc (-s1) s1) :=
    (n76_m_H_diff h hR t).continuousOn.comp (by fun_prop) fun s hs ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have := s1_lt_RG
      have hRG : RG < 1 := by
        rw [RG, Real.sqrt_lt' one_pos]; norm_num
      exact (abs_le.2 hs).trans_lt (by linarith)
  rw [fold_integral s1_pos.le hHc]
  obtain ⟨hN, hJ, hNJ⟩ := n76_m_near_eq_J (n76_m_Fz_cont h hR (t : ℂ))
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * t))
  have haS : ContinuousOn (fun W : ℝ ↦ aS u W + aS u (-W)) [[0, s1]] := by
    have hc := n76_m_cont_aS h hR
    rw [uIcc_of_le s1_pos.le]
    refine (hc.comp (by fun_prop) fun W hW ↦ ?_).add (hc.comp (by fun_prop) fun W hW ↦ ?_)
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hW.1]; linarith [hW.2]
    · rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hW.1]
      linarith [hW.2]
  have hA : IntervalIntegrable (fun W ↦ g W * (aS u W + aS u (-W))) volume 0 s1 :=
    ((by fun_prop : Continuous g).continuousOn.mul haS).intervalIntegrable
  rw [mainI, main_eq]
  have e1 : (∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * t)) *
      ((aS u W + aS u (-W)) + (W : ℂ) ^ 2 * Jf u W)) =
      (∫ W in (0 : ℝ)..s1, g W * (aS u W + aS u (-W))) +
        ∫ W in (0 : ℝ)..s1, cexp (-(W : ℂ) ^ 2 / (2 * t)) * ((W : ℂ) ^ 2 * Jf u W) := by
    rw [← intervalIntegral.integral_add hA hJ]
    exact intervalIntegral.integral_congr fun W _ ↦ by simp only [g]; ring
  rw [e1, ← hNJ, ← intervalIntegral.integral_add hA hN]
  refine intervalIntegral.integral_congr fun W hW ↦ ?_
  rw [uIcc_of_le s1_pos.le] at hW
  -- the pointwise identity
  have hc0 : 0 ≤ sig1 - W ^ 2 / 2 := by linarith [W_sq_le hW.1 hW.2]
  have hcW : (sig1 : ℂ) - (W : ℂ) ^ 2 / 2 = ((sig1 - W ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hcW' : (sig1 : ℂ) - ((-W : ℝ) : ℂ) ^ 2 / 2 = ((sig1 - W ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hint : ∀ e : ℂ, e = 1 ∨ e = -1 → IntervalIntegrable
      (fun s : ℝ ↦ cexp (-(s : ℂ) / t) * Econv (u (e * W), (s : ℂ))) volume 0
        (sig1 - W ^ 2 / 2) := by
    intro e he
    refine ContinuousOn.intervalIntegrable ?_
    have hc := (n76_m_cont_E h hR he).comp (f := fun s : ℝ ↦ ((W, s) : ℝ × ℝ))
      (s := [[0, sig1 - W ^ 2 / 2]]) (Continuous.continuousOn (by fun_prop))
      (fun s hs ↦ by
        rw [uIcc_of_le hc0] at hs
        refine ⟨by rw [abs_of_nonneg hW.1]; linarith [hW.2], ?_⟩
        rw [abs_of_nonneg hs.1]
        have : sig1 = 1 / 4 := rfl
        nlinarith [hs.2, sq_nonneg W])
    exact (by fun_prop : Continuous fun s : ℝ ↦ cexp (-(s : ℂ) / t)).continuousOn.mul hc
  have hNf : Nf u t W = aS u W * n76_mSeg (fun z ↦ Econv (u W, z)) t (sig1 - (W : ℂ) ^ 2 / 2) +
      aS u (-W) * n76_mSeg (fun z ↦ Econv (u (-W), z)) t (sig1 - (W : ℂ) ^ 2 / 2) := by
    rw [hcW, n76_m_seg_real0 _ hc0, n76_m_seg_real0 _ hc0, Nf,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (by simpa using (hint 1 (Or.inl rfl)).const_mul (aS u W))
        (by simpa using (hint (-1) (Or.inr rfl)).const_mul (aS u (-W)))]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mS, one_mul, neg_one_mul]; ring
  simp only [n76_mH, g]
  rw [hNf, show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; ring, neg_sq]
  ring

end MockTheta.N76
