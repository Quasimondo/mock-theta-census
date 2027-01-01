module

public import MockTheta.N76MPhase
import Mathlib.Tactic

/-!
# Lemma P190 for the local integral at the conjugate saddle

With `δ` as in `n76_m_delta`, `e^{t/8}∫_{−δ}^{δ} n76_mGl t v dv` (the integrand of
`n76_m_contour` times `e^{t/8}`) is `(2πt/β)^{1/2}(Σ_{j<J} A(û^σ)c_j(−1/φ)t^j + O(t^J))` as
`t → 0⁺`, by Lemma P190 of v190 with the phase and amplitudes of `N76MPhase`: the amplitude
`e^{t/8}A(û^σ + v)(1 + ∫_{[0, σ₁ − f̃]}e^{−s/t}E(û^σ + v, s) ds)` has the expansion
`Σ_k 𝔞_k(v)t^k` uniformly in `v`, by the segment form of Watson's lemma (`n76_m_seg_watson`) and
`Σ_{i≤k} ε_i(1/8)^{k−i}/(k−i)! = e_k(q)` (`n76_m_borel`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.V190

/-- The facts used at `û^σ + v`, `|v| ≤ δ`. -/
lemma n76_m_vfacts {δ : ℝ} (hδ4 : δ ≤ 4 / 9)
    (hv : ∀ v : ℝ, |v| ≤ δ → n76_kk_u + v ∈ n76_kk_E ∧
      ‖n76_kk_sg (n76_kk_u + v) - n76_mcr * v‖ ≤ n76_mcr / 8 * |v|) {v : ℝ} (hvδ : |v| ≤ δ) :
    (v : ℂ) ∈ n76_mWd ∧ n76_kk_u + v ∈ n76_kk_E ∧ ‖n76_kk_F (n76_kk_u + v)‖ ≤ 1 / 8 ∧
      3 / 8 * n76_mcr ^ 2 * v ^ 2 ≤ (n76_kk_F (n76_kk_u + v)).re := by
  obtain ⟨hE, hp⟩ := hv v hvδ
  obtain ⟨hre, hn, -, -⟩ := n76_m_sg_facts hp (hvδ.trans hδ4)
  have hF : n76_kk_F (n76_kk_u + v) = n76_kk_sg (n76_kk_u + v) ^ 2 / 2 := by
    rw [n76_kk_sg_sq]; ring
  refine ⟨n76_kk_Gt_strip hE.1, hE, ?_, ?_⟩
  · rw [hF, norm_div, norm_pow, RCLike.norm_ofNat]
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  · rw [hF, div_re]
    simp only [re_ofNat, im_ofNat, mul_zero, add_zero, normSq_ofNat]
    linarith

/-- `x^{1/2}` for `x ≥ 0` real. -/
lemma n76_m_cpow_half {x : ℝ} (hx : 0 ≤ x) : ((x : ℂ)) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx,
    Real.sqrt_eq_rpow]

/-- The amplitude of Lemma P190: `e^{τ/8}A(û^σ + v)(1 + ∫_{[0, σ₁ − f̃(û^σ+v)]}e^{−s/τ}E ds)`. -/
def n76_mAmp (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (τ / 8) * Aamp (n76_kk_u + v) *
    (1 + n76_mSeg (fun z ↦ Econv (n76_kk_u + v, z)) τ.re (sig1 - n76_kk_F (n76_kk_u + v)))

/-- `τ ∈ (0, 1]`. -/
def n76_mT : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ 1}

lemma n76_m_T_eq {τ : ℂ} (hτ : τ ∈ n76_mT) : τ = (τ.re : ℂ) :=
  Complex.ext (by simp) (by simp [hτ.1])

/-- The uniform expansion of the amplitude (hypothesis `hAK` of Lemma P190). -/
lemma n76_m_hAK {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4 / 9)
    (hv : ∀ v : ℝ, |v| ≤ δ → n76_kk_u + v ∈ n76_kk_E ∧
      ‖n76_kk_sg (n76_kk_u + v) - n76_mcr * v‖ ≤ n76_mcr / 8 * |v|) (K : ℕ) :
    ∃ CK, ∀ τ ∈ n76_mT, ∀ v : ℝ, |v| ≤ δ →
      ‖n76_mAmp v τ - ∑ k ∈ Finset.range K, n76_ma k v * τ ^ k‖ ≤ CK * ‖τ‖ ^ K := by
  have hI : ∀ v ∈ Icc (-δ) δ, |v| ≤ δ := fun v hv ↦ abs_le.2 hv
  have hcI : IsCompact (Icc (-δ) δ) := isCompact_Icc
  -- the bound on `A`
  have hAc : ContinuousOn (fun v : ℝ ↦ Aamp (n76_kk_u + v)) (Icc (-δ) δ) := by
    have h1 : ContinuousOn (fun v : ℝ ↦ cexp (n76_mg v)) (Icc (-δ) δ) :=
      (n76_m_g_diff.continuousOn.comp continuous_ofReal.continuousOn fun v hv' ↦
        (n76_m_vfacts hδ4 hv (hI v hv')).1).cexp
    exact h1.congr fun v hv' ↦ n76_m_Aamp_eq (n76_m_vfacts hδ4 hv (hI v hv')).1
  obtain ⟨Am, hAm⟩ := hcI.exists_bound_of_continuousOn hAc
  -- the bounds on `ε_i`
  have hEc : ∀ i, ContinuousOn (fun v : ℝ ↦ n76_mEps (n76_kk_u + v) i) (Icc (-δ) δ) := by
    intro i
    rcases i with _ | n
    · exact continuousOn_const
    · exact (n76_m_diff_mE n).continuousOn.comp (by fun_prop) fun v hv' ↦
        n76_m_notS2pi (n76_m_vfacts hδ4 hv (hI v hv')).1
  choose Mi hMi using fun i ↦ hcI.exists_bound_of_continuousOn (hEc i)
  -- the bound on `E` on `|z| = 1`
  have hO : ∀ v : ℝ, |v| ≤ δ → ∀ z : ℂ, ‖z‖ ≤ 1 →
      ((n76_kk_u + v, z) : ℂ × ℂ) ∈ Omega := by
    intro v hvd z hz
    change ‖z‖ < π * infDist (n76_kk_u + v) S2pi
    have h1 := n76_infDist_Gt (n76_m_vfacts hδ4 hv hvd).2.1.1
    have h2 := n76_lemP299_c.2.1
    have hp := Real.pi_pos
    nlinarith
  have hBc : ContinuousOn (fun p : ℝ × ℂ ↦ Econv (n76_kk_u + p.1, p.2))
      (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) := fun p hp ↦ by
    have hm := hO p.1 (hI _ hp.1) p.2 (by rw [mem_sphere_zero_iff_norm.1 hp.2])
    exact (ContinuousAt.comp (g := Econv)
      (f := fun p : ℝ × ℂ ↦ ((n76_kk_u + p.1, p.2) : ℂ × ℂ)) (continuousAt_Econv hm)
      (by fun_prop)).continuousWithinAt
  obtain ⟨B, hB⟩ := (hcI.prod (isCompact_sphere (0 : ℂ) 1)).exists_bound_of_continuousOn hBc
  -- the case `K = N + 1`
  have hmain : ∀ N : ℕ, ∃ CK, ∀ τ ∈ n76_mT, ∀ v : ℝ, |v| ≤ δ →
      ‖n76_mAmp v τ - ∑ k ∈ Finset.range (N + 1), n76_ma k v * τ ^ k‖ ≤
        CK * ‖τ‖ ^ (N + 1) := by
    intro N
    obtain ⟨Cs, hCs⟩ := n76_m_seg_watson (R := 1) (B := B) one_pos
      (by norm_num : (0 : ℝ) < 1 / 8) N
    refine ⟨max Am 0 * (3 * Cs + ∑ i ∈ Finset.range (N + 1), 2 * Mi i), fun τ hτ v hvd ↦ ?_⟩
    obtain ⟨hW, hE, hFn, -⟩ := n76_m_vfacts hδ4 hv hvd
    have hvI : v ∈ Icc (-δ) δ := abs_le.1 hvd
    set t := τ.re
    have ht : 0 < t := hτ.2.1
    have ht1 : t ≤ 1 := hτ.2.2
    have hτt : τ = (t : ℂ) := n76_m_T_eq hτ
    have hnτ : ‖τ‖ = t := by rw [hτt, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [hnτ]
    set w := n76_kk_u + v
    set f : ℂ → ℂ := fun z ↦ Econv (w, z)
    set c : ℂ := sig1 - n76_kk_F w
    have hcn : ‖c‖ ≤ 1 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg sig1_pos.le]; norm_num [sig1]; linarith
    have hcre : 1 / 8 ≤ c.re := by
      have := re_le_norm (n76_kk_F w)
      simp only [c, sub_re, ofReal_re]; norm_num [sig1]; linarith
    have hfd : DifferentiableOn ℂ f (closedBall 0 1) := by
      refine Econv_differentiableOn.comp (by fun_prop) fun z hz ↦ ?_
      exact hO v hvd z (mem_closedBall_zero_iff.1 hz)
    have hfB : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ B := fun z hz ↦ hB (v, z) ⟨hvI, hz⟩
    have hseg := hCs f hfd hfB c (by linarith) hcre t ht ht1
    have hexp := n76_m_exp8_mul (n76_mEps w) (N + 1) ht ht1
    have hsum := n76_m_sum_eps w N (t : ℂ)
    have hma : ∀ k, n76_ma k v = Aamp w * n76_mConv w k := fun k ↦ n76_m_ma_eq hW k
    have he8 : ‖cexp ((t : ℂ) / 8)‖ ≤ 3 := by
      rw [show (t : ℂ) / 8 = ((t / 8 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
      calc Real.exp (t / 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        _ ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        _ ≤ 3 := by norm_num
    have hS : ‖∑ i ∈ Finset.range (N + 1), 2 * ‖n76_mEps w i‖‖ ≤
        ∑ i ∈ Finset.range (N + 1), 2 * Mi i := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity)]
      exact Finset.sum_le_sum fun i _ ↦ by have := hMi i v hvI; linarith
    have e : n76_mAmp v τ - ∑ k ∈ Finset.range (N + 1), n76_ma k v * τ ^ k =
        Aamp w * (cexp ((t : ℂ) / 8) * (n76_mSeg f t c - ∑ n ∈ Finset.range N,
          iteratedDeriv n f 0 * (t : ℂ) ^ (n + 1)) +
          (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range (N + 1), n76_mEps w i * (t : ℂ) ^ i) -
            ∑ k ∈ Finset.range (N + 1), (∑ i ∈ Finset.range (k + 1),
              n76_mEps w i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)) * (t : ℂ) ^ k)) := by
      have h1 : ∑ k ∈ Finset.range (N + 1), n76_ma k v * τ ^ k =
          Aamp w * ∑ k ∈ Finset.range (N + 1), n76_mConv w k * (t : ℂ) ^ k := by
        rw [Finset.mul_sum, hτt]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hma]; ring
      rw [h1, ← hsum]
      simp only [n76_mAmp, n76_mConv]
      rw [hτt]
      simp only [f, n76_mE, w, c, ofReal_re]
      ring
    rw [e, norm_mul]
    have hA : ‖Aamp w‖ ≤ max Am 0 := (hAm v hvI).trans (le_max_left _ _)
    have h2 : ‖cexp ((t : ℂ) / 8) * (n76_mSeg f t c - ∑ n ∈ Finset.range N,
        iteratedDeriv n f 0 * (t : ℂ) ^ (n + 1)) +
        (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range (N + 1), n76_mEps w i * (t : ℂ) ^ i) -
          ∑ k ∈ Finset.range (N + 1), (∑ i ∈ Finset.range (k + 1),
            n76_mEps w i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)) * (t : ℂ) ^ k)‖ ≤
        (3 * Cs + ∑ i ∈ Finset.range (N + 1), 2 * Mi i) * t ^ (N + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hS' : (∑ i ∈ Finset.range (N + 1), 2 * ‖n76_mEps w i‖) ≤
          ∑ i ∈ Finset.range (N + 1), 2 * Mi i := (le_abs_self _).trans hS
      have htp : 0 ≤ t ^ (N + 1) := by positivity
      calc _ ≤ 3 * (Cs * t ^ (N + 1)) +
            (∑ i ∈ Finset.range (N + 1), 2 * ‖n76_mEps w i‖) * t ^ (N + 1) :=
          add_le_add (mul_le_mul he8 hseg (norm_nonneg _) (by norm_num)) hexp
        _ ≤ 3 * (Cs * t ^ (N + 1)) + (∑ i ∈ Finset.range (N + 1), 2 * Mi i) * t ^ (N + 1) := by
          gcongr
        _ = _ := by ring
    calc ‖Aamp w‖ * _ ≤ max Am 0 * ((3 * Cs + ∑ i ∈ Finset.range (N + 1), 2 * Mi i) *
          t ^ (N + 1)) := mul_le_mul hA h2 (norm_nonneg _) (le_max_right _ _)
      _ = _ := by ring
  rcases K with _ | N
  · obtain ⟨C1, hC1⟩ := hmain 0
    refine ⟨max C1 0 + max Am 0, fun τ hτ v hvd ↦ ?_⟩
    have hvI : v ∈ Icc (-δ) δ := abs_le.1 hvd
    have h := hC1 τ hτ v hvd
    have hτ1 : ‖τ‖ ≤ 1 := by
      rw [n76_m_T_eq hτ, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le]; exact hτ.2.2
    have h0 : n76_ma 0 v = Aamp (n76_kk_u + v) := by
      rw [n76_m_ma_eq (n76_m_vfacts hδ4 hv hvd).1]; simp [n76_mConv, n76_mEps]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add, pow_one,
      Finset.range_zero, Finset.sum_empty, sub_zero] at h ⊢
    rw [h0] at h
    calc ‖n76_mAmp v τ‖ ≤ ‖n76_mAmp v τ - Aamp (n76_kk_u + v)‖ + ‖Aamp (n76_kk_u + v)‖ := by
          have := norm_sub_norm_le (n76_mAmp v τ) (Aamp (n76_kk_u + v)); linarith
      _ ≤ max C1 0 * 1 + max Am 0 := by
          gcongr
          · exact h.trans (mul_le_mul (le_max_left _ _) hτ1 (norm_nonneg _) (le_max_right _ _))
          · exact (hAm v hvI).trans (le_max_left _ _)
      _ = _ := by ring
  · exact hmain N

/-- `v ↦ ∫_{[0, σ₁ − f̃(û^σ+v)]}e^{−s/t}E(û^σ + v, s) ds` is holomorphic where `|f̃| < 1/2`. -/
lemma n76_m_segv_diff (t : ℝ) :
    DifferentiableOn ℂ (fun w ↦ n76_mSeg (fun z ↦ Econv (n76_kk_u + w, z)) t
      (sig1 - n76_kk_F (n76_kk_u + w)))
      {w | n76_kk_u + w ∈ n76_Gt ∧ ‖n76_kk_F (n76_kk_u + w)‖ < 1 / 2} := by
  set c : ℂ → ℂ := fun w ↦ (sig1 : ℂ) - n76_kk_F (n76_kk_u + w)
  set S : Set (ℂ × ℂ) := {p | n76_kk_u + p.1 ∈ n76_Gt}
  have hS : IsOpen S := n76_kk_isOpen_Gt.preimage (by fun_prop)
  have hFd : DifferentiableOn ℂ (fun w ↦ n76_kk_F (n76_kk_u + w)) {w | n76_kk_u + w ∈ n76_Gt} :=
    n76_kk_differentiableOn_Gt.comp (by fun_prop) fun w hw ↦ hw
  have hcd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ c p.1) S :=
    (hFd.const_sub _).comp differentiableOn_fst fun p hp ↦ hp
  set φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (n76_kk_u + p.1, c p.1 * p.2)
  have hφd : DifferentiableOn ℂ φ S :=
    DifferentiableOn.prodMk (by fun_prop) (hcd.mul differentiableOn_snd)
  set V := S ∩ φ ⁻¹' Omega
  have hV : IsOpen V := hφd.continuousOn.isOpen_inter_preimage hS isOpen_Omega
  set k : ℂ × ℂ → ℂ := fun p ↦ cexp (-(c p.1 * p.2) / t) * Econv (φ p)
  have hk : DifferentiableOn ℂ k V := by
    refine DifferentiableOn.mul ?_ ?_
    · have h0 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ c p.1 * p.2) S := hcd.mul differentiableOn_snd
      have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ -(c p.1 * p.2) / t) S :=
        (h0.neg.mul_const ((t : ℂ)⁻¹)).congr fun p _ ↦ by simp [div_eq_mul_inv]
      exact h1.cexp.mono inter_subset_left
    · exact Econv_differentiableOn.comp (hφd.mono inter_subset_left) fun p hp ↦ hp.2
  set U := {w | n76_kk_u + w ∈ n76_Gt ∧ ‖n76_kk_F (n76_kk_u + w)‖ < 1 / 2}
  have hU : IsOpen U :=
    hFd.continuousOn.norm.isOpen_inter_preimage (n76_kk_isOpen_Gt.preimage (by fun_prop))
      isOpen_Iio
  have hUV : ∀ w ∈ U, ∀ y ∈ Icc (0 : ℝ) 1, ((w, (y : ℂ)) : ℂ × ℂ) ∈ V := by
    intro w hw y hy
    refine ⟨hw.1, ?_⟩
    change ‖c w * (y : ℂ)‖ < π * infDist (n76_kk_u + w) S2pi
    have h1 := n76_infDist_Gt hw.1
    have h2 := n76_lemP299_c.2.1
    have hcn : ‖c w‖ ≤ 3 / 4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg sig1_pos.le]; norm_num [sig1]; linarith [hw.2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
    have hp := Real.pi_pos
    nlinarith [hy.2, norm_nonneg (c w)]
  have hI := integral_holo hV hk hU hUV
  intro w hw
  have e : (fun w ↦ n76_mSeg (fun z ↦ Econv (n76_kk_u + w, z)) t
      (sig1 - n76_kk_F (n76_kk_u + w))) = fun w ↦ c w * ∫ y in (0 : ℝ)..1, k (w, (y : ℂ)) := by
    funext w; rfl
  rw [e]
  have hc' : DifferentiableOn ℂ c U := (hFd.const_sub _).mono fun w hw ↦ hw.1
  exact hc'.mul hI w hw

/-- **Lemma P190 at the conjugate saddle**: for `0 < t ≤ t₁`,
`e^{t/8}∫_{−δ}^{δ} n76_mGl t v dv = (2π/β)^{1/2}t^{1/2}(Σ_{j<J} A(û^σ)c_j(−1/φ)t^j + e)`,
`|e| ≤ Ct^J`. -/
theorem n76_m_laplace {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4 / 9)
    (hv : ∀ v : ℝ, |v| ≤ δ → n76_kk_u + v ∈ n76_kk_E ∧
      ‖n76_kk_sg (n76_kk_u + v) - n76_mcr * v‖ ≤ n76_mcr / 8 * |v|) (J : ℕ) :
    ∃ C t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∃ e : ℂ, ‖e‖ ≤ C * t ^ J ∧
      cexp ((t : ℂ) / 8) * ∫ v in (-δ)..δ, n76_mGl t v =
        ((√(2 * π / n76_mcr ^ 2) * √t : ℝ) : ℂ) *
          (∑ j ∈ Finset.range J, Aamp n76_kk_u * cR (-1 / goldenRatio) j * (t : ℂ) ^ j + e) := by
  have hβ : -PhiPP (n76_mw0 / (1 - n76_mw0)) = ((n76_mcr ^ 2 : ℝ) : ℂ) := by
    rw [n76_m_beta, n76_m_cr_sq]; push_cast; ring
  have hc := n76_m_cr_pos
  have hκ : 0 < 3 / 8 * n76_mcr ^ 2 := by positivity
  have hmapW : MapsTo (fun v : ℝ ↦ (v : ℂ)) (Icc (-δ) δ) n76_mWd := fun v hv' ↦
    (n76_m_vfacts hδ4 hv (abs_le.2 hv')).1
  have hΨc : ContinuousOn (fun v : ℝ ↦ n76_mPsi v) (Icc (-δ) δ) :=
    n76_m_Psi_diff.continuousOn.comp continuous_ofReal.continuousOn hmapW
  have h𝔞c : ∀ k, ContinuousOn (fun v : ℝ ↦ n76_ma k v) (Icc (-δ) δ) := fun k ↦
    (n76_m_ma_diff k).continuousOn.comp continuous_ofReal.continuousOn hmapW
  have hT0 : ∀ τ ∈ n76_mT, τ ≠ 0 := fun τ hτ h ↦ by
    have := hτ.2.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hT : ∀ τ ∈ n76_mT, ∀ v : ℝ, |v| ≤ δ →
      (n76_mPsi v / τ).re ≤ -(3 / 8 * n76_mcr ^ 2) * v ^ 2 / ‖τ‖ := by
    intro τ hτ v hvd
    have hF := (n76_m_vfacts hδ4 hv hvd).2.2.2
    rw [n76_m_T_eq hτ, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le, div_ofReal_re,
      n76_mPsi, neg_re]
    have ht := hτ.2.1
    rw [div_le_div_iff_of_pos_right ht]
    linarith
  have hAc : ∀ τ ∈ n76_mT, ContinuousOn (fun v : ℝ ↦ n76_mAmp v τ) (Icc (-δ) δ) := by
    intro τ hτ
    have hseg := (n76_m_segv_diff τ.re).continuousOn.comp continuous_ofReal.continuousOn
      (fun v (hv' : v ∈ Icc (-δ) δ) ↦ by
        have hf := n76_m_vfacts hδ4 hv (abs_le.2 hv')
        exact ⟨hf.2.1.1, by linarith [hf.2.2.1]⟩)
    have hA : ContinuousOn (fun v : ℝ ↦ Aamp (n76_kk_u + v)) (Icc (-δ) δ) := by
      have h1 : ContinuousOn (fun v : ℝ ↦ cexp (n76_mg v)) (Icc (-δ) δ) :=
        (n76_m_g_diff.continuousOn.comp continuous_ofReal.continuousOn hmapW).cexp
      exact h1.congr fun v hv' ↦ n76_m_Aamp_eq (hmapW hv')
    exact (continuousOn_const.mul hA).mul (continuousOn_const.add hseg)
  obtain ⟨C, hev⟩ := lemmaP190 (Ψ := n76_mPsi) (𝔞 := n76_ma) (A := n76_mAmp)
    (β := -PhiPP (n76_mw0 / (1 - n76_mw0))) (T := n76_mT) hδ hκ hΨc h𝔞c n76_m_Psi_an n76_m_ma_an
    n76_m_Psi0 n76_m_Psi1 n76_m_Psi2 hT0 hT hAc (n76_m_hAK hδ hδ4 hv) J
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨C, min (ε / 2) 1, by positivity, fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have htε : t < ε := lt_of_le_of_lt (htt.trans (min_le_left _ _)) (by linarith)
  have hτT : (t : ℂ) ∈ n76_mT := ⟨by simp, by simpa using ht, by simpa using ht1⟩
  obtain ⟨-, e, he, hint⟩ := hP (y := (t : ℂ)) (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.le]; exact htε) hτT
  refine ⟨e, ?_, ?_⟩
  · rwa [Complex.norm_real, Real.norm_of_nonneg ht.le] at he
  have hL : ∫ v in (-δ)..δ, n76_mAmp v t * cexp (n76_mPsi v / t) =
      cexp ((t : ℂ) / 8) * ∫ v in (-δ)..δ, n76_mGl t v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [n76_mAmp, n76_mGl, n76_mPsi, ofReal_re]
    rw [neg_div]; ring
  have hsq : (2 * π * (t : ℂ) / -PhiPP (n76_mw0 / (1 - n76_mw0))) ^ (1 / 2 : ℂ) =
      ((√(2 * π / n76_mcr ^ 2) * √t : ℝ) : ℂ) := by
    rw [hβ, show 2 * π * (t : ℂ) / ((n76_mcr ^ 2 : ℝ) : ℂ) =
      ((2 * π / n76_mcr ^ 2 * t : ℝ) : ℂ) by push_cast; ring,
      n76_m_cpow_half (by positivity), Real.sqrt_mul (by positivity)]
  rw [← hL, hint, hsq]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [n76_m_lapCoef]

end MockTheta.N76
