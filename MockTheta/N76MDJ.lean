module

public import MockTheta.LemmaP243
import Mathlib.Tactic

/-!
# Watson's lemma for `∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` for any `u` with `𝔟 = bB u` holomorphic

The chain `bj_bound`, …, `DJ_small` of Lemma P243 of v210, which uses of `Hyp240 u` only that
`bB u` is holomorphic on a disc of radius `> ρ = 0.26`, restated with that hypothesis.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

lemma n76_m_bj_bound {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) :
    ∃ Kb, 0 ≤ Kb ∧ (∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) ∧
      ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j := by
  have hsub : closedBall (0 : ℂ) rhoB ⊆ ball 0 ρ' := closedBall_subset_ball hρ'
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) rhoB).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  refine ⟨max K 0, le_max_right _ _, fun σ hσ ↦ (hK σ hσ).trans (le_max_left _ _), fun j ↦ ?_⟩
  have hdc : DiffContOnCl ℂ (bB u) (ball 0 rhoB) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ rhoB_pos.ne']; exact hd.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j rhoB_pos hdc
    (C := max K 0) fun z hz ↦ (hK z (sphere_subset_closedBall hz)).trans (le_max_left _ _)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [bj, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  refine h.trans (le_of_eq ?_)
  rw [inv_pow]; field_simp

lemma n76_m_taylor_rem {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {σ : ℂ} (hσ : ‖σ‖ ≤ sig1) (J : ℕ) :
    ‖bB u σ - ∑ j ∈ Finset.range J, bj u j * σ ^ j‖ ≤ 26 * Kb * (‖σ‖ / rhoB) ^ J := by
  have hσb : σ ∈ ball (0 : ℂ) ρ' := by
    rw [mem_ball_zero_iff]; linarith [sig1_le_rho]
  have hs := Complex.hasSum_taylorSeries_on_ball hd hσb
  have he : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • (σ - 0) ^ n • iteratedDeriv n (bB u) 0 =
      bj u n * σ ^ n := fun n ↦ by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, bj]; ring
  simp_rw [he] at hs
  have hs2 := (hasSum_nat_add_iff' J).2 hs
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self rhoB_pos.le))
  set r := ‖σ‖ / rhoB
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) rhoB_pos.le
  have hr1 : r ≤ 25 / 26 := by
    rw [div_le_iff₀ rhoB_pos]; unfold sig1 at hσ; unfold rhoB; linarith
  have hg : HasSum (fun n : ℕ ↦ Kb * r ^ J * r ^ n) (Kb * r ^ J * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n : ℕ, ‖bj u (n + J) * σ ^ (n + J)‖ ≤ Kb * r ^ J * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow]
    calc ‖bj u (n + J)‖ * ‖σ‖ ^ (n + J) ≤ Kb * rhoB⁻¹ ^ (n + J) * ‖σ‖ ^ (n + J) := by
          gcongr; exact hbj _
      _ = Kb * r ^ J * r ^ n := by
          have hρ := rhoB_pos.ne'
          simp only [r]; rw [inv_pow, div_pow, div_pow, pow_add, pow_add]; field_simp
  rw [← hs2.tsum_eq]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have h26 : (1 - r)⁻¹ ≤ 26 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc Kb * r ^ J * (1 - r)⁻¹ ≤ Kb * r ^ J * 26 := by gcongr
    _ = 26 * Kb * r ^ J := by ring

lemma n76_m_norm_rem_le {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    (τ : ℂ) (J : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 sig1) :
    ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x‖ ≤
      26 * Kb * rhoB⁻¹ ^ J * (x ^ ((J : ℝ) + 1 / 2 - 1) * Real.exp (-(1 / τ).re * x)) := by
  have hx0 := hx.1
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hr := n76_m_taylor_rem hρ' hd hKb hbj (σ := x) (by rw [hn]; exact hx.2) J
  rw [hn] at hr
  rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), rpow_half_eq hx0, RJ]
  have hs : 0 ≤ (√x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * ‖bB u x - ∑ j ∈ Finset.range J, bj u j * x ^ j‖
      ≤ Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * (26 * Kb * (x / rhoB) ^ J) := by gcongr
    _ = 26 * Kb * rhoB⁻¹ ^ J * (x ^ J * (√x)⁻¹ * Real.exp (-(1 / τ).re * x)) := by
        rw [div_pow, inv_pow]; ring

lemma n76_m_continuousOn_rem {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) (τ : ℂ) (J : ℕ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x)
      (Ioc 0 sig1) := by
  intro x hx
  have hx0 := hx.1
  have hb : (x : ℂ) ∈ ball (0 : ℂ) ρ' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    linarith [hx.2, sig1_le_rho]
  have h1 : ContinuousAt (fun x : ℝ ↦ bB u x) x :=
    ContinuousAt.comp (g := bB u) (f := fun x : ℝ ↦ (x : ℂ))
      (hd.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt (by fun_prop)
  have h2 : ContinuousAt (fun x : ℝ ↦ (((√x)⁻¹ : ℝ) : ℂ)) x :=
    (continuous_ofReal.continuousAt).comp
      ((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.2 hx0).ne')
  have h3 : ContinuousAt (fun x : ℝ ↦ ∑ j ∈ Finset.range J, bj u j * (x : ℂ) ^ j) x := by
    fun_prop
  simp only [RJ]
  exact (((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul h2).mul
    (h1.sub h3)).continuousWithinAt

lemma n76_m_integrable_rem {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x)
      (Ioc 0 sig1) := by
  have hb := ((integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) (inv_re_pos hτ)).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0)).const_mul (26 * Kb * rhoB⁻¹ ^ J)
  exact hb.mono' ((n76_m_continuousOn_rem hρ' hd τ J).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
      have := n76_m_norm_rem_le hρ' hd hKb hbj τ J hx
      simpa [one_div] using this))

lemma n76_m_norm_int_rem_le {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x‖ ≤
      26 * Kb * rhoB⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) := by
  have hκ := inv_re_pos hτ
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self rhoB_pos.le))
  have hbi := integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) hκ
  rw [intervalIntegral.integral_of_le sig1_pos.le]
  refine (norm_integral_le_of_norm_le ((hbi.mono_set Ioc_subset_Ioi_self).const_mul
    (26 * Kb * rhoB⁻¹ ^ J)) ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx ↦ n76_m_norm_rem_le hρ' hd hKb hbj τ J hx))).trans ?_
  rw [integral_const_mul, ← realGamma_int (half_pos' J) hκ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hK0)
    (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _))
  exact setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0))

lemma n76_m_DJ_eq {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    DJ u τ J = (∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) -
      ∑ j ∈ Finset.range J, bj u j * Tj τ j := by
  have hrem : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) volume 0 sig1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le]
    exact n76_m_integrable_rem hρ' hd hKb hbj hτ J
  have hsum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range J,
      bj u j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) volume 0 sig1 := by
    have := IntervalIntegrable.sum (Finset.range J)
      (fun j _ ↦ (intervalIntegrable_gI hτ j).const_mul (bj u j))
    convert this using 1; funext x; simp [Finset.sum_apply]
  have hpt : ∀ x ∈ Ι (0 : ℝ) sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x =
      (∑ j ∈ Finset.range J, bj u j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x := by
    intro x hx
    rw [uIoc_of_le sig1_pos.le] at hx
    simp_rw [gI_eq τ _ hx.1]
    rw [RJ, mul_sub, Finset.mul_sum]
    have : ∀ j ∈ Finset.range J, bj u j * (cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ j)
        = cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (bj u j * (x : ℂ) ^ j) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl this]; ring
  have hm : mainI u τ = (∑ j ∈ Finset.range J, bj u j * ∫ x in (0 : ℝ)..sig1,
      gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        ∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x := by
    rw [mainI, intervalIntegral.integral_congr_ae (ae_of_all _ hpt),
      intervalIntegral.integral_add hsum hrem,
      intervalIntegral.integral_finsetSum fun j _ ↦ (intervalIntegrable_gI hτ j).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hg : ∀ j : ℕ, ∫ x in (0 : ℝ)..sig1, gI ((j : ℝ) + 1 / 2) (1 / τ) x =
      τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2) - Tj τ j := fun j ↦ by
    rw [split_gI (inv_re_pos hτ) (half_pos' j), intgI_tau hτ (half_pos' j), Tj]
  rw [DJ, hm]
  simp_rw [hg, mul_sub, Finset.sum_sub_distrib]
  ring

lemma n76_m_DJ_bound {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖DJ u τ J‖ ≤ 26 * Kb * rhoB⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) +
      ∑ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * ‖Tj τ j‖ := by
  rw [n76_m_DJ_eq hρ' hd hKb hbj hτ J]
  refine (norm_sub_le _ _).trans (add_le_add (n76_m_norm_int_rem_le hρ' hd hKb hbj hτ J) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbj j) (norm_nonneg _)

lemma n76_m_DJ_small {u : ℂ → ℂ} {ρ' : ℝ} (hρ' : rhoB < ρ')
    (hd : DifferentiableOn ℂ (bB u) (ball 0 ρ')) (J : ℕ) :
    ∃ C t1 : ℝ, 0 < t1 ∧ ∀ t : ℝ, 0 < t → t ≤ t1 → ‖DJ u t J‖ ≤ C * t ^ ((J : ℝ) + 1 / 2) := by
  obtain ⟨Kb, hK0, hKb, hbj⟩ := n76_m_bj_bound hρ' hd
  set t1 := min 1 (0.9 * sig1 / (J + 1))
  have ht1 : 0 < t1 := lt_min one_pos (by unfold sig1; positivity)
  set C1 := 26 * Kb * rhoB⁻¹ ^ J * Real.Gamma ((J : ℝ) + 1 / 2)
  set C2 := ∑ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) *
    ((J + 2).factorial * (1 / sig1) ^ (J + 2)))
  refine ⟨C1 + C2, t1, ht1, fun t ht htt ↦ ?_⟩
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hκ : (1 / (t : ℂ)).re = 1 / t := by
    rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have ht1' : t ≤ 1 := htt.trans (min_le_left _ _)
  have htJ : t ≤ 0.9 * sig1 / (J + 1) := htt.trans (min_le_right _ _)
  have hb := n76_m_DJ_bound hρ' hd hKb hbj hτ J
  rw [hκ] at hb
  have hpow : (1 / t) ^ (-((J : ℝ) + 1 / 2)) = t ^ ((J : ℝ) + 1 / 2) := by
    rw [one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  rw [hpow] at hb
  refine hb.trans ?_
  have hsum : ∑ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * ‖Tj (t : ℂ) j‖ ≤
      C2 * t ^ ((J : ℝ) + 1 / 2) := by
    simp only [C2]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hsmall : (j : ℝ) - 1 / 2 ≤ 0.9 * sig1 * (1 / (t : ℂ)).re := by
      rw [hκ]
      have : (J + 1 : ℝ) * t ≤ 0.9 * sig1 := by
        rw [le_div_iff₀ (by positivity)] at htJ; linarith
      rw [mul_one_div, le_div_iff₀ ht]
      nlinarith
    have h2 := Tj_le2 hτ hsmall
    rw [hκ] at h2
    have he := exp_neg_div_le sig1_pos ht (J + 2)
    have hKj : 0 ≤ Kb * rhoB⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _)
    have hsj : 0 ≤ sig1 ^ ((j : ℝ) - 1 / 2) := Real.rpow_nonneg sig1_pos.le _
    calc Kb * rhoB⁻¹ ^ j * ‖Tj (t : ℂ) j‖
        ≤ Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * (1 / t))) /
            (1 / t)) := by gcongr
      _ = Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 / t)) * t) := by
          rw [mul_one_div]; field_simp
      _ ≤ Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (t / sig1) ^ (J + 2)) * t) := by gcongr
      _ = Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (1 / sig1) ^ (J + 2))) * (t ^ (J + 3)) := by
          rw [div_pow, one_div_pow, pow_succ t (J + 2)]; ring
      _ ≤ Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (1 / sig1) ^ (J + 2))) * t ^ ((J : ℝ) + 1 / 2) := by
          have hs1 : 0 ≤ 1 / sig1 := by unfold sig1; norm_num
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKj (mul_nonneg (mul_nonneg
            (by norm_num) hsj) (mul_nonneg (by positivity) (pow_nonneg hs1 _))))
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1' (by push_cast; linarith)
  calc 26 * Kb * rhoB⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * t ^ ((J : ℝ) + 1 / 2)) +
        ∑ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * ‖Tj (t : ℂ) j‖
      ≤ C1 * t ^ ((J : ℝ) + 1 / 2) + C2 * t ^ ((J : ℝ) + 1 / 2) := by
        simp only [C1]; linarith [hsum]
    _ = (C1 + C2) * t ^ ((J : ℝ) + 1 / 2) := by ring

end MockTheta.N76
