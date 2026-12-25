module

public import MockTheta.N76FCor95
import Mathlib.Tactic

/-!
# v230 Corollary 95 (c): Lemma P243 (b) of v210 with the rate 1.95

The proof of Lemma P243 (b) of v210 (`V210.lemmaP243_b`) uses of `ρ = 0.26` only the coefficient
bound `|𝔟_j| ≤ K_bρ^{−j}` (the Taylor remainder on `[0, σ₁]`, the sum `Σ(σ₁/ρ)^j`, and
`|c_i| ≤ K·i!·ρ^{−i}`) and `σ₁ < ρ`. The lemmas of that proof are repeated here with `ρ = 1.95`
(`n76_g…`), the coefficient bound being Theorem 240 (b).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

lemma n76_gtaylor_rem {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {σ : ℂ} (hσ : ‖σ‖ ≤ sig1) (J : ℕ) :
    ‖bB u σ - ∑ j ∈ Finset.range J, bj u j * σ ^ j‖ ≤ 26 * Kb * (‖σ‖ / n76_fR) ^ J := by
  obtain ⟨ρ', hρ', hd⟩ := exists_bB_diff hu
  have hσb : σ ∈ ball (0 : ℂ) ρ' := by
    rw [mem_ball_zero_iff]; linarith [sig1_le_rho]
  have hs := Complex.hasSum_taylorSeries_on_ball hd hσb
  have he : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • (σ - 0) ^ n • iteratedDeriv n (bB u) 0 =
      bj u n * σ ^ n := fun n ↦ by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, bj]; ring
  simp_rw [he] at hs
  have hs2 := (hasSum_nat_add_iff' J).2 hs
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self rhoB_pos.le))
  set r := ‖σ‖ / n76_fR
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) n76_fR_pos.le
  have hr1 : r ≤ 25 / 26 := by
    rw [div_le_iff₀ n76_fR_pos]; unfold sig1 at hσ; unfold n76_fR; linarith
  have hg : HasSum (fun n : ℕ ↦ Kb * r ^ J * r ^ n) (Kb * r ^ J * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have hb : ∀ n : ℕ, ‖bj u (n + J) * σ ^ (n + J)‖ ≤ Kb * r ^ J * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow]
    calc ‖bj u (n + J)‖ * ‖σ‖ ^ (n + J) ≤ Kb * n76_fR⁻¹ ^ (n + J) * ‖σ‖ ^ (n + J) := by
          gcongr; exact hbj _
      _ = Kb * r ^ J * r ^ n := by
          have hρ := n76_fR_pos.ne'
          simp only [r]; rw [inv_pow, div_pow, div_pow, pow_add, pow_add]; field_simp
  rw [← hs2.tsum_eq]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have h26 : (1 - r)⁻¹ ≤ 26 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc Kb * r ^ J * (1 - r)⁻¹ ≤ Kb * r ^ J * 26 := by gcongr
    _ = 26 * Kb * r ^ J := by ring


/-! ### The integrals `∫ e^{−σ/τ}σ^{j−1/2}` over `[0, σ₁]` and `[σ₁, ∞)` -/


lemma n76_gnorm_rem_le {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    (τ : ℂ) (J : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 sig1) :
    ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x‖ ≤
      26 * Kb * n76_fR⁻¹ ^ J * (x ^ ((J : ℝ) + 1 / 2 - 1) * Real.exp (-(1 / τ).re * x)) := by
  have hx0 := hx.1
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hr := n76_gtaylor_rem hu hKb hbj (σ := x) (by rw [hn]; exact hx.2) J
  rw [hn] at hr
  rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), rpow_half_eq hx0, RJ]
  have hs : 0 ≤ (√x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * ‖bB u x - ∑ j ∈ Finset.range J, bj u j * x ^ j‖
      ≤ Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * (26 * Kb * (x / n76_fR) ^ J) := by gcongr
    _ = 26 * Kb * n76_fR⁻¹ ^ J * (x ^ J * (√x)⁻¹ * Real.exp (-(1 / τ).re * x)) := by
        rw [div_pow, inv_pow]; ring


lemma n76_gintegrable_rem {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x)
      (Ioc 0 sig1) := by
  have hb := ((integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) (inv_re_pos hτ)).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0)).const_mul (26 * Kb * n76_fR⁻¹ ^ J)
  exact hb.mono' ((continuousOn_rem hu τ J).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
      have := n76_gnorm_rem_le hu hKb hbj τ J hx
      simpa [one_div] using this))

lemma n76_gnorm_int_rem_le {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x‖ ≤
      26 * Kb * n76_fR⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) := by
  have hκ := inv_re_pos hτ
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self rhoB_pos.le))
  have hbi := integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) hκ
  rw [intervalIntegral.integral_of_le sig1_pos.le]
  refine (norm_integral_le_of_norm_le ((hbi.mono_set Ioc_subset_Ioi_self).const_mul
    (26 * Kb * n76_fR⁻¹ ^ J)) ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx ↦ n76_gnorm_rem_le hu hKb hbj τ J hx))).trans ?_
  rw [integral_const_mul, ← realGamma_int (half_pos' J) hκ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hK0)
    (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _))
  exact setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0))


lemma n76_gDJ_eq {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    DJ u τ J = (∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) -
      ∑ j ∈ Finset.range J, bj u j * Tj τ j := by
  have hrem : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) volume 0 sig1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le]
    exact n76_gintegrable_rem hu hKb hbj hτ J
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


lemma n76_gDJ_bound {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖DJ u τ J‖ ≤ 26 * Kb * n76_fR⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) +
      ∑ j ∈ Finset.range J, Kb * n76_fR⁻¹ ^ j * ‖Tj τ j‖ := by
  rw [n76_gDJ_eq hu hKb hbj hτ J]
  refine (norm_sub_le _ _).trans (add_le_add (n76_gnorm_int_rem_le hu hKb hbj hτ J) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbj j) (norm_nonneg _)

lemma n76_gcB_bound {u : ℂ → ℂ} {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    (i : ℕ) : ‖cB u i‖ ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π *
      (i.factorial * n76_fR⁻¹ ^ i) := by
  rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos (half_pos' i)).le]
  calc ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * ‖bj u i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
      ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * (Kb * n76_fR⁻¹ ^ i) * (√π * i.factorial) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbj i) (norm_nonneg _)) (gamma_half_le i)
          (Real.Gamma_pos_of_pos (half_pos' i)).le
          (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _)))
    _ = _ := by ring

lemma n76_ggeom26 (J : ℕ) : ∑ j ∈ Finset.range J, (sig1 / n76_fR) ^ j ≤ 26 := by
  have h0 : 0 ≤ sig1 / n76_fR := div_nonneg sig1_pos.le n76_fR_pos.le
  have h1 : sig1 / n76_fR < 1 := by unfold sig1 n76_fR; norm_num
  calc ∑ j ∈ Finset.range J, (sig1 / n76_fR) ^ j ≤ ∑' j : ℕ, (sig1 / n76_fR) ^ j :=
        Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg h0 j) (summable_geometric_of_lt_one h0 h1)
    _ ≤ 26 := by rw [tsum_geometric_of_lt_one h0 h1]; unfold sig1 n76_fR; norm_num

/-- `𝔐_J(ϰ) = max{Γ(x + ½)(ρϰ)^{−x} : min(J, 0.9σ₁ϰ) ≤ x ≤ J}`. -/
def n76_gMJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * sig1 * κ)) J)

lemma n76_gle_MJ {J : ℕ} {κ : ℝ} (hκ : 0 < κ) {x : ℝ}
    (hx : x ∈ Icc (min (J : ℝ) (0.9 * sig1 * κ)) J) :
    Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x) ≤ n76_gMJ J κ := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * sig1 * κ) :=
    le_min (Nat.cast_nonneg J) (by have := sig1_pos; positivity)
  have hc : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x))
      (Icc (min (J : ℝ) (0.9 * sig1 * κ)) J) := by
    intro y hy
    have hy0 : 0 < y + 1 / 2 := by linarith [hy.1]
    have hG : ContinuousAt Real.Gamma (y + 1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        intro h; linarith).continuousAt
    have h1 : ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + 1 / 2)) y :=
      ContinuousAt.comp (g := Real.Gamma) hG (by fun_prop)
    have h2 : ContinuousAt (fun x : ℝ ↦ (n76_fR * κ) ^ (-x)) y :=
      (Real.continuousAt_const_rpow (mul_pos n76_fR_pos hκ).ne').comp continuous_neg.continuousAt
    exact (h1.mul h2).continuousWithinAt
  exact le_csSup (isCompact_Icc.bddAbove_image hc) (mem_image_of_mem _ hx)

lemma n76_gMJ_J {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (n76_fR * κ) ^ (-(J : ℝ)) ≤ n76_gMJ J κ :=
  n76_gle_MJ hκ ⟨min_le_left _ _, le_rfl⟩

lemma n76_gMJ_nonneg {J : ℕ} {κ : ℝ} (hκ : 0 < κ) : 0 ≤ n76_gMJ J κ :=
  (mul_nonneg (Real.Gamma_pos_of_pos (half_pos' J)).le
    (Real.rpow_nonneg (mul_pos n76_fR_pos hκ).le _)).trans (n76_gMJ_J hκ)

lemma n76_grpow_split {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    n76_fR⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2)) = (n76_fR * κ) ^ (-(j : ℝ)) * κ ^ (-(1 / 2 : ℝ)) := by
  rw [show -((j : ℝ) + 1 / 2) = -(j : ℝ) + -(1 / 2) by ring, Real.rpow_add hκ,
    Real.mul_rpow n76_fR_pos.le hκ.le, Real.rpow_neg n76_fR_pos.le, Real.rpow_natCast, inv_pow]
  ring

/-- `|D_J| ≤ K_b(26 + J)𝔐_J(ϰ)ϰ^{−1/2} + 260K_bσ₁^{−1/2}e^{−σ₁ϰ}/ϰ`. -/
lemma n76_gDJ_bound2 {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ} (hK0 : 0 ≤ Kb)
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖DJ u τ J‖ ≤ Kb * (26 + J) * n76_gMJ J (1 / τ).re * (1 / τ).re ^ (-(1 / 2 : ℝ)) +
      260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * (1 / τ).re)) / (1 / τ).re := by
  set κ := (1 / τ).re
  have hκ : 0 < κ := inv_re_pos hτ
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hM := n76_gMJ_nonneg (J := J) hκ
  have hb := n76_gDJ_bound hu hKb hbj hτ J
  have h1 : 26 * Kb * n76_fR⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) ≤
      26 * Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by
    rw [show 26 * Kb * n76_fR⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) =
      26 * Kb * (Real.Gamma ((J : ℝ) + 1 / 2) * (n76_fR⁻¹ ^ J * κ ^ (-((J : ℝ) + 1 / 2)))) by ring,
      n76_grpow_split hκ, ← mul_assoc (Real.Gamma _), mul_assoc (26 * Kb) (n76_gMJ J κ)]
    gcongr
    exact n76_gMJ_J hκ
  set A : ℕ → ℝ := fun j ↦ 10 * Kb * (√sig1)⁻¹ * (sig1 / n76_fR) ^ j * Real.exp (-(sig1 * κ)) / κ
  have h2 : ∀ j ∈ Finset.range J, Kb * n76_fR⁻¹ ^ j * ‖Tj τ j‖ ≤ A j + Kb * n76_gMJ J κ *
      κ ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hKj : 0 ≤ Kb * n76_fR⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _)
    have hA : 0 ≤ A j := by
      simp only [A]; have := sig1_pos; have := n76_fR_pos; positivity
    have hB : 0 ≤ Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by positivity
    by_cases hc : (j : ℝ) - 1 / 2 ≤ 0.9 * sig1 * κ
    · have h := Tj_le2 hτ hc
      have e : Kb * n76_fR⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * κ)) / κ) =
          A j := by
        simp only [A]
        rw [show (j : ℝ) - 1 / 2 = (j : ℝ) + 1 / 2 - 1 by ring, rpow_half_eq sig1_pos, div_pow,
          inv_pow]
        ring
      calc Kb * n76_fR⁻¹ ^ j * ‖Tj τ j‖
          ≤ Kb * n76_fR⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * κ)) / κ) :=
            mul_le_mul_of_nonneg_left h hKj
        _ ≤ A j + Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by rw [e]; linarith
    · push Not at hc
      have hmem : (j : ℝ) ∈ Icc (min (J : ℝ) (0.9 * sig1 * κ)) J :=
        ⟨(min_le_right _ _).trans (by linarith), hjJ.le⟩
      have hM' := n76_gle_MJ hκ hmem
      calc Kb * n76_fR⁻¹ ^ j * ‖Tj τ j‖
          ≤ Kb * n76_fR⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) * κ ^ (-((j : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (Tj_le1 hτ j) hKj
        _ = Kb * (Real.Gamma ((j : ℝ) + 1 / 2) * (n76_fR * κ) ^ (-(j : ℝ))) *
            κ ^ (-(1 / 2 : ℝ)) := by
            rw [show Kb * n76_fR⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) *
              κ ^ (-((j : ℝ) + 1 / 2))) = Kb * Real.Gamma ((j : ℝ) + 1 / 2) *
                (n76_fR⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2))) by ring, n76_grpow_split hκ]
            ring
        _ ≤ Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ A j + Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : ∑ j ∈ Finset.range J, (A j + Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ))) ≤
      260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ +
        J * (Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs : ∑ j ∈ Finset.range J, A j = 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ *
        ∑ j ∈ Finset.range J, (sig1 / n76_fR) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [A]; ring
    have hc0 : 0 ≤ 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ := by positivity
    have := mul_le_mul_of_nonneg_left (n76_ggeom26 J) hc0
    have e : 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ * 26 =
        260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ := by ring
    rw [hs]; linarith
  calc ‖DJ u τ J‖ ≤ _ := hb
    _ ≤ 26 * Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) + (260 * Kb * (√sig1)⁻¹ *
        Real.exp (-(sig1 * κ)) / κ + J * (Kb * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)))) :=
        add_le_add h1 ((Finset.sum_le_sum h2).trans h3)
    _ = _ := by ring


lemma n76_gX_bound {u : ℂ → ℂ} {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ2 : ‖τ‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) (hτκ : ‖τ‖ * κ ≤ 1) {J : ℕ} (hJ : 1 ≤ J) :
    ‖cexp (τ / 8) * (∑ i ∈ Finset.range J, cB u i * τ ^ i) -
        ∑ k ∈ Finset.range J, dK u k * τ ^ k‖ ≤
      4 * (‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π) * Real.exp (n76_fR / 8) * J *
        n76_gMJ J κ := by
  set cc := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π
  have hcc : 0 ≤ cc := by positivity
  have hr := sum_reindex (cB u) τ J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), cB u i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = dK u k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set T := ‖τ‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hρ0 := n76_fR_pos
  have hterm : ∀ i ∈ Finset.range J, ‖cexp (τ / 8) * (cB u i * τ ^ i) -
      cB u i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖ ≤
      2 * cc * (T / n76_fR) ^ J * J.factorial * ((n76_fR / 8) ^ (J - i) / (J - i).factorial) := by
    intro i hi
    have hiJ : i < J := Finset.mem_range.1 hi
    have e : cexp (τ / 8) * (cB u i * τ ^ i) -
        cB u i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial =
        cB u i * τ ^ i * (cexp (τ / 8) -
          ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial) := by ring
    rw [e, norm_mul, norm_mul, norm_pow]
    have h8 : ‖τ / 8‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
    have hn : 0 < J - i := by omega
    have hb := Complex.exp_bound h8 hn
    have hfp : (0 : ℝ) < (J - i).factorial := by exact_mod_cast Nat.factorial_pos _
    have hq : (((J - i).succ : ℕ) : ℝ) * (((J - i).factorial : ℝ) * (J - i : ℕ))⁻¹ ≤
        2 / (J - i).factorial := by
      have hn1 : (1 : ℝ) ≤ ((J - i : ℕ) : ℝ) := by exact_mod_cast hn
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hfp]
      push_cast; nlinarith
    have hb' : ‖cexp (τ / 8) - ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖ ≤
        2 * (T / 8) ^ (J - i) / (J - i).factorial := by
      refine hb.trans ?_
      rw [norm_div, show ‖(8 : ℂ)‖ = 8 by norm_num]
      calc (T / 8) ^ (J - i) * ((((J - i).succ : ℕ) : ℝ) * (((J - i).factorial : ℝ) *
            (J - i : ℕ))⁻¹) ≤ (T / 8) ^ (J - i) * (2 / (J - i).factorial) := by gcongr
        _ = _ := by ring
    have hci := n76_gcB_bound hK0 hbj (u := u) i
    have hfi : (i.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hiJ.le
    calc ‖cB u i‖ * T ^ i * ‖cexp (τ / 8) -
          ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖
        ≤ cc * (i.factorial * n76_fR⁻¹ ^ i) * T ^ i * (2 * (T / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
      _ = 2 * cc * (T / n76_fR) ^ J * i.factorial * ((n76_fR / 8) ^ (J - i) /
            (J - i).factorial) := by
          rw [← Nat.add_sub_cancel' hiJ.le]
          simp only [Nat.add_sub_cancel_left, div_pow, pow_add, inv_pow]
          field_simp
      _ ≤ 2 * cc * (T / n76_fR) ^ J * J.factorial * ((n76_fR / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hs := sum_refl_le_exp (x := n76_fR / 8) (by positivity) J
  have hκ1 : (T / n76_fR) ^ J ≤ (n76_fR * κ) ^ (-(J : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_inv, div_eq_mul_inv, mul_comm T]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ0.le)
    rw [← one_div, le_div_iff₀ hκ]; exact hτκ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hfJ : (J.factorial : ℝ) ≤ 2 * J * Real.Gamma ((J : ℝ) + 1 / 2) := by
    refine (fact_le_gamma J).trans ?_
    have hs : √((J : ℝ) + 1 / 2) ≤ 2 * J := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_right hs (Real.Gamma_pos_of_pos (half_pos' J)).le
  have hM := n76_gMJ_J (J := J) hκ
  have hG0 : 0 ≤ Real.Gamma ((J : ℝ) + 1 / 2) := (Real.Gamma_pos_of_pos (half_pos' J)).le
  have hp0 : 0 ≤ (T / n76_fR) ^ J := by positivity
  have hf0 : (0 : ℝ) ≤ J.factorial := by positivity
  calc 2 * cc * (T / n76_fR) ^ J * J.factorial *
        ∑ i ∈ Finset.range J, (n76_fR / 8) ^ (J - i) / ((J - i).factorial : ℝ)
      ≤ 2 * cc * (T / n76_fR) ^ J * J.factorial * Real.exp (n76_fR / 8) := by gcongr
    _ ≤ 2 * cc * (n76_fR * κ) ^ (-(J : ℝ)) * (2 * J * Real.Gamma ((J : ℝ) + 1 / 2)) *
        Real.exp (n76_fR / 8) := by gcongr
    _ = 4 * cc * Real.exp (n76_fR / 8) * J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (n76_fR * κ) ^ (-(J : ℝ))) := by ring
    _ ≤ 4 * cc * Real.exp (n76_fR / 8) * J * n76_gMJ J κ := by gcongr


/-- Lemma P243 (b) of v210 with `ρ = 1.95` in place of `0.26`, for any `u` with `Hyp240`,
`Hyp241b` whose `𝔟 = bB u` has `|𝔟_j| ≤ K·1.95^{−j}`. -/
theorem n76_cor95_c_gen {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u)
    (hbR : ∃ K, ∀ j, ‖bj u j‖ ≤ K * n76_fR⁻¹ ^ j) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.2445 / t) +
        C * Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
          (Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n76_gMJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨C2, hC2⟩ := formula1 hu hb
  obtain ⟨Kb1, hK01, hKb1, -⟩ := bj_bound hu
  obtain ⟨Kb2, hKb2⟩ := hbR
  obtain ⟨Kb, hKbd⟩ : ∃ Kb, Kb = max Kb1 Kb2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ Kb := hKbd ▸ le_max_of_le_left hK01
  have hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb := fun σ hσ ↦
    (hKb1 σ hσ).trans (hKbd ▸ le_max_left _ _)
  have hbj : ∀ j, ‖bj u j‖ ≤ Kb * n76_fR⁻¹ ^ j := fun j ↦
    (hKb2 j).trans (mul_le_mul_of_nonneg_right (hKbd ▸ le_max_right _ _)
      (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _))
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (n76_fR / 8)
  set e := Real.exp 1
  set s1 := (√sig1)⁻¹
  have hCX : 0 ≤ CX := by positivity
  have hs1 : 0 ≤ s1 := by positivity
  refine ⟨|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|,
    fun t σ J ht ht1 hσ hJ ↦ ?_⟩
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC2 t σ ht ht1 hσ
  have h3J := h3 J
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  set κ := (1 / τ).re
  obtain ⟨hκ, hτκ, hτ2, hq4, hq16⟩ := tau_facts ht ht1 hσ
  have hτre : 0 < τ.re := by simpa [τ] using ht
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM := n76_gMJ_nonneg (J := J) hκ
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith) |>.trans le_rfl
  set E := cexp (A0 / τ)
  have hE : ‖E‖ = Real.exp (A0 * κ) := by
    simp only [E, κ]
    rw [Complex.norm_exp, show (A0 : ℂ) / τ = (A0 : ℂ) * (1 / τ) by ring, re_ofReal_mul]
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  have hP : ‖P‖ ≤ e * (√t)⁻¹ := norm_pref_le ht ht1
  set sq := ((√(2 / √5) : ℝ) : ℂ)
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, cB u i * τ ^ i) -
    ∑ k ∈ Finset.range J, dK u k * τ ^ k
  have hF : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, bj u j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, cB u i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [cB]; ring
  rw [hF] at h3J
  have hsq : sq * ∑ j ∈ Finset.range J, V190.aP j * τ ^ j =
      ∑ k ∈ Finset.range J, dK u k * τ ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← coeff_eq hu hb k]; ring
  have hid : V189.gc 1 τ - sq * E * ∑ j ∈ Finset.range J, V190.aP j * τ ^ j =
      E * X + E * (P * (DJ u τ J + ε₁)) + ε₂ := by
    rw [h3J]; simp only [X, P]
    linear_combination (-E) * hsq
  rw [hid]
  -- the pieces
  have hX := n76_gX_bound hK0 hbj hτ2 hκ hτκ hJ (u := u)
  have hD := n76_gDJ_bound2 hu hK0 hKb hbj hτre J
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have he1 : 0 ≤ Real.exp (-(sig1 * κ)) := (Real.exp_pos _).le
  have hPD : ‖P‖ * ‖DJ u τ J‖ ≤ e * (108 * Kb * (J * n76_gMJ J κ) + 4160 * Kb * s1 *
      Real.exp (-(sig1 * κ))) := by
    have hb1 : (√t)⁻¹ * ‖DJ u τ J‖ ≤ 108 * Kb * (J * n76_gMJ J κ) + 4160 * Kb * s1 *
        Real.exp (-(sig1 * κ)) := by
      have hsi : 0 ≤ (√t)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left hD hsi
      refine this.trans ?_
      have ea : (√t)⁻¹ * (Kb * (26 + J) * n76_gMJ J κ * κ ^ (-(1 / 2 : ℝ)) +
          260 * Kb * s1 * Real.exp (-(sig1 * κ)) / κ) =
          Kb * (26 + J) * n76_gMJ J κ * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          260 * Kb * s1 * Real.exp (-(sig1 * κ)) * ((√t)⁻¹ / κ) := by ring
      rw [ea]
      have hA : 0 ≤ Kb * (26 + J) * n76_gMJ J κ := by positivity
      have hB : 0 ≤ 260 * Kb * s1 * Real.exp (-(sig1 * κ)) := by positivity
      have i1 := mul_le_mul_of_nonneg_left hq4 hA
      have i2 := mul_le_mul_of_nonneg_left hq16 hB
      have i3 : Kb * (26 + J) * n76_gMJ J κ * 4 ≤ 108 * Kb * (J * n76_gMJ J κ) := by
        have : (26 + (J : ℝ)) * 4 ≤ 108 * J := by linarith
        have h0 : 0 ≤ Kb * n76_gMJ J κ := mul_nonneg hK0 hM
        nlinarith
      linarith
    calc ‖P‖ * ‖DJ u τ J‖ ≤ e * (√t)⁻¹ * ‖DJ u τ J‖ :=
          mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = e * ((√t)⁻¹ * ‖DJ u τ J‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hPe : ‖P‖ * ‖ε₁‖ ≤ e * |C2| * Real.exp (-(sig1 * κ)) := by
    have hC : ‖ε₁‖ ≤ |C2| * t * Real.exp (-(sig1 * κ)) :=
      h1.trans (by gcongr; exact le_abs_self _)
    have hts : (√t)⁻¹ * t = √t := by
      rw [inv_mul_eq_iff_eq_mul₀ hst.ne', Real.mul_self_sqrt ht.le]
    have htt : (√t)⁻¹ * t ≤ 1 := by rw [hts]; exact hst1
    calc ‖P‖ * ‖ε₁‖ ≤ (e * (√t)⁻¹) * (|C2| * t * Real.exp (-(sig1 * κ))) :=
          mul_le_mul hP hC (norm_nonneg _) (by positivity)
      _ = e * |C2| * Real.exp (-(sig1 * κ)) * ((√t)⁻¹ * t) := by ring
      _ ≤ e * |C2| * Real.exp (-(sig1 * κ)) * 1 :=
          mul_le_mul_of_nonneg_left htt (by positivity)
      _ = _ := by ring
  have hε2 : ‖ε₂‖ ≤ |C2| * (√t)⁻¹ * Real.exp (0.2445 / t) :=
    h2.trans (by gcongr; exact le_abs_self _)
  have hEA : 0 ≤ Real.exp (A0 * κ) := (Real.exp_pos _).le
  have hsum : ‖X‖ + (‖P‖ * ‖DJ u τ J‖ + ‖P‖ * ‖ε₁‖) ≤
      (|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) *
        (Real.exp (-(sig1 * κ)) + J * n76_gMJ J κ) := by
    have hJM : 0 ≤ (J : ℝ) * n76_gMJ J κ := by positivity
    have hX' : ‖X‖ ≤ CX * (J * n76_gMJ J κ) := by
      have := hX; simp only [CX] at this ⊢; linarith
    have hc0 : 0 ≤ |C2| := abs_nonneg _
    have he0 : 0 ≤ e := by positivity
    have hk1 : 0 ≤ e * 108 * Kb := by positivity
    have hk2 : 0 ≤ e * 4160 * Kb * s1 := by positivity
    have hL : ‖X‖ + (‖P‖ * ‖DJ u τ J‖ + ‖P‖ * ‖ε₁‖) ≤ CX * (J * n76_gMJ J κ) +
        e * (108 * Kb * (J * n76_gMJ J κ) + 4160 * Kb * s1 * Real.exp (-(sig1 * κ))) +
        e * |C2| * Real.exp (-(sig1 * κ)) := by linarith
    have hdiff : (|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) *
        (Real.exp (-(sig1 * κ)) + J * n76_gMJ J κ) - (CX * (J * n76_gMJ J κ) +
        e * (108 * Kb * (J * n76_gMJ J κ) + 4160 * Kb * s1 * Real.exp (-(sig1 * κ))) +
        e * |C2| * Real.exp (-(sig1 * κ))) =
        (|C2| + e * 4160 * Kb * s1 + e * |C2|) * (J * n76_gMJ J κ) +
          (|C2| + CX + e * 108 * Kb) * Real.exp (-(sig1 * κ)) := by ring
    have hpos : 0 ≤ (|C2| + e * 4160 * Kb * s1 + e * |C2|) * (J * n76_gMJ J κ) +
        (|C2| + CX + e * 108 * Kb) * Real.exp (-(sig1 * κ)) := by positivity
    linarith
  calc ‖E * X + E * (P * (DJ u τ J + ε₁)) + ε₂‖
      ≤ ‖E‖ * (‖X‖ + (‖P‖ * ‖DJ u τ J‖ + ‖P‖ * ‖ε₁‖)) + ‖ε₂‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, mul_add]
        gcongr
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ Real.exp (A0 * κ) * ((|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) *
          (Real.exp (-(sig1 * κ)) + J * n76_gMJ J κ)) + |C2| * (√t)⁻¹ * Real.exp (0.2445 / t) := by
        rw [hE]; gcongr
    _ ≤ _ := by
        have hC : |C2| ≤ |C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2| := by
          have : 0 ≤ e * |C2| := by positivity
          have : 0 ≤ e * 108 * Kb := by positivity
          have : 0 ≤ e * 4160 * Kb * s1 := by positivity
          linarith
        have h0 : 0 ≤ (√t)⁻¹ * Real.exp (0.2445 / t) := by positivity
        have := mul_le_mul_of_nonneg_right hC h0
        have e3 : Real.exp (A0 * κ) * ((|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 +
            e * |C2|) * (Real.exp (-(sig1 * κ)) + J * n76_gMJ J κ)) =
            (|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) * Real.exp (A0 * κ) *
              (Real.exp (-(sig1 * κ)) + J * n76_gMJ J κ) := by ring
        rw [e3]
        linarith

/-- **Corollary 95 (c)** of v230: for `0 < t ≤ 1/2`, `|σ| ≤ λ = √15`, `τ = t(1 + iσ)`,
`ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g₁(τ) − (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} α_jτ^j| ≤ C·t^{−1/2}e^{0.2445/t} +
C·e^{A₀ϰ}(e^{−ϰ/4} + J·max{Γ(x + ½)(1.95ϰ)^{−x} : min(J, 0.225ϰ) ≤ x ≤ J})`.

Scope: `α_j = aP j`, `g₁ = V189.gc 1`, the maximum is `n76_gMJ J ϰ` (over real `x`, as in
`V210.lemmaP243_b`); `t₀ = 1/2`; `𝔟 = bB uL` of Lemma P242 of v210 for the function `uL` of
Lemma P240. The coefficient bound of Theorem 240 (b), `|𝔟_j| ≤ K·1.95^{−j}`, is the hypothesis
`h240`; the proof is that of Lemma P243 (b) with `ρ = 1.95`.

[formalises: v230 Corollary 95 (c, given Theorem 240 (b))] -/
theorem n76_cor95_c (h240 : ∃ K, ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.2445 / t) +
        C * Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
          (Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n76_gMJ J (1 / ((t : ℂ) * (1 + σ * I))).re) :=
  n76_cor95_c_gen hyp240_uL hyp241b_uL h240

/-- **Corollary 95** of v230, (a), (b) and (c) (see `n76_cor95_a`, `n76_cor95_b`, `n76_cor95_c`
for the scope), from the coefficient bound `|𝔟_j| ≤ K·1.95^{−j}` of Theorem 240 (b) (which gives
Theorem 240 (c) by Lemma P243 (a) of v210, `n76_aP_bound`).

[formalises: v230 Corollary 95 (given Theorem 240)] -/
theorem n76_cor95 (h240 : ∃ K, ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) :
    (∃ C, ∀ n : ℝ, 0 ≤ n → (Summable fun j ↦ ‖V190.aP j * Z7.z7_bess A0 n j‖) ∧
      ∀ J : ℕ, ‖n76_fM n - MJn J n‖ ≤ C * (A0 / n76_fR) ^ J * Real.exp (2 * √(A0 * n))) ∧
    (∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(V189.OE n : ℂ) - n76_fM n - (-1) ^ n * (WJ V190.bP ⌊√(n : ℝ) / 4⌋₊ n : ℂ)‖ ≤
        C * Real.exp (0.994 * √(n : ℝ))) ∧
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.2445 / t) +
        C * Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
          (Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * n76_gMJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨K, hK⟩ := h240
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  have hc := n76_aP_bound n76_fR_pos hK0 hK
  exact ⟨n76_cor95_a hc, n76_cor95_b hc, n76_cor95_c ⟨K, hK⟩⟩

end MockTheta.N76
