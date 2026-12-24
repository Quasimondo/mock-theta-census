module

public import MockTheta.N76FCor95
import Mathlib.Tactic

/-!
# v232 Lemma P305: the cut series at `q = 1` with `γ₀ = A₀` and the rate `1.95`

The proof of Lemma P243 (b) of v210 (`V210.lemmaP243_b`) with `γ₀ = A₀` in the place of `σ₁`,
`ρ₁ = 1.95` in the place of `ρ`, and any `Λ` in the place of `√15`. The function `𝔟` on
`[0, γ₀]` is the continuation `n76_fB` of Theorem 240 (b) of v230 (its Taylor series); the
lemmas of that proof are repeated with these constants (`n76_p…`). Lemma P304 (b) of v232 is a
hypothesis (`n76_HypP304`), as is the coefficient bound of Theorem 240 (b).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

lemma n76_A0_lt_R : A0 < n76_fR := by
  have := A0_le_half; norm_num [n76_fR]; linarith

/-- The Taylor remainder of `𝔟` on `|σ| ≤ γ₀ = A₀`. -/
lemma n76_ptaylor_rem {Kb : ℝ} (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {σ : ℂ} (hσ : ‖σ‖ ≤ A0) (J : ℕ) :
    ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤ 26 * Kb * (‖σ‖ / n76_fR) ^ J := by
  have hR := n76_fR_pos
  have hσR : ‖σ‖ < n76_fR := hσ.trans_lt n76_A0_lt_R
  refine (n76_fB_tail hbj hσR J).trans ?_
  have hq : ‖σ‖ / n76_fR ≤ 0.26 := by
    have := n76_A0R
    calc ‖σ‖ / n76_fR ≤ A0 / n76_fR := by gcongr
      _ ≤ 0.26 := this
  have hq0 : 0 ≤ ‖σ‖ / n76_fR := by positivity
  have h1 : (1 - ‖σ‖ / n76_fR)⁻¹ ≤ 26 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [div_eq_mul_inv]
  calc Kb * (‖σ‖ / n76_fR) ^ J * (1 - ‖σ‖ / n76_fR)⁻¹ ≤ Kb * (‖σ‖ / n76_fR) ^ J * 26 := by
        gcongr
    _ = _ := by ring

lemma n76_psplit_gI {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..A0, gI s w x =
      (∫ x in Ioi (0 : ℝ), gI s w x) - ∫ x in Ioi A0, gI s w x := by
  have hi := integrable_gI hs hw
  rw [intervalIntegral.integral_of_le n76_A0_pos.le, ← Ioc_union_Ioi_eq_Ioi n76_A0_pos.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi n76_A0_pos.le))]
  ring

lemma n76_pnorm_tail_gI_le {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ‖∫ x in Ioi A0, gI s w x‖ ≤ Real.Gamma s * w.re ^ (-s) := by
  have hb := integrableOn_rpow_exp (a := s - 1) (by linarith) hw
  have h1 : ‖∫ x in Ioi A0, gI s w x‖ ≤ ∫ x in Ioi A0, x ^ (s - 1) * Real.exp (-w.re * x) :=
    norm_integral_le_of_norm_le (hb.mono_set (Ioi_subset_Ioi n76_A0_pos.le))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
        (norm_gI s w (n76_A0_pos.trans hx)).le))
  refine h1.trans ?_
  rw [← realGamma_int hs hw]
  exact setIntegral_mono_set hb ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioi_subset_Ioi n76_A0_pos.le))

/-- `x^a ≤ σ₁^a·e^{a⁺(x − σ₁)/σ₁}` for `x ≥ σ₁` (concavity of the logarithm). -/
lemma n76_prpow_le_exp_lin {a x : ℝ} (hx : A0 ≤ x) :
    x ^ a ≤ A0 ^ a * Real.exp (max a 0 * (x - A0) / A0) := by
  have h0 := n76_A0_pos
  have hx0 : 0 < x := h0.trans_le hx
  have e : x ^ a = A0 ^ a * (x / A0) ^ a := by
    rw [Real.div_rpow hx0.le h0.le]; field_simp
  rw [e]
  gcongr
  have hy : 1 ≤ x / A0 := by rw [le_div_iff₀ h0]; linarith
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    have hl := Real.log_le_sub_one_of_pos (show 0 < x / A0 by linarith)
    have : (x - A0) / A0 = x / A0 - 1 := by field_simp
    rw [mul_div_assoc, this, mul_comm]
    exact mul_le_mul_of_nonneg_left hl ha
  · rw [max_eq_right ha.le, zero_mul, zero_div, Real.exp_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy ha.le

lemma n76_pnorm_tail_gI_small {w : ℂ} (hw : 0 < w.re) {s : ℝ}
    (hsmall : s - 1 ≤ 0.9 * A0 * w.re) :
    ‖∫ x in Ioi A0, gI s w x‖ ≤ 10 * A0 ^ (s - 1) * Real.exp (-(A0 * w.re)) / w.re := by
  set κ := w.re
  set a := s - 1
  set b := max a 0 / A0
  have h0 := n76_A0_pos
  have hb0 : 0 ≤ b := div_nonneg (le_max_right _ _) h0.le
  have hb9 : b ≤ 0.9 * κ := by
    rw [div_le_iff₀ h0]
    rcases le_or_gt 0 a with ha | ha
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right ha.le]; positivity
  have hk : 0 < κ - b := by linarith
  set g : ℝ → ℝ := fun x ↦ A0 ^ a * Real.exp (-(b * A0)) * Real.exp (-(κ - b) * x)
  have hgi : IntegrableOn g (Ioi A0) :=
    (exp_neg_integrableOn_Ioi A0 hk).const_mul _
  have h1 : ‖∫ x in Ioi A0, gI s w x‖ ≤ ∫ x in Ioi A0, g x := by
    refine norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx ↦ ?_))
    have hx : A0 < x := hx
    rw [norm_gI s w (h0.trans hx)]
    have h2 := n76_prpow_le_exp_lin (a := a) hx.le
    calc x ^ a * Real.exp (-κ * x)
        ≤ A0 ^ a * Real.exp (max a 0 * (x - A0) / A0) * Real.exp (-κ * x) := by gcongr
      _ = g x := by
          simp only [g, b]
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  refine h1.trans ?_
  have h3 : ∫ x in Ioi A0, g x =
      A0 ^ a * Real.exp (-(b * A0)) * (Real.exp (-(κ - b) * A0) / (κ - b)) := by
    simp only [g]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
  rw [h3]
  have h4 : Real.exp (-(b * A0)) * Real.exp (-(κ - b) * A0) = Real.exp (-(A0 * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 / (κ - b) ≤ 10 / κ := by
    rw [div_le_div_iff₀ hk hw]; linarith
  have hsa : 0 ≤ A0 ^ a := Real.rpow_nonneg h0.le _
  calc A0 ^ a * Real.exp (-(b * A0)) * (Real.exp (-(κ - b) * A0) / (κ - b))
      = A0 ^ a * Real.exp (-(A0 * κ)) * (1 / (κ - b)) := by
        rw [← h4]; ring
    _ ≤ A0 ^ a * Real.exp (-(A0 * κ)) * (10 / κ) := by gcongr
    _ = 10 * A0 ^ a * Real.exp (-(A0 * κ)) / κ := by ring

/-- The main integral of Lemma P242 (b). -/
def n76_pmainI (τ : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..A0, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_fB x

/-- `∫_{σ₁}^∞ e^{−σ/τ}σ^{j−1/2} dσ`. -/
def n76_pTj (τ : ℂ) (j : ℕ) : ℂ := ∫ x in Ioi A0, gI ((j : ℝ) + 1 / 2) (1 / τ) x

/-- `𝔟(σ) − Σ_{j<J} 𝔟_jσ^j`. -/
def n76_pRJ (J : ℕ) (σ : ℂ) : ℂ := n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j

lemma n76_pnorm_rem_le {Kb : ℝ}
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    (τ : ℂ) (J : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 A0) :
    ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x‖ ≤
      26 * Kb * n76_fR⁻¹ ^ J * (x ^ ((J : ℝ) + 1 / 2 - 1) * Real.exp (-(1 / τ).re * x)) := by
  have hx0 := hx.1
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hr := n76_ptaylor_rem hKb hbj (σ := x) (by rw [hn]; exact hx.2) J
  rw [hn] at hr
  rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), rpow_half_eq hx0, n76_pRJ]
  have hs : 0 ≤ (√x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * ‖n76_fB x - ∑ j ∈ Finset.range J, bj uL j * x ^ j‖
      ≤ Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * (26 * Kb * (x / n76_fR) ^ J) := by gcongr
    _ = 26 * Kb * n76_fR⁻¹ ^ J * (x ^ J * (√x)⁻¹ * Real.exp (-(1 / τ).re * x)) := by
        rw [div_pow, inv_pow]; ring

lemma n76_pcontinuousOn_rem {Kb : ℝ} (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j) (τ : ℂ)
    (J : ℕ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x)
      (Ioc 0 A0) := by
  have hd := n76_fB_diff hbj
  intro x hx
  have hx0 := hx.1
  have hb : (x : ℂ) ∈ ball (0 : ℂ) n76_fR := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    linarith [hx.2, n76_A0_lt_R]
  have h1 : ContinuousAt (fun x : ℝ ↦ n76_fB x) x :=
    ContinuousAt.comp (g := n76_fB) (f := fun x : ℝ ↦ (x : ℂ))
      (hd.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt (by fun_prop)
  have h2 : ContinuousAt (fun x : ℝ ↦ (((√x)⁻¹ : ℝ) : ℂ)) x :=
    (continuous_ofReal.continuousAt).comp
      ((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.2 hx0).ne')
  have h3 : ContinuousAt (fun x : ℝ ↦ ∑ j ∈ Finset.range J, bj uL j * (x : ℂ) ^ j) x := by
    fun_prop
  simp only [n76_pRJ]
  exact (((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul h2).mul
    (h1.sub h3)).continuousWithinAt

lemma n76_pintegrable_rem {Kb : ℝ}
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x)
      (Ioc 0 A0) := by
  have hb := ((integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) (inv_re_pos hτ)).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) A0 ⊆ Ioi 0)).const_mul (26 * Kb * n76_fR⁻¹ ^ J)
  exact hb.mono' ((n76_pcontinuousOn_rem hbj τ J).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
      have := n76_pnorm_rem_le hKb hbj τ J hx
      simpa [one_div] using this))

lemma n76_pnorm_int_rem_le {Kb : ℝ}
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖∫ x in (0 : ℝ)..A0, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x‖ ≤
      26 * Kb * n76_fR⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) := by
  have hκ := inv_re_pos hτ
  have hK0 : 0 ≤ Kb := hKb
  have hbi := integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) hκ
  rw [intervalIntegral.integral_of_le n76_A0_pos.le]
  refine (norm_integral_le_of_norm_le ((hbi.mono_set Ioc_subset_Ioi_self).const_mul
    (26 * Kb * n76_fR⁻¹ ^ J)) ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx ↦ n76_pnorm_rem_le hKb hbj τ J hx))).trans ?_
  rw [integral_const_mul, ← realGamma_int (half_pos' J) hκ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hK0)
    (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _))
  exact setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) A0 ⊆ Ioi 0))


lemma n76_pintervalIntegrable_gI {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    IntervalIntegrable (gI ((j : ℝ) + 1 / 2) (1 / τ)) volume 0 A0 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le n76_A0_pos.le]
  exact (integrable_gI (half_pos' j) (inv_re_pos hτ)).mono_set Ioc_subset_Ioi_self

/-- `D_J = ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ − Σ_{j<J} 𝔟_jΓ(j + ½)τ^{j+1/2}`. -/
def n76_pDJ (τ : ℂ) (J : ℕ) : ℂ :=
  n76_pmainI τ - ∑ j ∈ Finset.range J,
    bj uL j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))

lemma n76_pDJ_eq {Kb : ℝ}
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    n76_pDJ τ J = (∫ x in (0 : ℝ)..A0, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x) -
      ∑ j ∈ Finset.range J, bj uL j * n76_pTj τ j := by
  have hrem : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x) volume 0 A0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le n76_A0_pos.le]
    exact n76_pintegrable_rem hKb hbj hτ J
  have hsum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range J,
      bj uL j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) volume 0 A0 := by
    have := IntervalIntegrable.sum (Finset.range J)
      (fun j _ ↦ (n76_pintervalIntegrable_gI hτ j).const_mul (bj uL j))
    convert this using 1; funext x; simp [Finset.sum_apply]
  have hpt : ∀ x ∈ Ι (0 : ℝ) A0, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_fB x =
      (∑ j ∈ Finset.range J, bj uL j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x := by
    intro x hx
    rw [uIoc_of_le n76_A0_pos.le] at hx
    simp_rw [gI_eq τ _ hx.1]
    rw [n76_pRJ, mul_sub, Finset.mul_sum]
    have : ∀ j ∈ Finset.range J, bj uL j * (cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ j)
        = cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (bj uL j * (x : ℂ) ^ j) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl this]; ring
  have hm : n76_pmainI τ = (∑ j ∈ Finset.range J, bj uL j * ∫ x in (0 : ℝ)..A0,
      gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        ∫ x in (0 : ℝ)..A0, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_pRJ J x := by
    rw [n76_pmainI, intervalIntegral.integral_congr_ae (ae_of_all _ hpt),
      intervalIntegral.integral_add hsum hrem,
      intervalIntegral.integral_finsetSum fun j _ ↦ (n76_pintervalIntegrable_gI hτ j).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hg : ∀ j : ℕ, ∫ x in (0 : ℝ)..A0, gI ((j : ℝ) + 1 / 2) (1 / τ) x =
      τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2) - n76_pTj τ j := fun j ↦ by
    rw [n76_psplit_gI (inv_re_pos hτ) (half_pos' j), intgI_tau hτ (half_pos' j), n76_pTj]
  rw [n76_pDJ, hm]
  simp_rw [hg, mul_sub, Finset.sum_sub_distrib]
  ring


lemma n76_pDJ_bound {Kb : ℝ}
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖n76_pDJ τ J‖ ≤ 26 * Kb * n76_fR⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) +
      ∑ j ∈ Finset.range J, Kb * n76_fR⁻¹ ^ j * ‖n76_pTj τ j‖ := by
  rw [n76_pDJ_eq hKb hbj hτ J]
  refine (norm_sub_le _ _).trans (add_le_add (n76_pnorm_int_rem_le hKb hbj hτ J) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbj j) (norm_nonneg _)

lemma n76_pTj_le1 {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    ‖n76_pTj τ j‖ ≤ Real.Gamma ((j : ℝ) + 1 / 2) * (1 / τ).re ^ (-((j : ℝ) + 1 / 2)) :=
  n76_pnorm_tail_gI_le (inv_re_pos hτ) (half_pos' j)

lemma n76_pTj_le2 {τ : ℂ} (hτ : 0 < τ.re) {j : ℕ} (hj : (j : ℝ) - 1 / 2 ≤ 0.9 * A0 * (1 / τ).re) :
    ‖n76_pTj τ j‖ ≤ 10 * A0 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(A0 * (1 / τ).re)) / (1 / τ).re := by
  have h := n76_pnorm_tail_gI_small (inv_re_pos hτ) (s := (j : ℝ) + 1 / 2) (by
    rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]; exact hj)
  rwa [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring] at h


lemma n76_pcB_bound {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    (i : ℕ) : ‖cB uL i‖ ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π *
      (i.factorial * n76_fR⁻¹ ^ i) := by
  rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos (half_pos' i)).le]
  calc ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * ‖bj uL i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
      ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * (Kb * n76_fR⁻¹ ^ i) * (√π * i.factorial) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbj i) (norm_nonneg _)) (gamma_half_le i)
          (Real.Gamma_pos_of_pos (half_pos' i)).le
          (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _)))
    _ = _ := by ring

lemma n76_pgeom26 (J : ℕ) : ∑ j ∈ Finset.range J, (A0 / n76_fR) ^ j ≤ 26 := by
  have h0 : 0 ≤ A0 / n76_fR := div_nonneg n76_A0_pos.le n76_fR_pos.le
  have hq := n76_A0R
  have h1 : A0 / n76_fR < 1 := by linarith
  calc ∑ j ∈ Finset.range J, (A0 / n76_fR) ^ j ≤ ∑' j : ℕ, (A0 / n76_fR) ^ j :=
        Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg h0 j) (summable_geometric_of_lt_one h0 h1)
    _ ≤ 26 := by
        rw [tsum_geometric_of_lt_one h0 h1, inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- `𝔐_J(ϰ) = max{Γ(x + ½)(ρϰ)^{−x} : min(J, 0.9σ₁ϰ) ≤ x ≤ J}`. -/
def n76_pMJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * A0 * κ)) J)

lemma n76_ple_MJ {J : ℕ} {κ : ℝ} (hκ : 0 < κ) {x : ℝ}
    (hx : x ∈ Icc (min (J : ℝ) (0.9 * A0 * κ)) J) :
    Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x) ≤ n76_pMJ J κ := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * A0 * κ) :=
    le_min (Nat.cast_nonneg J) (by have := n76_A0_pos; positivity)
  have hc : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (n76_fR * κ) ^ (-x))
      (Icc (min (J : ℝ) (0.9 * A0 * κ)) J) := by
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

lemma n76_pMJ_J {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (n76_fR * κ) ^ (-(J : ℝ)) ≤ n76_pMJ J κ :=
  n76_ple_MJ hκ ⟨min_le_left _ _, le_rfl⟩

lemma n76_pMJ_nonneg {J : ℕ} {κ : ℝ} (hκ : 0 < κ) : 0 ≤ n76_pMJ J κ :=
  (mul_nonneg (Real.Gamma_pos_of_pos (half_pos' J)).le
    (Real.rpow_nonneg (mul_pos n76_fR_pos hκ).le _)).trans (n76_pMJ_J hκ)

lemma n76_prpow_split {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    n76_fR⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2)) = (n76_fR * κ) ^ (-(j : ℝ)) * κ ^ (-(1 / 2 : ℝ)) := by
  rw [show -((j : ℝ) + 1 / 2) = -(j : ℝ) + -(1 / 2) by ring, Real.rpow_add hκ,
    Real.mul_rpow n76_fR_pos.le hκ.le, Real.rpow_neg n76_fR_pos.le, Real.rpow_natCast, inv_pow]
  ring

/-- `|D_J| ≤ K_b(26 + J)𝔐_J(ϰ)ϰ^{−1/2} + 260K_bσ₁^{−1/2}e^{−σ₁ϰ}/ϰ`. -/
lemma n76_pDJ_bound2 {Kb : ℝ} (hK0 : 0 ≤ Kb)
    (hKb : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖n76_pDJ τ J‖ ≤ Kb * (26 + J) * n76_pMJ J (1 / τ).re * (1 / τ).re ^ (-(1 / 2 : ℝ)) +
      260 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * (1 / τ).re)) / (1 / τ).re := by
  set κ := (1 / τ).re
  have hκ : 0 < κ := inv_re_pos hτ
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hM := n76_pMJ_nonneg (J := J) hκ
  have hb := n76_pDJ_bound hKb hbj hτ J
  have h1 : 26 * Kb * n76_fR⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) ≤
      26 * Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by
    rw [show 26 * Kb * n76_fR⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) =
      26 * Kb * (Real.Gamma ((J : ℝ) + 1 / 2) * (n76_fR⁻¹ ^ J * κ ^ (-((J : ℝ) + 1 / 2)))) by ring,
      n76_prpow_split hκ, ← mul_assoc (Real.Gamma _), mul_assoc (26 * Kb) (n76_pMJ J κ)]
    gcongr
    exact n76_pMJ_J hκ
  set A : ℕ → ℝ := fun j ↦ 10 * Kb * (√A0)⁻¹ * (A0 / n76_fR) ^ j * Real.exp (-(A0 * κ)) / κ
  have h2 : ∀ j ∈ Finset.range J, Kb * n76_fR⁻¹ ^ j * ‖n76_pTj τ j‖ ≤ A j + Kb * n76_pMJ J κ *
      κ ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hKj : 0 ≤ Kb * n76_fR⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _)
    have hA : 0 ≤ A j := by
      simp only [A]; have := n76_A0_pos; have := n76_fR_pos; positivity
    have hB : 0 ≤ Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by positivity
    by_cases hc : (j : ℝ) - 1 / 2 ≤ 0.9 * A0 * κ
    · have h := n76_pTj_le2 hτ hc
      have e : Kb * n76_fR⁻¹ ^ j * (10 * A0 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(A0 * κ)) / κ) =
          A j := by
        simp only [A]
        rw [show (j : ℝ) - 1 / 2 = (j : ℝ) + 1 / 2 - 1 by ring, rpow_half_eq n76_A0_pos, div_pow,
          inv_pow]
        ring
      calc Kb * n76_fR⁻¹ ^ j * ‖n76_pTj τ j‖
          ≤ Kb * n76_fR⁻¹ ^ j * (10 * A0 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(A0 * κ)) / κ) :=
            mul_le_mul_of_nonneg_left h hKj
        _ ≤ A j + Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by rw [e]; linarith
    · push Not at hc
      have hmem : (j : ℝ) ∈ Icc (min (J : ℝ) (0.9 * A0 * κ)) J :=
        ⟨(min_le_right _ _).trans (by linarith), hjJ.le⟩
      have hM' := n76_ple_MJ hκ hmem
      calc Kb * n76_fR⁻¹ ^ j * ‖n76_pTj τ j‖
          ≤ Kb * n76_fR⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) * κ ^ (-((j : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (n76_pTj_le1 hτ j) hKj
        _ = Kb * (Real.Gamma ((j : ℝ) + 1 / 2) * (n76_fR * κ) ^ (-(j : ℝ))) *
            κ ^ (-(1 / 2 : ℝ)) := by
            rw [show Kb * n76_fR⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) *
              κ ^ (-((j : ℝ) + 1 / 2))) = Kb * Real.Gamma ((j : ℝ) + 1 / 2) *
                (n76_fR⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2))) by ring, n76_prpow_split hκ]
            ring
        _ ≤ Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ A j + Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : ∑ j ∈ Finset.range J, (A j + Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ))) ≤
      260 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * κ)) / κ +
        J * (Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs : ∑ j ∈ Finset.range J, A j = 10 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * κ)) / κ *
        ∑ j ∈ Finset.range J, (A0 / n76_fR) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [A]; ring
    have hc0 : 0 ≤ 10 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * κ)) / κ := by positivity
    have := mul_le_mul_of_nonneg_left (n76_pgeom26 J) hc0
    have e : 10 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * κ)) / κ * 26 =
        260 * Kb * (√A0)⁻¹ * Real.exp (-(A0 * κ)) / κ := by ring
    rw [hs]; linarith
  calc ‖n76_pDJ τ J‖ ≤ _ := hb
    _ ≤ 26 * Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) + (260 * Kb * (√A0)⁻¹ *
        Real.exp (-(A0 * κ)) / κ + J * (Kb * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)))) :=
        add_le_add h1 ((Finset.sum_le_sum h2).trans h3)
    _ = _ := by ring


lemma n76_pX_bound {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j)
    {τ : ℂ} (hτ2 : ‖τ‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) (hτκ : ‖τ‖ * κ ≤ 1) {J : ℕ} (hJ : 1 ≤ J) :
    ‖cexp (τ / 8) * (∑ i ∈ Finset.range J, cB uL i * τ ^ i) -
        ∑ k ∈ Finset.range J, dK uL k * τ ^ k‖ ≤
      4 * (‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π) * Real.exp (n76_fR / 8) * J *
        n76_pMJ J κ := by
  set cc := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π
  have hcc : 0 ≤ cc := by positivity
  have hr := sum_reindex (cB uL) τ J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), cB uL i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = dK uL k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set T := ‖τ‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hρ0 := n76_fR_pos
  have hterm : ∀ i ∈ Finset.range J, ‖cexp (τ / 8) * (cB uL i * τ ^ i) -
      cB uL i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖ ≤
      2 * cc * (T / n76_fR) ^ J * J.factorial * ((n76_fR / 8) ^ (J - i) / (J - i).factorial) := by
    intro i hi
    have hiJ : i < J := Finset.mem_range.1 hi
    have e : cexp (τ / 8) * (cB uL i * τ ^ i) -
        cB uL i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial =
        cB uL i * τ ^ i * (cexp (τ / 8) -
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
    have hci := n76_pcB_bound hK0 hbj i
    have hfi : (i.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hiJ.le
    calc ‖cB uL i‖ * T ^ i * ‖cexp (τ / 8) -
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
  have hM := n76_pMJ_J (J := J) hκ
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
    _ ≤ 4 * cc * Real.exp (n76_fR / 8) * J * n76_pMJ J κ := by gcongr



/-- The facts about `τ = t(1 + iσ)`, `|σ| ≤ Λ`, `m = (1 + Λ²)^{1/2}`. -/
lemma n76_ptau_facts {Λ t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : |σ| ≤ Λ) :
    0 < (1 / ((t : ℂ) * (1 + σ * I))).re ∧
    ‖(t : ℂ) * (1 + σ * I)‖ * (1 / ((t : ℂ) * (1 + σ * I))).re ≤ 1 ∧
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ t * √(1 + Λ ^ 2) ∧
    (√t)⁻¹ * (1 / ((t : ℂ) * (1 + σ * I))).re ^ (-(1 / 2 : ℝ)) ≤ √(1 + Λ ^ 2) ∧
    (√t)⁻¹ / (1 / ((t : ℂ) * (1 + σ * I))).re ≤ 1 + Λ ^ 2 := by
  set a := ‖(1 : ℂ) + σ * I‖
  have ha2 : a ^ 2 = 1 + σ ^ 2 := by
    simp only [a]; rw [Complex.sq_norm, normSq_apply]; simp; ring
  have ha1 : 1 ≤ a := by
    have := Complex.abs_re_le_norm ((1 : ℂ) + σ * I); simpa using this
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    have := sq_abs σ ▸ pow_le_pow_left₀ (abs_nonneg σ) hσ 2; linarith
  have ham : a ≤ √(1 + Λ ^ 2) := by
    rw [Real.le_sqrt (by linarith) (by positivity)]; linarith
  have hn : ‖(t : ℂ) * (1 + σ * I)‖ = t * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hk : (1 / ((t : ℂ) * (1 + σ * I))).re = (t * a ^ 2)⁻¹ := by
    rw [re_inv_tau ht, ha2, one_div]
  have hX : 0 < t * a ^ 2 := by positivity
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1 |>.trans le_rfl
  rw [hn, hk]
  refine ⟨inv_pos.2 hX, ?_, by gcongr, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hX]; nlinarith
  · rw [Real.rpow_neg (inv_nonneg.2 hX.le), Real.inv_rpow hX.le, inv_inv, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul ht.le, Real.sqrt_sq (by linarith), ← mul_assoc, inv_mul_cancel₀ hst.ne',
      one_mul]
    exact ham
  · rw [div_inv_eq_mul]
    have : (√t)⁻¹ * t = √t := by
      rw [inv_mul_eq_iff_eq_mul₀ hst.ne', Real.mul_self_sqrt ht.le]
    rw [← mul_assoc, this, ha2]
    have h0 : 0 ≤ 1 + σ ^ 2 := by positivity
    nlinarith

/-- What Lemma P304 (b) of v232 says, with `𝔟` the continuation `n76_fB` of Theorem 240 (b)
(by Lemma P304 (a) this is the function defined there on `[0, γ₀]`), `γ₀ = A₀`. -/
def n76_HypP304 (Λ : ℝ) : Prop :=
  ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
    ∃ ε₁ ε₂ : ℂ,
      ‖ε₁‖ ≤ C * t * Real.exp (-(A0 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
      ‖ε₂‖ ≤ C * (√t)⁻¹ * Real.exp (0.032 / t) ∧
      V189.gc 1 ((t : ℂ) * (1 + σ * I)) =
        (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) * (1 + σ * I) / 8) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) * (n76_pmainI ((t : ℂ) * (1 + σ * I)) + ε₁) + ε₂

/-- Formula (1) of the proof of Lemma P243 (b) of v210, from Lemma P304 (b). -/
lemma n76_pformula1 {τ ε₁ ε₂ : ℂ} (hτ : 0 < τ.re)
    (h : V189.gc 1 τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * cexp (A0 / τ) *
      (n76_pmainI τ + ε₁) + ε₂) (J : ℕ) :
    V189.gc 1 τ = cexp (A0 / τ) *
      (((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (∑ j ∈ Finset.range J, bj uL j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) +
       (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * (n76_pDJ τ J + ε₁)) + ε₂ := by
  have hτ0 : τ ≠ 0 := by
    intro h0; rw [h0, zero_re] at hτ; exact lt_irrefl _ hτ
  have hm : n76_pmainI τ = (∑ j ∈ Finset.range J, bj uL j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
      Real.Gamma ((j : ℝ) + 1 / 2))) + n76_pDJ τ J := by
    rw [n76_pDJ]; ring
  rw [h, hm]
  have hc : ∀ j : ℕ, (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (bj uL j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (bj uL j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) := fun j ↦ by
    have := cpow_combine hτ0 j
    linear_combination (cexp (τ / 8) * bj uL j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  have hs : (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, bj uL j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        ∑ j ∈ Finset.range J, bj uL j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hc j
  linear_combination cexp (A0 / τ) * hs

set_option maxHeartbeats 1000000 in
-- the final estimate combines many bounds in one proof
/-- **Lemma P305 (a)** of v232: for every `Λ > 0` there are `t₀`, `C` such that for
`0 < t ≤ t₀`, `|σ| ≤ Λ`, `τ = t(1 + iσ)`, `ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g₁(τ) − (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} α_jτ^j| ≤ C·t^{−1/2}e^{0.032/t} + C·(1 + e^{A₀ϰ}·J·𝔐_J(ϰ))`.

Scope: `α_j = aP j`, `g₁ = V189.gc 1`, `𝔐_J(ϰ) = n76_pMJ J ϰ`, the maximum of
`Γ(x + ½)(1.95ϰ)^{−x}` over real `x ∈ [min(J, 0.9γ₀ϰ), J]`, `γ₀ = A₀`. Lemma P304 (b) (with `𝔟` the
continuation of Theorem 240 (b), which is the `𝔟` of Lemma P304 by its part (a)) is the hypothesis
`hP304`, and the coefficient bound of Theorem 240 (b) is `h240`; Theorem 226 of v213 enters as
`a_j = α_j`, Lemma P243 (a) of v210 as formalised. The proof is that of Lemma P243 (b) of v210
with `γ₀` for `σ₁` and `1.95` for `ρ`.

[formalises: v232 Lemma P305 (a, given Lemma P304 (b), Theorem 240 (b))] -/
theorem n76_lemP305_a (h240 : ∃ K, ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) {Λ : ℝ}
    (hP304 : n76_HypP304 Λ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → |σ| ≤ Λ → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.032 / t) +
        C * (1 + Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
            (J * n76_pMJ J (1 / ((t : ℂ) * (1 + σ * I))).re)) := by
  obtain ⟨t₁, C2, ht₁, hC2⟩ := hP304
  obtain ⟨Kb0, hbj0⟩ := h240
  obtain ⟨Kb, hKbd⟩ : ∃ Kb, Kb = max Kb0 0 := ⟨_, rfl⟩
  have hK0 : 0 ≤ Kb := hKbd ▸ le_max_right _ _
  have hbj : ∀ j, ‖bj uL j‖ ≤ Kb * n76_fR⁻¹ ^ j := fun j ↦
    (hbj0 j).trans (mul_le_mul_of_nonneg_right (hKbd ▸ le_max_left _ _)
      (pow_nonneg (inv_nonneg.2 n76_fR_pos.le) _))
  set m := √(1 + Λ ^ 2)
  have hm1 : 1 ≤ m := by rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg Λ]
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (n76_fR / 8)
  set e := Real.exp 1
  set s1 := (√A0)⁻¹
  have hCX : 0 ≤ CX := by positivity
  have hs1 : 0 ≤ s1 := by positivity
  have he0 : 0 ≤ e := by positivity
  set C := |C2| + CX + 27 * e * Kb * m + 260 * e * Kb * s1 * m ^ 2 + e * |C2|
  refine ⟨min (min t₁ (1 / 2)) (2 / m), C, lt_min (lt_min ht₁ (by norm_num)) (by positivity),
    fun t σ J ht ht0 hσ hJ ↦ ?_⟩
  have ht1 : t ≤ t₁ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ 1 / 2 := ht0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ 2 / m := ht0.trans (min_le_right _ _)
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC2 t σ ht ht1 hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  set κ := (1 / τ).re
  obtain ⟨hκ, hτκ, hτm, hq4, hq16⟩ := n76_ptau_facts (Λ := Λ) ht (by linarith) hσ
  have hτre : 0 < τ.re := by simpa [τ] using ht
  have hτ2 : ‖τ‖ ≤ 2 := by
    refine hτm.trans ?_
    calc t * m ≤ 2 / m * m := by gcongr
      _ = 2 := by field_simp
  have h3J := n76_pformula1 hτre h3 J
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM := n76_pMJ_nonneg (J := J) hκ
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith) |>.trans le_rfl
  set E := cexp (A0 / τ)
  have hE : ‖E‖ = Real.exp (A0 * κ) := by
    simp only [E, κ]
    rw [Complex.norm_exp, show (A0 : ℂ) / τ = (A0 : ℂ) * (1 / τ) by ring, re_ofReal_mul]
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  have hP : ‖P‖ ≤ e * (√t)⁻¹ := norm_pref_le ht ht2
  set sq := ((√(2 / √5) : ℝ) : ℂ)
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, cB uL i * τ ^ i) -
    ∑ k ∈ Finset.range J, dK uL k * τ ^ k
  have hF : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, bj uL j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, cB uL i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [cB]; ring
  rw [hF] at h3J
  have hsq : sq * ∑ j ∈ Finset.range J, V190.aP j * τ ^ j =
      ∑ k ∈ Finset.range J, dK uL k * τ ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← coeff_eq hyp240_uL hyp241b_uL k]; ring
  have hid : V189.gc 1 τ - sq * E * ∑ j ∈ Finset.range J, V190.aP j * τ ^ j =
      E * X + E * (P * (n76_pDJ τ J + ε₁)) + ε₂ := by
    rw [h3J]; simp only [X, P]
    linear_combination (-E) * hsq
  rw [hid]
  have hX := n76_pX_bound hK0 hbj hτ2 hκ hτκ hJ
  have hD := n76_pDJ_bound2 hK0 hK0 hbj hτre J
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have he1 : 0 ≤ Real.exp (-(A0 * κ)) := (Real.exp_pos _).le
  have hEA : Real.exp (A0 * κ) * Real.exp (-(A0 * κ)) = 1 := by
    rw [← Real.exp_add]; simp
  -- `‖P‖‖D_J‖`
  have hPD : ‖P‖ * ‖n76_pDJ τ J‖ ≤ e * (27 * Kb * m * (J * n76_pMJ J κ) +
      260 * Kb * s1 * m ^ 2 * Real.exp (-(A0 * κ))) := by
    have hsi : 0 ≤ (√t)⁻¹ := by positivity
    have hb1 : (√t)⁻¹ * ‖n76_pDJ τ J‖ ≤ 27 * Kb * m * (J * n76_pMJ J κ) +
        260 * Kb * s1 * m ^ 2 * Real.exp (-(A0 * κ)) := by
      refine (mul_le_mul_of_nonneg_left hD hsi).trans ?_
      have ea : (√t)⁻¹ * (Kb * (26 + J) * n76_pMJ J κ * κ ^ (-(1 / 2 : ℝ)) +
          260 * Kb * s1 * Real.exp (-(A0 * κ)) / κ) =
          Kb * (26 + J) * n76_pMJ J κ * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          260 * Kb * s1 * Real.exp (-(A0 * κ)) * ((√t)⁻¹ / κ) := by ring
      rw [ea]
      have hA : 0 ≤ Kb * (26 + J) * n76_pMJ J κ := by positivity
      have hB : 0 ≤ 260 * Kb * s1 * Real.exp (-(A0 * κ)) := by positivity
      have i1 := mul_le_mul_of_nonneg_left hq4 hA
      have i2 := mul_le_mul_of_nonneg_left hq16 hB
      have hm2 : 1 + Λ ^ 2 = m ^ 2 := (Real.sq_sqrt (by positivity)).symm
      rw [hm2] at i2
      have i3 : Kb * (26 + J) * n76_pMJ J κ * m ≤ 27 * Kb * m * (J * n76_pMJ J κ) := by
        have h0 : 0 ≤ Kb * n76_pMJ J κ * m := by positivity
        nlinarith
      have i4 : 260 * Kb * s1 * Real.exp (-(A0 * κ)) * m ^ 2 =
          260 * Kb * s1 * m ^ 2 * Real.exp (-(A0 * κ)) := by ring
      linarith
    calc ‖P‖ * ‖n76_pDJ τ J‖ ≤ e * (√t)⁻¹ * ‖n76_pDJ τ J‖ :=
          mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = e * ((√t)⁻¹ * ‖n76_pDJ τ J‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 he0
  -- `‖P‖‖ε₁‖`
  have hPe : ‖P‖ * ‖ε₁‖ ≤ e * |C2| * Real.exp (-(A0 * κ)) := by
    have hC : ‖ε₁‖ ≤ |C2| * t * Real.exp (-(A0 * κ)) :=
      h1.trans (by gcongr; exact le_abs_self _)
    have hts : (√t)⁻¹ * t = √t := by
      rw [inv_mul_eq_iff_eq_mul₀ hst.ne', Real.mul_self_sqrt ht.le]
    have htt : (√t)⁻¹ * t ≤ 1 := by rw [hts]; exact hst1
    calc ‖P‖ * ‖ε₁‖ ≤ (e * (√t)⁻¹) * (|C2| * t * Real.exp (-(A0 * κ))) :=
          mul_le_mul hP hC (norm_nonneg _) (by positivity)
      _ = e * |C2| * Real.exp (-(A0 * κ)) * ((√t)⁻¹ * t) := by ring
      _ ≤ e * |C2| * Real.exp (-(A0 * κ)) * 1 :=
          mul_le_mul_of_nonneg_left htt (by positivity)
      _ = _ := by ring
  have hε2 : ‖ε₂‖ ≤ |C2| * (√t)⁻¹ * Real.exp (0.032 / t) :=
    h2.trans (by gcongr; exact le_abs_self _)
  have hEp : 0 ≤ Real.exp (A0 * κ) := (Real.exp_pos _).le
  have hJM : 0 ≤ (J : ℝ) * n76_pMJ J κ := by positivity
  have hX' : ‖X‖ ≤ CX * (J * n76_pMJ J κ) := by
    have := hX; simp only [CX] at this ⊢; linarith
  have hmain : ‖E * X + E * (P * (n76_pDJ τ J + ε₁)) + ε₂‖ ≤
      Real.exp (A0 * κ) * (‖X‖ + (‖P‖ * ‖n76_pDJ τ J‖ + ‖P‖ * ‖ε₁‖)) + ‖ε₂‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, hE, mul_add]
    gcongr
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  have hbr : Real.exp (A0 * κ) * (‖X‖ + (‖P‖ * ‖n76_pDJ τ J‖ + ‖P‖ * ‖ε₁‖)) ≤
      Real.exp (A0 * κ) * (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
        (260 * e * Kb * s1 * m ^ 2 + e * |C2|) := by
    have hsum : ‖X‖ + (‖P‖ * ‖n76_pDJ τ J‖ + ‖P‖ * ‖ε₁‖) ≤
        (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
          (260 * e * Kb * s1 * m ^ 2 + e * |C2|) * Real.exp (-(A0 * κ)) := by
      have e2 : (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
          (260 * e * Kb * s1 * m ^ 2 + e * |C2|) * Real.exp (-(A0 * κ)) =
          CX * (J * n76_pMJ J κ) + e * (27 * Kb * m * (J * n76_pMJ J κ) +
            260 * Kb * s1 * m ^ 2 * Real.exp (-(A0 * κ))) +
          e * |C2| * Real.exp (-(A0 * κ)) := by ring
      rw [e2]
      linarith [hX', hPD, hPe]
    calc Real.exp (A0 * κ) * (‖X‖ + (‖P‖ * ‖n76_pDJ τ J‖ + ‖P‖ * ‖ε₁‖))
        ≤ Real.exp (A0 * κ) * ((J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
          (260 * e * Kb * s1 * m ^ 2 + e * |C2|) * Real.exp (-(A0 * κ))) :=
          mul_le_mul_of_nonneg_left hsum hEp
      _ = Real.exp (A0 * κ) * (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
          (260 * e * Kb * s1 * m ^ 2 + e * |C2|) * (Real.exp (A0 * κ) * Real.exp (-(A0 * κ))) := by
          ring
      _ = _ := by rw [hEA, mul_one]
  have hc1 : 0 ≤ |C2| := abs_nonneg _
  have hm0 : 0 ≤ m := by positivity
  have hk1 : 0 ≤ 27 * e * Kb * m := by positivity
  have hk2 : 0 ≤ 260 * e * Kb * s1 * m ^ 2 := by positivity
  have hk3 : 0 ≤ e * |C2| := by positivity
  have hEJ : 0 ≤ Real.exp (A0 * κ) * (J * n76_pMJ J κ) := by positivity
  have hT : 0 ≤ (√t)⁻¹ * Real.exp (0.032 / t) := by positivity
  calc _ ≤ _ := hmain
    _ ≤ Real.exp (A0 * κ) * (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) +
        (260 * e * Kb * s1 * m ^ 2 + e * |C2|) + |C2| * (√t)⁻¹ * Real.exp (0.032 / t) :=
        add_le_add hbr hε2
    _ ≤ C * (√t)⁻¹ * Real.exp (0.032 / t) +
        C * (1 + Real.exp (A0 * κ) * (J * n76_pMJ J κ)) := by
        have e1 : C * (√t)⁻¹ * Real.exp (0.032 / t) = C * ((√t)⁻¹ * Real.exp (0.032 / t)) := by
          ring
        rw [e1]
        have i1 : |C2| * ((√t)⁻¹ * Real.exp (0.032 / t)) ≤ C * ((√t)⁻¹ * Real.exp (0.032 / t)) :=
          mul_le_mul_of_nonneg_right (by simp only [C]; linarith) hT
        have i2 : Real.exp (A0 * κ) * (J * n76_pMJ J κ) * (CX + 27 * e * Kb * m) ≤
            C * (Real.exp (A0 * κ) * (J * n76_pMJ J κ)) := by
          rw [mul_comm C]
          exact mul_le_mul_of_nonneg_left (by simp only [C]; linarith) hEJ
        have i3 : 260 * e * Kb * s1 * m ^ 2 + e * |C2| ≤ C := by simp only [C]; linarith
        have : |C2| * (√t)⁻¹ * Real.exp (0.032 / t) =
            |C2| * ((√t)⁻¹ * Real.exp (0.032 / t)) := by ring
        rw [this]
        nlinarith

/-- **Lemma P305 (b)** of v232: `|g₁(τ)| ≤ C·t^{−1/2}(e^{A₀ϰ} + e^{0.032/t})`.

Scope: as in `n76_lemP305_a`; the hypotheses are Lemma P304 (b) (`hP304`) and the coefficient
bound of Theorem 240 (b) (`h240`, used for `sup|𝔟|` on `[0, γ₀]`).

[formalises: v232 Lemma P305 (b, given Lemma P304 (b), Theorem 240 (b))] -/
theorem n76_lemP305_b (h240 : ∃ K, ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) {Λ : ℝ}
    (hP304 : n76_HypP304 Λ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I))‖ ≤
        C * (√t)⁻¹ * (Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) +
          Real.exp (0.032 / t)) := by
  obtain ⟨t₁, C2, ht₁, hC2⟩ := hP304
  obtain ⟨K, hK⟩ := h240
  -- `|𝔟| ≤ M` on `[0, A₀]`
  set M := |K| / (1 - A0 / n76_fR)
  have hq : A0 / n76_fR ≤ 0.26 := n76_A0R
  have hq0 : 0 < 1 - A0 / n76_fR := by linarith
  have hM0 : 0 ≤ M := by positivity
  have hBM : ∀ x : ℝ, 0 ≤ x → x ≤ A0 → ‖n76_fB x‖ ≤ M := fun x hx0 hx1 ↦ by
    have hxR : ‖(x : ℂ)‖ < n76_fR := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]; linarith [n76_A0_lt_R]
    have h := n76_fB_tail hK hxR 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one] at h
    refine h.trans ?_
    have hxq : ‖(x : ℂ)‖ / n76_fR ≤ A0 / n76_fR := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0]
      exact div_le_div_of_nonneg_right hx1 n76_fR_pos.le
    calc K / (1 - ‖(x : ℂ)‖ / n76_fR) ≤ |K| / (1 - ‖(x : ℂ)‖ / n76_fR) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ M := div_le_div_of_nonneg_left (abs_nonneg _) hq0 (by linarith)
  -- `|∫₀^{A₀} e^{−σ/τ}σ^{−1/2}𝔟| ≤ 2M√A₀`
  have hI : ∀ τ : ℂ, 0 < τ.re → ‖n76_pmainI τ‖ ≤ 2 * M * √A0 := by
    intro τ hτ
    rw [n76_pmainI, intervalIntegral.integral_of_le n76_A0_pos.le]
    have hb : ∀ x ∈ Ioc (0 : ℝ) A0,
        ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * n76_fB x‖ ≤ M * x ^ (-(1 / 2 : ℝ)) := by
      intro x hx
      rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
        ← Real.rpow_neg hx.1.le]
      have h1 : Real.exp (-(1 / τ).re * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := inv_re_pos hτ
        nlinarith [hx.1]
      have h2 := hBM x hx.1.le hx.2
      have h3 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.1.le _
      calc Real.exp (-(1 / τ).re * x) * x ^ (-(1 / 2 : ℝ)) * ‖n76_fB x‖
          ≤ 1 * x ^ (-(1 / 2 : ℝ)) * M := by gcongr
        _ = _ := by ring
    have hint : IntegrableOn (fun x : ℝ ↦ M * x ^ (-(1 / 2 : ℝ))) (Ioc 0 A0) := by
      refine Integrable.const_mul ?_ M
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := A0)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le n76_A0_pos.le).1 this
    refine (norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ hb))).trans (le_of_eq ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le n76_A0_pos.le,
      integral_rpow (Or.inl (by norm_num))]
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
    ring
  set e := Real.exp 1
  set C := e * (2 * M * √A0 + |C2|) + |C2|
  refine ⟨min t₁ (1 / 2), C, lt_min ht₁ (by norm_num), fun t σ ht ht0 hσ ↦ ?_⟩
  have ht1 : t ≤ t₁ := ht0.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / 2 := ht0.trans (min_le_right _ _)
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC2 t σ ht ht1 hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  set κ := (1 / τ).re
  have hτre : 0 < τ.re := by simpa [τ] using ht
  have hκ : 0 < κ := inv_re_pos hτre
  have hP := norm_pref_le (σ := σ) ht ht2
  have hE : ‖cexp (A0 / τ)‖ = Real.exp (A0 * κ) := by
    simp only [κ]
    rw [Complex.norm_exp, show (A0 : ℂ) / τ = (A0 : ℂ) * (1 / τ) by ring, re_ofReal_mul]
  have hε1 : ‖ε₁‖ ≤ |C2| := by
    refine h1.trans ?_
    have : Real.exp (-(A0 * κ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := n76_A0_pos; nlinarith
    calc C2 * t * Real.exp (-(A0 * κ)) ≤ |C2| * 1 * 1 := by
          gcongr
          · exact le_abs_self _
          · linarith
      _ = |C2| := by ring
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hE]
  have hb1 : ‖n76_pmainI τ + ε₁‖ ≤ 2 * M * √A0 + |C2| :=
    (norm_add_le _ _).trans (add_le_add (hI τ hτre) hε1)
  have hε2 : ‖ε₂‖ ≤ |C2| * (√t)⁻¹ * Real.exp (0.032 / t) :=
    h2.trans (by gcongr; exact le_abs_self _)
  have hEp := (Real.exp_pos (A0 * κ)).le
  have hTp := (Real.exp_pos (0.032 / t)).le
  have hsi : 0 ≤ (√t)⁻¹ := by positivity
  calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)‖ * Real.exp (A0 * κ) *
        ‖n76_pmainI τ + ε₁‖ + ‖ε₂‖
      ≤ e * (√t)⁻¹ * Real.exp (A0 * κ) * (2 * M * √A0 + |C2|) +
          |C2| * (√t)⁻¹ * Real.exp (0.032 / t) := by gcongr
    _ ≤ C * (√t)⁻¹ * (Real.exp (A0 * κ) + Real.exp (0.032 / t)) := by
        have h0 : 0 ≤ e * (2 * M * √A0 + |C2|) := by positivity
        have h0' : 0 ≤ |C2| := abs_nonneg _
        have e1 : C * (√t)⁻¹ * (Real.exp (A0 * κ) + Real.exp (0.032 / t)) =
            (e * (2 * M * √A0 + |C2|) + |C2|) * ((√t)⁻¹ * Real.exp (A0 * κ)) +
            (e * (2 * M * √A0 + |C2|) + |C2|) * ((√t)⁻¹ * Real.exp (0.032 / t)) := by
          simp only [C]; ring
        rw [e1]
        have p1 : 0 ≤ (√t)⁻¹ * Real.exp (A0 * κ) := by positivity
        have p2 : 0 ≤ (√t)⁻¹ * Real.exp (0.032 / t) := by positivity
        nlinarith

/-- **Lemma P305** of v232, (a) and (b) (see `n76_lemP305_a`, `n76_lemP305_b` for the scope).

[formalises: v232 Lemma P305 (given Lemma P304 (b), Theorem 240 (b))] -/
theorem n76_lemP305 (h240 : ∃ K, ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) {Λ : ℝ}
    (hP304 : n76_HypP304 Λ) :
    (∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → |σ| ≤ Λ → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.032 / t) +
        C * (1 + Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
            (J * n76_pMJ J (1 / ((t : ℂ) * (1 + σ * I))).re))) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ Λ →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I))‖ ≤
        C * (√t)⁻¹ * (Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) +
          Real.exp (0.032 / t)) :=
  ⟨n76_lemP305_a h240 hP304, n76_lemP305_b h240 hP304⟩

end MockTheta.N76
