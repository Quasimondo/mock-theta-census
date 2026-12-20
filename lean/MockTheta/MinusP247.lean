module

public import MockTheta.MinusLaplaceB
public import MockTheta.LemmaP243
public import MockTheta.LemmaP192a
import Mathlib.Tactic

/-!
# v211: Lemma P247, the bounds with factorials for `g_i`

The proof of Lemma P243 of v210 for an abstract `𝔟` holomorphic on a disc `|σ| < ρ′`, with
`0 < σ₁ < ρ < ρ′` (`BD`), the constant `(1 − σ₁/ρ)^{−1}` in place of `26`, and the Laplace
formula of Lemma P246 (b) as the hypothesis `HForm` (error `C·t^{−1}·e^{−κ₀ϰ}` in place of
`ε₁`, `ε₂`). (a) The coefficients against Lemma P192 (a) of v190 on the ray `σ = 0`, and
`|b_j| ≤ K·j!·ρ^{−j}`; (b) the remainder of `g_i` after `J` terms.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V211

open V210 (gI norm_gI integrableOn_rpow_exp integrable_gI intgI_tau realGamma_int rpow_half_eq
  gI_eq half_pos' cpow_combine exp_neg_div_le poly_zero exp_tail_le sum_reindex gamma_half_le
  sum_refl_le_exp fact_le_gamma inv_re_pos)

/-- The data of `𝔟`: holomorphic on `|σ| < ρ′`, `0 < σ₁ < ρ < ρ′`. -/
structure BD where
  b : ℂ → ℂ
  s1 : ℝ
  ρ : ℝ
  ρ' : ℝ
  hs1 : 0 < s1
  hs1ρ : s1 < ρ
  hρ' : ρ < ρ'
  diff : DifferentiableOn ℂ b (ball 0 ρ')

namespace BD

variable (B : BD)

lemma ρ_pos : 0 < B.ρ := B.hs1.trans B.hs1ρ

/-- `(1 − σ₁/ρ)^{−1}`, in place of `26`. -/
def G : ℝ := (1 - B.s1 / B.ρ)⁻¹

lemma q_lt : B.s1 / B.ρ < 1 := (div_lt_one B.ρ_pos).2 B.hs1ρ

lemma q_nonneg : 0 ≤ B.s1 / B.ρ := div_nonneg B.hs1.le B.ρ_pos.le

lemma G_pos : 0 < B.G := inv_pos.2 (by linarith [B.q_lt])

lemma one_le_G : 1 ≤ B.G := by
  rw [G, one_le_inv₀ (by linarith [B.q_lt])]; linarith [B.q_nonneg]

/-- `𝔟_j = 𝔟^{(j)}(0)/j!`. -/
def bj (j : ℕ) : ℂ := iteratedDeriv j B.b 0 / j.factorial

lemma bj_bound : ∃ Kb, 0 ≤ Kb ∧ (∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb) ∧
    ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j := by
  have hsub : closedBall (0 : ℂ) B.ρ ⊆ ball 0 B.ρ' := closedBall_subset_ball B.hρ'
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) B.ρ).exists_bound_of_continuousOn
    (B.diff.continuousOn.mono hsub)
  refine ⟨max K 0, le_max_right _ _, fun σ hσ ↦ (hK σ hσ).trans (le_max_left _ _), fun j ↦ ?_⟩
  have hdc : DiffContOnCl ℂ B.b (ball 0 B.ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ B.ρ_pos.ne']; exact B.diff.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j B.ρ_pos hdc
    (C := max K 0) fun z hz ↦ (hK z (sphere_subset_closedBall hz)).trans (le_max_left _ _)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [bj, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  refine h.trans (le_of_eq ?_)
  rw [inv_pow]; field_simp

lemma taylor_rem {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {σ : ℂ} (hσ : ‖σ‖ ≤ B.s1) (J : ℕ) :
    ‖B.b σ - ∑ j ∈ Finset.range J, B.bj j * σ ^ j‖ ≤ B.G * Kb * (‖σ‖ / B.ρ) ^ J := by
  have hσb : σ ∈ ball (0 : ℂ) B.ρ' := by
    rw [mem_ball_zero_iff]; linarith [B.hs1ρ, B.hρ']
  have hs := Complex.hasSum_taylorSeries_on_ball B.diff hσb
  have he : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • (σ - 0) ^ n • iteratedDeriv n B.b 0 =
      B.bj n * σ ^ n := fun n ↦ by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, bj]; ring
  simp_rw [he] at hs
  have hs2 := (hasSum_nat_add_iff' J).2 hs
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self B.ρ_pos.le))
  set r := ‖σ‖ / B.ρ
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) B.ρ_pos.le
  have hr1 : r ≤ B.s1 / B.ρ := div_le_div_of_nonneg_right hσ B.ρ_pos.le
  have hr1' : r < 1 := hr1.trans_lt B.q_lt
  have hg : HasSum (fun n : ℕ ↦ Kb * r ^ J * r ^ n) (Kb * r ^ J * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1').mul_left _
  have hb : ∀ n : ℕ, ‖B.bj (n + J) * σ ^ (n + J)‖ ≤ Kb * r ^ J * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow]
    calc ‖B.bj (n + J)‖ * ‖σ‖ ^ (n + J) ≤ Kb * B.ρ⁻¹ ^ (n + J) * ‖σ‖ ^ (n + J) := by
          gcongr; exact hbj _
      _ = Kb * r ^ J * r ^ n := by
          have hρ := B.ρ_pos.ne'
          simp only [r]; rw [inv_pow, div_pow, div_pow, pow_add, pow_add]; field_simp
  rw [← hs2.tsum_eq]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have hG : (1 - r)⁻¹ ≤ B.G := by
    rw [G]; exact inv_anti₀ (by linarith [B.q_lt]) (by linarith)
  calc Kb * r ^ J * (1 - r)⁻¹ ≤ Kb * r ^ J * B.G := by gcongr
    _ = B.G * Kb * r ^ J := by ring

/-! ### The tails `∫_{σ₁}^∞` -/

lemma split_gI {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..B.s1, gI s w x =
      (∫ x in Ioi (0 : ℝ), gI s w x) - ∫ x in Ioi B.s1, gI s w x := by
  have hi := integrable_gI hs hw
  rw [intervalIntegral.integral_of_le B.hs1.le, ← Ioc_union_Ioi_eq_Ioi B.hs1.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi B.hs1.le))]
  ring

lemma norm_tail_gI_le {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ‖∫ x in Ioi B.s1, gI s w x‖ ≤ Real.Gamma s * w.re ^ (-s) := by
  have hb := integrableOn_rpow_exp (a := s - 1) (by linarith) hw
  have h1 : ‖∫ x in Ioi B.s1, gI s w x‖ ≤
      ∫ x in Ioi B.s1, x ^ (s - 1) * Real.exp (-w.re * x) :=
    norm_integral_le_of_norm_le (hb.mono_set (Ioi_subset_Ioi B.hs1.le))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
        (norm_gI s w (B.hs1.trans hx)).le))
  refine h1.trans ?_
  rw [← realGamma_int hs hw]
  exact setIntegral_mono_set hb ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioi_subset_Ioi B.hs1.le))

lemma rpow_le_exp_lin {a x : ℝ} (hx : B.s1 ≤ x) :
    x ^ a ≤ B.s1 ^ a * Real.exp (max a 0 * (x - B.s1) / B.s1) := by
  have h0 := B.hs1
  have hx0 : 0 < x := h0.trans_le hx
  have e : x ^ a = B.s1 ^ a * (x / B.s1) ^ a := by
    rw [Real.div_rpow hx0.le h0.le]; field_simp
  rw [e]
  gcongr
  have hy : 1 ≤ x / B.s1 := by rw [le_div_iff₀ h0]; linarith
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    have hl := Real.log_le_sub_one_of_pos (show 0 < x / B.s1 by linarith)
    have : (x - B.s1) / B.s1 = x / B.s1 - 1 := by field_simp
    rw [mul_div_assoc, this, mul_comm]
    exact mul_le_mul_of_nonneg_left hl ha
  · rw [max_eq_right ha.le, zero_mul, zero_div, Real.exp_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy ha.le

lemma norm_tail_gI_small {w : ℂ} (hw : 0 < w.re) {s : ℝ}
    (hsmall : s - 1 ≤ 0.9 * B.s1 * w.re) :
    ‖∫ x in Ioi B.s1, gI s w x‖ ≤
      10 * B.s1 ^ (s - 1) * Real.exp (-(B.s1 * w.re)) / w.re := by
  set κ := w.re
  set a := s - 1
  set b := max a 0 / B.s1
  have h0 := B.hs1
  have hb0 : 0 ≤ b := div_nonneg (le_max_right _ _) h0.le
  have hb9 : b ≤ 0.9 * κ := by
    rw [div_le_iff₀ h0]
    rcases le_or_gt 0 a with ha | ha
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right ha.le]; positivity
  have hk : 0 < κ - b := by linarith
  set g : ℝ → ℝ := fun x ↦ B.s1 ^ a * Real.exp (-(b * B.s1)) * Real.exp (-(κ - b) * x)
  have hgi : IntegrableOn g (Ioi B.s1) :=
    (exp_neg_integrableOn_Ioi B.s1 hk).const_mul _
  have h1 : ‖∫ x in Ioi B.s1, gI s w x‖ ≤ ∫ x in Ioi B.s1, g x := by
    refine norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx ↦ ?_))
    have hx : B.s1 < x := hx
    rw [norm_gI s w (h0.trans hx)]
    have h2 := B.rpow_le_exp_lin (a := a) hx.le
    calc x ^ a * Real.exp (-κ * x)
        ≤ B.s1 ^ a * Real.exp (max a 0 * (x - B.s1) / B.s1) * Real.exp (-κ * x) := by gcongr
      _ = g x := by
          simp only [g, b]
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  refine h1.trans ?_
  have h3 : ∫ x in Ioi B.s1, g x =
      B.s1 ^ a * Real.exp (-(b * B.s1)) * (Real.exp (-(κ - b) * B.s1) / (κ - b)) := by
    simp only [g]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
  rw [h3]
  have h4 : Real.exp (-(b * B.s1)) * Real.exp (-(κ - b) * B.s1) =
      Real.exp (-(B.s1 * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 / (κ - b) ≤ 10 / κ := by
    rw [div_le_div_iff₀ hk hw]; linarith
  have hsa : 0 ≤ B.s1 ^ a := Real.rpow_nonneg h0.le _
  calc B.s1 ^ a * Real.exp (-(b * B.s1)) * (Real.exp (-(κ - b) * B.s1) / (κ - b))
      = B.s1 ^ a * Real.exp (-(B.s1 * κ)) * (1 / (κ - b)) := by
        rw [← h4]; ring
    _ ≤ B.s1 ^ a * Real.exp (-(B.s1 * κ)) * (10 / κ) := by gcongr
    _ = 10 * B.s1 ^ a * Real.exp (-(B.s1 * κ)) / κ := by ring


/-! ### The decomposition of `∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` -/

/-- The main integral of Lemma P246 (b). -/
def mainI (τ : ℂ) : ℂ := ∫ x in (0 : ℝ)..B.s1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.b x

/-- `∫_{σ₁}^∞ e^{−σ/τ}σ^{j−1/2} dσ`. -/
def Tj (τ : ℂ) (j : ℕ) : ℂ := ∫ x in Ioi B.s1, gI ((j : ℝ) + 1 / 2) (1 / τ) x

/-- `𝔟(σ) − Σ_{j<J} 𝔟_jσ^j`. -/
def RJ (J : ℕ) (σ : ℂ) : ℂ := B.b σ - ∑ j ∈ Finset.range J, B.bj j * σ ^ j

lemma norm_rem_le {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) (τ : ℂ) (J : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 B.s1) :
    ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x‖ ≤
      B.G * Kb * B.ρ⁻¹ ^ J * (x ^ ((J : ℝ) + 1 / 2 - 1) * Real.exp (-(1 / τ).re * x)) := by
  have hx0 := hx.1
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hr := B.taylor_rem hKb hbj (σ := x) (by rw [hn]; exact hx.2) J
  rw [hn] at hr
  rw [norm_mul, norm_mul, V210.norm_cexp_neg_div, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), rpow_half_eq hx0, RJ]
  have hs : 0 ≤ (√x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * ‖B.b x - ∑ j ∈ Finset.range J, B.bj j * x ^ j‖
      ≤ Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * (B.G * Kb * (x / B.ρ) ^ J) := by gcongr
    _ = B.G * Kb * B.ρ⁻¹ ^ J * (x ^ J * (√x)⁻¹ * Real.exp (-(1 / τ).re * x)) := by
        rw [div_pow, inv_pow]; ring

lemma continuousOn_rem (τ : ℂ) (J : ℕ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x)
      (Ioc 0 B.s1) := by
  intro x hx
  have hx0 := hx.1
  have hb : (x : ℂ) ∈ ball (0 : ℂ) B.ρ' := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    linarith [hx.2, B.hs1ρ, B.hρ']
  have h1 : ContinuousAt (fun x : ℝ ↦ B.b x) x :=
    ContinuousAt.comp (g := B.b) (f := fun x : ℝ ↦ (x : ℂ))
      (B.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt (by fun_prop)
  have h2 : ContinuousAt (fun x : ℝ ↦ (((√x)⁻¹ : ℝ) : ℂ)) x :=
    (continuous_ofReal.continuousAt).comp
      ((Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.2 hx0).ne')
  have h3 : ContinuousAt (fun x : ℝ ↦ ∑ j ∈ Finset.range J, B.bj j * (x : ℂ) ^ j) x := by
    fun_prop
  simp only [RJ]
  exact (((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul h2).mul
    (h1.sub h3)).continuousWithinAt

lemma integrable_rem {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x)
      (Ioc 0 B.s1) := by
  have hb := ((integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) (inv_re_pos hτ)).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) B.s1 ⊆ Ioi 0)).const_mul (B.G * Kb * B.ρ⁻¹ ^ J)
  exact hb.mono' ((B.continuousOn_rem τ J).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
      have := B.norm_rem_le hKb hbj τ J hx
      simpa [one_div] using this))

lemma norm_int_rem_le {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖∫ x in (0 : ℝ)..B.s1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x‖ ≤
      B.G * Kb * B.ρ⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) := by
  have hκ := inv_re_pos hτ
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (mem_closedBall_self B.ρ_pos.le))
  have hbi := integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) hκ
  rw [intervalIntegral.integral_of_le B.hs1.le]
  refine (norm_integral_le_of_norm_le ((hbi.mono_set Ioc_subset_Ioi_self).const_mul
    (B.G * Kb * B.ρ⁻¹ ^ J)) ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun x hx ↦ B.norm_rem_le hKb hbj τ J hx))).trans ?_
  rw [integral_const_mul, ← realGamma_int (half_pos' J) hκ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg B.G_pos.le hK0)
    (pow_nonneg (inv_nonneg.2 B.ρ_pos.le) _))
  exact setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) B.s1 ⊆ Ioi 0))

lemma intervalIntegrable_gI {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    IntervalIntegrable (gI ((j : ℝ) + 1 / 2) (1 / τ)) volume 0 B.s1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le B.hs1.le]
  exact (integrable_gI (half_pos' j) (inv_re_pos hτ)).mono_set Ioc_subset_Ioi_self

/-- `D_J = ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ − Σ_{j<J} 𝔟_jΓ(j + ½)τ^{j+1/2}`. -/
def DJ (τ : ℂ) (J : ℕ) : ℂ :=
  B.mainI τ - ∑ j ∈ Finset.range J,
    B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))

lemma DJ_eq {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    B.DJ τ J = (∫ x in (0 : ℝ)..B.s1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x) -
      ∑ j ∈ Finset.range J, B.bj j * B.Tj τ j := by
  have hrem : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x) volume 0 B.s1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le B.hs1.le]
    exact B.integrable_rem hKb hbj hτ J
  have hsum : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range J,
      B.bj j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) volume 0 B.s1 := by
    have := IntervalIntegrable.sum (Finset.range J)
      (fun j _ ↦ (B.intervalIntegrable_gI hτ j).const_mul (B.bj j))
    convert this using 1; funext x; simp [Finset.sum_apply]
  have hpt : ∀ x ∈ Ι (0 : ℝ) B.s1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.b x =
      (∑ j ∈ Finset.range J, B.bj j * gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x := by
    intro x hx
    rw [uIoc_of_le B.hs1.le] at hx
    simp_rw [gI_eq τ _ hx.1]
    rw [RJ, mul_sub, Finset.mul_sum]
    have : ∀ j ∈ Finset.range J, B.bj j * (cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) *
        (x : ℂ) ^ j) = cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (B.bj j * (x : ℂ) ^ j) :=
      fun j _ ↦ by ring
    rw [Finset.sum_congr rfl this]; ring
  have hm : B.mainI τ = (∑ j ∈ Finset.range J, B.bj j * ∫ x in (0 : ℝ)..B.s1,
      gI ((j : ℝ) + 1 / 2) (1 / τ) x) +
        ∫ x in (0 : ℝ)..B.s1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * B.RJ J x := by
    rw [mainI, intervalIntegral.integral_congr_ae (ae_of_all _ hpt),
      intervalIntegral.integral_add hsum hrem,
      intervalIntegral.integral_finsetSum fun j _ ↦ (B.intervalIntegrable_gI hτ j).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hg : ∀ j : ℕ, ∫ x in (0 : ℝ)..B.s1, gI ((j : ℝ) + 1 / 2) (1 / τ) x =
      τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2) - B.Tj τ j := fun j ↦ by
    rw [B.split_gI (inv_re_pos hτ) (half_pos' j), intgI_tau hτ (half_pos' j), Tj]
  rw [DJ, hm]
  simp_rw [hg, mul_sub, Finset.sum_sub_distrib]
  ring

lemma DJ_bound {Kb : ℝ} (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖B.DJ τ J‖ ≤ B.G * Kb * B.ρ⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) +
      ∑ j ∈ Finset.range J, Kb * B.ρ⁻¹ ^ j * ‖B.Tj τ j‖ := by
  rw [B.DJ_eq hKb hbj hτ J]
  refine (norm_sub_le _ _).trans (add_le_add (B.norm_int_rem_le hKb hbj hτ J) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbj j) (norm_nonneg _)

lemma Tj_le1 {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    ‖B.Tj τ j‖ ≤ Real.Gamma ((j : ℝ) + 1 / 2) * (1 / τ).re ^ (-((j : ℝ) + 1 / 2)) :=
  B.norm_tail_gI_le (inv_re_pos hτ) (half_pos' j)

lemma Tj_le2 {τ : ℂ} (hτ : 0 < τ.re) {j : ℕ}
    (hj : (j : ℝ) - 1 / 2 ≤ 0.9 * B.s1 * (1 / τ).re) :
    ‖B.Tj τ j‖ ≤
      10 * B.s1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(B.s1 * (1 / τ).re)) / (1 / τ).re := by
  have h := B.norm_tail_gI_small (inv_re_pos hτ) (s := (j : ℝ) + 1 / 2) (by
    rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]; exact hj)
  rwa [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring] at h

/-- For real `τ = t` and fixed `J`: `D_J = O(t^{J+1/2})`. -/
lemma DJ_small (J : ℕ) :
    ∃ C t1 : ℝ, 0 < t1 ∧ ∀ t : ℝ, 0 < t → t ≤ t1 → ‖B.DJ t J‖ ≤ C * t ^ ((J : ℝ) + 1 / 2) := by
  obtain ⟨Kb, hK0, hKb, hbj⟩ := B.bj_bound
  have hs1 := B.hs1
  set t1 := min 1 (0.9 * B.s1 / (J + 1))
  have ht1 : 0 < t1 := lt_min one_pos (by positivity)
  set C1 := B.G * Kb * B.ρ⁻¹ ^ J * Real.Gamma ((J : ℝ) + 1 / 2)
  set C2 := ∑ j ∈ Finset.range J, Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) *
    ((J + 2).factorial * (1 / B.s1) ^ (J + 2)))
  refine ⟨C1 + C2, t1, ht1, fun t ht htt ↦ ?_⟩
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hκ : (1 / (t : ℂ)).re = 1 / t := by
    rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have ht1' : t ≤ 1 := htt.trans (min_le_left _ _)
  have htJ : t ≤ 0.9 * B.s1 / (J + 1) := htt.trans (min_le_right _ _)
  have hb := B.DJ_bound hKb hbj hτ J
  rw [hκ] at hb
  have hpow : (1 / t) ^ (-((J : ℝ) + 1 / 2)) = t ^ ((J : ℝ) + 1 / 2) := by
    rw [one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
  rw [hpow] at hb
  refine hb.trans ?_
  have hsum : ∑ j ∈ Finset.range J, Kb * B.ρ⁻¹ ^ j * ‖B.Tj (t : ℂ) j‖ ≤
      C2 * t ^ ((J : ℝ) + 1 / 2) := by
    simp only [C2]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hsmall : (j : ℝ) - 1 / 2 ≤ 0.9 * B.s1 * (1 / (t : ℂ)).re := by
      rw [hκ]
      have : (J + 1 : ℝ) * t ≤ 0.9 * B.s1 := by
        rw [le_div_iff₀ (by positivity)] at htJ; linarith
      rw [mul_one_div, le_div_iff₀ ht]
      nlinarith
    have h2 := B.Tj_le2 hτ hsmall
    rw [hκ] at h2
    have he := exp_neg_div_le hs1 ht (J + 2)
    have hKj : 0 ≤ Kb * B.ρ⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 B.ρ_pos.le) _)
    have hsj : 0 ≤ B.s1 ^ ((j : ℝ) - 1 / 2) := Real.rpow_nonneg hs1.le _
    calc Kb * B.ρ⁻¹ ^ j * ‖B.Tj (t : ℂ) j‖
        ≤ Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(B.s1 * (1 / t))) /
            (1 / t)) := by gcongr
      _ = Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(B.s1 / t)) * t) := by
          rw [mul_one_div]; field_simp
      _ ≤ Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (t / B.s1) ^ (J + 2)) * t) := by gcongr
      _ = Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (1 / B.s1) ^ (J + 2))) * (t ^ (J + 3)) := by
          rw [div_pow, one_div_pow, pow_succ t (J + 2)]; ring
      _ ≤ Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) *
            ((J + 2).factorial * (1 / B.s1) ^ (J + 2))) * t ^ ((J : ℝ) + 1 / 2) := by
          have hs1' : 0 ≤ 1 / B.s1 := by positivity
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKj (mul_nonneg (mul_nonneg
            (by norm_num) hsj) (mul_nonneg (by positivity) (pow_nonneg hs1' _))))
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1' (by push_cast; linarith)
  calc B.G * Kb * B.ρ⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * t ^ ((J : ℝ) + 1 / 2)) +
        ∑ j ∈ Finset.range J, Kb * B.ρ⁻¹ ^ j * ‖B.Tj (t : ℂ) j‖
      ≤ C1 * t ^ ((J : ℝ) + 1 / 2) + C2 * t ^ ((J : ℝ) + 1 / 2) := by
        simp only [C1]; linarith [hsum]
    _ = (C1 + C2) * t ^ ((J : ℝ) + 1 / 2) := by ring


/-! ### Formula (1) of the proof -/

/-- The Laplace formula of Lemma P246 (b) for `𝔟`. -/
def HForm (t₀ κ₀ : ℝ) : Prop :=
  ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
    V189.gc I ((t : ℂ) * (1 + σ * I)) = (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
      cexp ((t : ℂ) * (1 + σ * I) / 8) * cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
      (B.mainI ((t : ℂ) * (1 + σ * I)) + ε) ∧
    ‖ε‖ ≤ C / t * Real.exp (-(κ₀ * (1 / (t * (1 + σ ^ 2)))))

lemma formula1 {τ : ℂ} (hτ0 : τ ≠ 0) {g ε : ℂ}
    (h : g = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * cexp (A1 / τ) * (B.mainI τ + ε))
    (J : ℕ) :
    g = cexp (A1 / τ) * (((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) +
      (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * (B.DJ τ J + ε)) := by
  have hm : B.mainI τ = (∑ j ∈ Finset.range J, B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) + B.DJ τ J := by
    rw [DJ]; ring
  rw [h, hm]
  have hc : ∀ j : ℕ, (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) := fun j ↦ by
    have := cpow_combine hτ0 j
    linear_combination (cexp (τ / 8) * B.bj j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  have hs : (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, B.bj j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        ∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hc j
  linear_combination cexp (A1 / τ) * hs

/-! ### Part (a): the coefficients -/

/-- `c_i = (2π)^{−1/2}𝔟_iΓ(i + ½)`. -/
def cB (i : ℕ) : ℂ := ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * B.bj i * Real.Gamma ((i : ℝ) + 1 / 2)

/-- `Σ_{i+m=k} c_i/(8^m m!)`, the coefficients of `e^{τ/8}Σ_i c_iτ^i`. -/
def dK (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), B.cB i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)

lemma F_minus_d (J : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k‖ ≤
      (∑ i ∈ Finset.range J, 2 * ‖B.cB i‖) * t ^ J := by
  have hr := sum_reindex B.cB (t : ℂ) J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), B.cB i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = B.dK k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hiJ : i < J := Finset.mem_range.1 hi
  have e : cexp ((t : ℂ) / 8) * (B.cB i * (t : ℂ) ^ i) -
      B.cB i * (t : ℂ) ^ i * ∑ m ∈ Finset.range (J - i), ((t : ℂ) / 8) ^ m / m.factorial =
      B.cB i * (t : ℂ) ^ i * (cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial) := by
    push_cast; ring
  rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h8 := exp_tail_le (x := t / 8) (by positivity) (by linarith) (N := J - i) (by omega)
  calc ‖B.cB i‖ * t ^ i * ‖cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial‖
      ≤ ‖B.cB i‖ * t ^ i * (2 * t ^ (J - i)) := by
        gcongr
        refine h8.trans ?_
        have hp : (t / 8) ^ (J - i) ≤ t ^ (J - i) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        linarith
    _ = 2 * ‖B.cB i‖ * t ^ J := by
        rw [← Nat.add_sub_cancel' hiJ.le, pow_add, Nat.add_sub_cancel_left]; ring

/-- The expansion of `g_i` at real `τ = t` with the coefficients `dK`, to order `t^J`. -/
lemma key_real {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀) (hκ₀ : 0 < κ₀) (hF : B.HForm t₀ κ₀) (J : ℕ) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖∑ k ∈ Finset.range J, (((√(2 / √3) : ℝ) : ℂ) * V190.bP k - B.dK k) * (t : ℂ) ^ k‖ ≤
        M * t ^ J := by
  obtain ⟨C1, hC1⟩ := V190.lemmaP192_a J
  obtain ⟨C2, hC2⟩ := hF
  obtain ⟨CD, t1, ht1, hD⟩ := B.DJ_small J
  set sq := ((√(2 / √3) : ℝ) : ℂ)
  set M := (∑ i ∈ Finset.range J, 2 * ‖B.cB i‖) +
    Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) + ‖sq‖ * C1
  refine ⟨M, min (min (1 / 20) t₀) t1, lt_min (lt_min (by norm_num) ht₀) ht1,
    fun t ht htd ↦ ?_⟩
  have ht20 : t ≤ 1 / 20 := htd.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt0 : t ≤ t₀ := htd.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htt1 : t ≤ t1 := htd.trans (min_le_right _ _)
  have ht12 : t ≤ 1 / 2 := by linarith
  have ht1' : t ≤ 1 := by linarith
  obtain ⟨ε, hε, h192⟩ := hC1 t 0 ht ht20 le_rfl (Real.sqrt_nonneg _)
  obtain ⟨ε₁, h3, h1⟩ := hC2 t 0 ht htt0 le_rfl (Real.sqrt_nonneg _)
  have hτ0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [V210.tau_real] at h192 h3
  have h3J := B.formula1 hτ0 h3 J
  rw [show (1 : ℝ) / (t * (1 + 0 ^ 2)) = 1 / t by norm_num] at h1
  set E := cexp (A1 / (t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE' : cexp (I * V210.Vcl / (2 * (t : ℂ))) = E := by
    simp only [E, A1]; congr 1; ring
  rw [hE'] at h192
  set P := (2 * π * (t : ℂ)) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8)
  have hF' : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8) *
      (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * (t : ℂ) ^ j) =
      cexp ((t : ℂ) / 8) * ∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [cB]; ring
  rw [hF'] at h3J
  have hid : ∑ k ∈ Finset.range J, (sq * V190.bP k - B.dK k) * (t : ℂ) ^ k =
      (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k) + P * (B.DJ t J + ε₁) - sq * ε := by
    have e1 : ∑ k ∈ Finset.range J, (sq * V190.bP k - B.dK k) * (t : ℂ) ^ k =
        sq * ∑ k ∈ Finset.range J, V190.bP k * (t : ℂ) ^ k -
          ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1]
    have e2 : E * (sq * (∑ k ∈ Finset.range J, V190.bP k * (t : ℂ) ^ k + ε)) =
        E * (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) +
          P * (B.DJ t J + ε₁)) := by rw [← h192, h3J]
    have e3 := mul_left_cancel₀ hE e2
    linear_combination e3
  rw [hid]
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1' |>.trans le_rfl
  have hst2 : √t * √t = t := Real.mul_self_sqrt ht.le
  have b1 := B.F_minus_d J ht ht1'
  have hP : ‖P‖ ≤ Real.exp 1 * (√t)⁻¹ := by
    have := V210.norm_pref_le (σ := 0) ht ht12
    rwa [V210.tau_real] at this
  have hDt : ‖B.DJ t J‖ ≤ CD * (t ^ J * √t) := by
    have := hD t ht htt1
    rwa [Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at this
  have he1 : ‖ε₁‖ ≤ |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) := by
    have hx := exp_neg_div_le hκ₀ ht (J + 2)
    have hC : 0 ≤ |C2| := abs_nonneg _
    calc ‖ε₁‖ ≤ C2 / t * Real.exp (-(κ₀ * (1 / t))) := h1
      _ ≤ |C2| / t * Real.exp (-(κ₀ / t)) := by
          rw [mul_one_div]; gcongr; exact le_abs_self _
      _ ≤ |C2| / t * ((J + 2).factorial * (t / κ₀) ^ (J + 2)) := by gcongr
      _ = |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * t) := by
          rw [div_pow, one_div_pow, pow_succ, pow_succ]
          field_simp
      _ = |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) * √t := by
          have e : t ^ J * t = t ^ J * √t * √t := by rw [mul_assoc, hst2]
          rw [e]; ring
      _ ≤ |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2) * (t ^ J * √t) * 1 := by
          have : 0 ≤ 1 / κ₀ := by positivity
          gcongr
      _ = _ := by ring
  have bP : ‖P * (B.DJ t J + ε₁)‖ ≤
      Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * t ^ J := by
    rw [norm_mul]
    have hsum : ‖B.DJ t J + ε₁‖ ≤
        (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * (t ^ J * √t) := by
      refine (norm_add_le _ _).trans ?_; linarith
    calc ‖P‖ * ‖B.DJ t J + ε₁‖
        ≤ Real.exp 1 * (√t)⁻¹ * ((CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) *
            (t ^ J * √t)) :=
          mul_le_mul hP hsum (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (CD + |C2| * (J + 2).factorial * (1 / κ₀) ^ (J + 2)) * t ^ J := by
          field_simp
  have bS : ‖sq * ε‖ ≤ ‖sq‖ * C1 * t ^ J := by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hε (norm_nonneg _)
  calc ‖(cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k) + P * (B.DJ t J + ε₁) - sq * ε‖
      ≤ ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, B.cB i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * (t : ℂ) ^ k‖ + ‖P * (B.DJ t J + ε₁)‖ + ‖sq * ε‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ M * t ^ J := by simp only [M]; nlinarith

lemma coeff_eq {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀) (hκ₀ : 0 < κ₀) (hF : B.HForm t₀ κ₀) (j : ℕ) :
    ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = B.dK j := by
  obtain ⟨M, δ, hδ, h⟩ := B.key_real ht₀ hκ₀ hF (j + 1)
  have := poly_zero (d := fun k ↦ ((√(2 / √3) : ℝ) : ℂ) * V190.bP k - B.dK k) hδ h j
    (Nat.lt_succ_self j)
  exact sub_eq_zero.1 this


lemma cB_bound {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) (i : ℕ) :
    ‖B.cB i‖ ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π * (i.factorial * B.ρ⁻¹ ^ i) := by
  rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos (half_pos' i)).le]
  calc ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * ‖B.bj i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
      ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * (Kb * B.ρ⁻¹ ^ i) * (√π * i.factorial) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbj i) (norm_nonneg _)) (gamma_half_le i)
          (Real.Gamma_pos_of_pos (half_pos' i)).le
          (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 B.ρ_pos.le) _)))
    _ = _ := by ring

lemma bP_bound {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀) (hκ₀ : 0 < κ₀) (hF : B.HForm t₀ κ₀) :
    ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j := by
  obtain ⟨Kb, hK0, -, hbj⟩ := B.bj_bound
  set q := √(2 / √3)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  have hρ := B.ρ_pos
  refine ⟨q⁻¹ * (c2 * Kb * √π * Real.exp (B.ρ / 8)), fun j ↦ ?_⟩
  have hd : ‖B.dK j‖ ≤ c2 * Kb * √π * Real.exp (B.ρ / 8) * (j.factorial * B.ρ⁻¹ ^ j) := by
    rw [dK]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖B.cB i * ((1 / 8 : ℂ) ^ (j - i) /
        (j - i).factorial)‖ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hn8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
      rw [hn8]
      have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
      have hρ' : B.ρ⁻¹ ^ i = B.ρ⁻¹ ^ j * B.ρ ^ (j - i) := by
        have hρ0 := hρ.ne'
        rw [inv_pow, inv_pow, ← Nat.add_sub_cancel' hij, pow_add, Nat.add_sub_cancel_left]
        field_simp
      calc ‖B.cB i‖ * ((1 / 8) ^ (j - i) / (j - i).factorial)
          ≤ c2 * Kb * √π * (i.factorial * B.ρ⁻¹ ^ i) *
              ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact B.cB_bound hK0 hbj i
        _ ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ i) *
            ((1 / 8) ^ (j - i) / (j - i).factorial) := by gcongr
        _ = c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
            ((B.ρ / 8) ^ (j - i) / (j - i).factorial) := by
            rw [hρ']; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ) ≤
        Real.exp (B.ρ / 8) := by
      rw [Finset.sum_range_reflect (fun m ↦ (B.ρ / 8) ^ m / (m.factorial : ℝ)) (j + 1)
        |>.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
          simp only [Nat.add_sub_cancel] ) |>.symm]
      exact Real.sum_le_exp_of_nonneg (by positivity) _
    have h0 : 0 ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) := by positivity
    calc c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) *
          ∑ i ∈ Finset.range (j + 1), (B.ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ)
        ≤ c2 * Kb * √π * (j.factorial * B.ρ⁻¹ ^ j) * Real.exp (B.ρ / 8) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = _ := by ring
  have he := B.coeff_eq ht₀ hκ₀ hF j
  have hn : ‖V190.bP j‖ = q⁻¹ * ‖B.dK j‖ := by
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, inv_mul_cancel_left₀ hq.ne']
  rw [hn]
  calc q⁻¹ * ‖B.dK j‖ ≤ q⁻¹ * (c2 * Kb * √π * Real.exp (B.ρ / 8) *
        (j.factorial * B.ρ⁻¹ ^ j)) := by gcongr
    _ = _ := by ring

/-! ### Part (b) -/

lemma geomG (J : ℕ) : ∑ j ∈ Finset.range J, (B.s1 / B.ρ) ^ j ≤ B.G := by
  calc ∑ j ∈ Finset.range J, (B.s1 / B.ρ) ^ j ≤ ∑' j : ℕ, (B.s1 / B.ρ) ^ j :=
        Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg B.q_nonneg j)
          (summable_geometric_of_lt_one B.q_nonneg B.q_lt)
    _ = B.G := by rw [tsum_geometric_of_lt_one B.q_nonneg B.q_lt, G]

/-- `𝔐_J(ϰ) = max{Γ(x + ½)(ρϰ)^{−x} : min(J, 0.9σ₁ϰ) ≤ x ≤ J}`. -/
def MJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (B.ρ * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * B.s1 * κ)) J)

lemma le_MJ {J : ℕ} {κ : ℝ} (hκ : 0 < κ) {x : ℝ}
    (hx : x ∈ Icc (min (J : ℝ) (0.9 * B.s1 * κ)) J) :
    Real.Gamma (x + 1 / 2) * (B.ρ * κ) ^ (-x) ≤ B.MJ J κ := by
  have hs1 := B.hs1
  have hm : 0 ≤ min (J : ℝ) (0.9 * B.s1 * κ) :=
    le_min (Nat.cast_nonneg J) (by positivity)
  have hc : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (B.ρ * κ) ^ (-x))
      (Icc (min (J : ℝ) (0.9 * B.s1 * κ)) J) := by
    intro y hy
    have hy0 : 0 < y + 1 / 2 := by linarith [hy.1]
    have hG : ContinuousAt Real.Gamma (y + 1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        intro h; linarith).continuousAt
    have h1 : ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + 1 / 2)) y :=
      ContinuousAt.comp (g := Real.Gamma) hG (by fun_prop)
    have h2 : ContinuousAt (fun x : ℝ ↦ (B.ρ * κ) ^ (-x)) y :=
      (Real.continuousAt_const_rpow (mul_pos B.ρ_pos hκ).ne').comp continuous_neg.continuousAt
    exact (h1.mul h2).continuousWithinAt
  exact le_csSup (isCompact_Icc.bddAbove_image hc) (mem_image_of_mem _ hx)

lemma MJ_J {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (B.ρ * κ) ^ (-(J : ℝ)) ≤ B.MJ J κ :=
  B.le_MJ hκ ⟨min_le_left _ _, le_rfl⟩

lemma MJ_nonneg {J : ℕ} {κ : ℝ} (hκ : 0 < κ) : 0 ≤ B.MJ J κ :=
  (mul_nonneg (Real.Gamma_pos_of_pos (half_pos' J)).le
    (Real.rpow_nonneg (mul_pos B.ρ_pos hκ).le _)).trans (B.MJ_J hκ)

lemma rpow_split {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    B.ρ⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2)) = (B.ρ * κ) ^ (-(j : ℝ)) * κ ^ (-(1 / 2 : ℝ)) := by
  rw [show -((j : ℝ) + 1 / 2) = -(j : ℝ) + -(1 / 2) by ring, Real.rpow_add hκ,
    Real.mul_rpow B.ρ_pos.le hκ.le, Real.rpow_neg B.ρ_pos.le, Real.rpow_natCast, inv_pow]
  ring

/-- `|D_J| ≤ K_b(G + J)𝔐_J(ϰ)ϰ^{−1/2} + 10GK_bσ₁^{−1/2}e^{−σ₁ϰ}/ϰ`. -/
lemma DJ_bound2 {Kb : ℝ} (hK0 : 0 ≤ Kb) (hKb : ∀ σ ∈ closedBall (0 : ℂ) B.ρ, ‖B.b σ‖ ≤ Kb)
    (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j) {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖B.DJ τ J‖ ≤ Kb * (B.G + J) * B.MJ J (1 / τ).re * (1 / τ).re ^ (-(1 / 2 : ℝ)) +
      10 * B.G * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * (1 / τ).re)) / (1 / τ).re := by
  set κ := (1 / τ).re
  have hκ : 0 < κ := inv_re_pos hτ
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hM := B.MJ_nonneg (J := J) hκ
  have hG := B.G_pos
  have hs1 := B.hs1
  have hρ := B.ρ_pos
  have hb := B.DJ_bound hKb hbj hτ J
  have h1 : B.G * Kb * B.ρ⁻¹ ^ J *
      (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) ≤
      B.G * Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by
    rw [show B.G * Kb * B.ρ⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) *
      κ ^ (-((J : ℝ) + 1 / 2))) = B.G * Kb * (Real.Gamma ((J : ℝ) + 1 / 2) *
        (B.ρ⁻¹ ^ J * κ ^ (-((J : ℝ) + 1 / 2)))) by ring,
      B.rpow_split hκ, ← mul_assoc (Real.Gamma _), mul_assoc (B.G * Kb) (B.MJ J κ)]
    gcongr
    exact B.MJ_J hκ
  set A : ℕ → ℝ := fun j ↦
    10 * Kb * (√B.s1)⁻¹ * (B.s1 / B.ρ) ^ j * Real.exp (-(B.s1 * κ)) / κ
  have h2 : ∀ j ∈ Finset.range J, Kb * B.ρ⁻¹ ^ j * ‖B.Tj τ j‖ ≤ A j + Kb * B.MJ J κ *
      κ ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hKj : 0 ≤ Kb * B.ρ⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 hρ.le) _)
    have hA : 0 ≤ A j := by simp only [A]; positivity
    have hB : 0 ≤ Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by positivity
    by_cases hc : (j : ℝ) - 1 / 2 ≤ 0.9 * B.s1 * κ
    · have h := B.Tj_le2 hτ hc
      have e : Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(B.s1 * κ)) / κ) =
          A j := by
        simp only [A]
        rw [show (j : ℝ) - 1 / 2 = (j : ℝ) + 1 / 2 - 1 by ring, rpow_half_eq hs1, div_pow,
          inv_pow]
        ring
      calc Kb * B.ρ⁻¹ ^ j * ‖B.Tj τ j‖
          ≤ Kb * B.ρ⁻¹ ^ j * (10 * B.s1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(B.s1 * κ)) / κ) :=
            mul_le_mul_of_nonneg_left h hKj
        _ ≤ A j + Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by rw [e]; linarith
    · push Not at hc
      have hmem : (j : ℝ) ∈ Icc (min (J : ℝ) (0.9 * B.s1 * κ)) J :=
        ⟨(min_le_right _ _).trans (by linarith), hjJ.le⟩
      have hM' := B.le_MJ hκ hmem
      calc Kb * B.ρ⁻¹ ^ j * ‖B.Tj τ j‖
          ≤ Kb * B.ρ⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) * κ ^ (-((j : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (B.Tj_le1 hτ j) hKj
        _ = Kb * (Real.Gamma ((j : ℝ) + 1 / 2) * (B.ρ * κ) ^ (-(j : ℝ))) *
            κ ^ (-(1 / 2 : ℝ)) := by
            rw [show Kb * B.ρ⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) *
              κ ^ (-((j : ℝ) + 1 / 2))) = Kb * Real.Gamma ((j : ℝ) + 1 / 2) *
                (B.ρ⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2))) by ring, B.rpow_split hκ]
            ring
        _ ≤ Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ A j + Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : ∑ j ∈ Finset.range J, (A j + Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ))) ≤
      10 * B.G * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * κ)) / κ +
        J * (Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs : ∑ j ∈ Finset.range J, A j = 10 * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * κ)) / κ *
        ∑ j ∈ Finset.range J, (B.s1 / B.ρ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [A]; ring
    have hc0 : 0 ≤ 10 * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * κ)) / κ := by positivity
    have := mul_le_mul_of_nonneg_left (B.geomG J) hc0
    have e : 10 * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * κ)) / κ * B.G =
        10 * B.G * Kb * (√B.s1)⁻¹ * Real.exp (-(B.s1 * κ)) / κ := by ring
    rw [hs]; linarith
  calc ‖B.DJ τ J‖ ≤ _ := hb
    _ ≤ B.G * Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) + (10 * B.G * Kb * (√B.s1)⁻¹ *
        Real.exp (-(B.s1 * κ)) / κ + J * (Kb * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)))) :=
        add_le_add h1 ((Finset.sum_le_sum h2).trans h3)
    _ = _ := by ring


lemma X_bound {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖B.bj j‖ ≤ Kb * B.ρ⁻¹ ^ j)
    {τ : ℂ} (hτ2 : ‖τ‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) (hτκ : ‖τ‖ * κ ≤ 1) {J : ℕ} (hJ : 1 ≤ J) :
    ‖cexp (τ / 8) * (∑ i ∈ Finset.range J, B.cB i * τ ^ i) -
        ∑ k ∈ Finset.range J, B.dK k * τ ^ k‖ ≤
      4 * (‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π) * Real.exp (B.ρ / 8) * J *
        B.MJ J κ := by
  set cc := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π
  have hcc : 0 ≤ cc := by positivity
  have hr := sum_reindex B.cB τ J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), B.cB i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = B.dK k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set T := ‖τ‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hρ0 := B.ρ_pos
  have hterm : ∀ i ∈ Finset.range J, ‖cexp (τ / 8) * (B.cB i * τ ^ i) -
      B.cB i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖ ≤
      2 * cc * (T / B.ρ) ^ J * J.factorial * ((B.ρ / 8) ^ (J - i) / (J - i).factorial) := by
    intro i hi
    have hiJ : i < J := Finset.mem_range.1 hi
    have e : cexp (τ / 8) * (B.cB i * τ ^ i) -
        B.cB i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial =
        B.cB i * τ ^ i * (cexp (τ / 8) -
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
    have hci := B.cB_bound hK0 hbj i
    have hfi : (i.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hiJ.le
    calc ‖B.cB i‖ * T ^ i * ‖cexp (τ / 8) -
          ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖
        ≤ cc * (i.factorial * B.ρ⁻¹ ^ i) * T ^ i * (2 * (T / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
      _ = 2 * cc * (T / B.ρ) ^ J * i.factorial * ((B.ρ / 8) ^ (J - i) /
            (J - i).factorial) := by
          rw [← Nat.add_sub_cancel' hiJ.le]
          simp only [Nat.add_sub_cancel_left, div_pow, pow_add, inv_pow]
          field_simp
      _ ≤ 2 * cc * (T / B.ρ) ^ J * J.factorial * ((B.ρ / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hs := sum_refl_le_exp (x := B.ρ / 8) (by positivity) J
  have hκ1 : (T / B.ρ) ^ J ≤ (B.ρ * κ) ^ (-(J : ℝ)) := by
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
  have hM := B.MJ_J (J := J) hκ
  have hG0 : 0 ≤ Real.Gamma ((J : ℝ) + 1 / 2) := (Real.Gamma_pos_of_pos (half_pos' J)).le
  have hp0 : 0 ≤ (T / B.ρ) ^ J := by positivity
  have hf0 : (0 : ℝ) ≤ J.factorial := by positivity
  calc 2 * cc * (T / B.ρ) ^ J * J.factorial *
        ∑ i ∈ Finset.range J, (B.ρ / 8) ^ (J - i) / ((J - i).factorial : ℝ)
      ≤ 2 * cc * (T / B.ρ) ^ J * J.factorial * Real.exp (B.ρ / 8) := by gcongr
    _ ≤ 2 * cc * (B.ρ * κ) ^ (-(J : ℝ)) * (2 * J * Real.Gamma ((J : ℝ) + 1 / 2)) *
        Real.exp (B.ρ / 8) := by gcongr
    _ = 4 * cc * Real.exp (B.ρ / 8) * J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (B.ρ * κ) ^ (-(J : ℝ))) := by ring
    _ ≤ 4 * cc * Real.exp (B.ρ / 8) * J * B.MJ J κ := by gcongr

/-- Lemma P247 (b) for `BD`: `|g_i − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤
C·t^{−2}·|e^{A₁/τ}|·(e^{−κ₁ϰ} + J·𝔐_J(ϰ))`, `κ₁ = min(κ₀, σ₁)`. -/
theorem P247_b {t₀ κ₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1 / 2) (hκ₀ : 0 < κ₀)
    (hF : B.HForm t₀ κ₀) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(min κ₀ B.s1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  have hcoef := B.coeff_eq ht₀ hκ₀ hF
  obtain ⟨C2, hC2⟩ := hF
  obtain ⟨Kb, hK0, hKb, hbj⟩ := B.bj_bound
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (B.ρ / 8)
  set e := Real.exp 1
  set s' := (√B.s1)⁻¹
  have hCX : 0 ≤ CX := by positivity
  have hs' : 0 ≤ s' := by positivity
  have hG := B.G_pos
  set C := CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s' + e * |C2|
  refine ⟨C, fun t σ J ht ht0 hσ0 hσ hJ ↦ ?_⟩
  have ht1 : t ≤ 1 / 2 := ht0.trans ht₀1
  have hσl : |σ| ≤ V210.lamB := by rw [abs_of_nonneg hσ0]; exact hσ
  obtain ⟨ε, h3, h1⟩ := hC2 t σ ht ht0 hσ0 hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  set κ := (1 / τ).re
  have hκdef : 1 / (t * (1 + σ ^ 2)) = κ := (V210.re_inv_tau ht).symm
  rw [hκdef] at h1
  obtain ⟨hκ, hτκ, hτ2, hq4, hq16⟩ := V210.tau_facts ht ht1 hσl
  have hτre : 0 < τ.re := by simpa [τ] using ht
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_re] at hτre; exact lt_irrefl _ hτre
  have h3J := B.formula1 hτ0 h3 J
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hM := B.MJ_nonneg (J := J) hκ
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  set E := cexp (A1 / τ)
  set P := (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)
  have hP : ‖P‖ ≤ e * (√t)⁻¹ := V210.norm_pref_le ht ht1
  set sq := ((√(2 / √3) : ℝ) : ℂ)
  set X := cexp (τ / 8) * (∑ i ∈ Finset.range J, B.cB i * τ ^ i) -
    ∑ k ∈ Finset.range J, B.dK k * τ ^ k
  have hF' : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, B.bj j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) =
      cexp (τ / 8) * ∑ i ∈ Finset.range J, B.cB i * τ ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [cB]; ring
  rw [hF'] at h3J
  have hsq : sq * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      ∑ k ∈ Finset.range J, B.dK k * τ ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hcoef k]; ring
  have hid : V189.gc I τ - sq * E * ∑ j ∈ Finset.range J, V190.bP j * τ ^ j =
      E * (X + P * (B.DJ τ J + ε)) := by
    rw [h3J]; simp only [X, P]
    linear_combination (-E) * hsq
  rw [hid, norm_mul]
  -- the pieces
  set k1 := min κ₀ B.s1
  set W := Real.exp (-(k1 * κ)) + J * B.MJ J κ
  have hJM : 0 ≤ (J : ℝ) * B.MJ J κ := by positivity
  have hEk : 0 ≤ Real.exp (-(k1 * κ)) := (Real.exp_pos _).le
  have hW1 : Real.exp (-(k1 * κ)) ≤ W := by linarith
  have hW2 : (J : ℝ) * B.MJ J κ ≤ W := by linarith
  have ht2 : 1 ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hsqt : (√t)⁻¹ ≤ 1 / t := by
    rw [one_div]
    refine inv_anti₀ ht ?_
    calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (by linarith) |>.trans le_rfl)
          (Real.sqrt_nonneg _)
      _ = √t := mul_one _
  have hst2 : (√t)⁻¹ / t ≤ 1 / t ^ 2 := by
    calc (√t)⁻¹ / t ≤ (1 / t) / t := by gcongr
      _ = 1 / t ^ 2 := by field_simp
  have hX := B.X_bound hK0 hbj hτ2 hκ hτκ hJ
  have hX' : ‖X‖ ≤ CX * W := by
    have : ‖X‖ ≤ CX * (J * B.MJ J κ) := by simp only [CX, X] at hX ⊢; linarith
    exact this.trans (by gcongr)
  have hD := B.DJ_bound2 hK0 hKb hbj hτre J
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hs1e : Real.exp (-(B.s1 * κ)) ≤ Real.exp (-(k1 * κ)) := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right κ₀ B.s1) hκ.le; linarith)
  have hPD : ‖P‖ * ‖B.DJ τ J‖ ≤ (4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W := by
    have hb1 : (√t)⁻¹ * ‖B.DJ τ J‖ ≤ 4 * Kb * (B.G + 1) * (J * B.MJ J κ) +
        160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) := by
      have hsi : 0 ≤ (√t)⁻¹ := by positivity
      refine (mul_le_mul_of_nonneg_left hD hsi).trans ?_
      have ea : (√t)⁻¹ * (Kb * (B.G + J) * B.MJ J κ * κ ^ (-(1 / 2 : ℝ)) +
          10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) / κ) =
          Kb * (B.G + J) * B.MJ J κ * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) * ((√t)⁻¹ / κ) := by ring
      rw [ea]
      have hA : 0 ≤ Kb * (B.G + J) * B.MJ J κ := by positivity
      have hB : 0 ≤ 10 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) := by positivity
      have i1 := mul_le_mul_of_nonneg_left hq4 hA
      have i2 := mul_le_mul_of_nonneg_left hq16 hB
      have i3 : Kb * (B.G + J) * B.MJ J κ * 4 ≤ 4 * Kb * (B.G + 1) * (J * B.MJ J κ) := by
        have h0 : 0 ≤ 4 * (Kb * B.MJ J κ) := by positivity
        have e : (B.G + 1) * J - (B.G + J) = B.G * (J - 1) := by ring
        have hGJ : B.G + J ≤ (B.G + 1) * J := by
          have := mul_nonneg hG.le (sub_nonneg.2 hJ1); linarith
        have := mul_le_mul_of_nonneg_left hGJ h0
        calc Kb * (B.G + J) * B.MJ J κ * 4 = 4 * (Kb * B.MJ J κ) * (B.G + J) := by ring
          _ ≤ 4 * (Kb * B.MJ J κ) * ((B.G + 1) * J) := this
          _ = _ := by ring
      linarith
    have hb2 : 4 * Kb * (B.G + 1) * (J * B.MJ J κ) +
        160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) ≤
        (4 * Kb * (B.G + 1) + 160 * B.G * Kb * s') * W := by
      have h1' : 160 * B.G * Kb * s' * Real.exp (-(B.s1 * κ)) ≤ 160 * B.G * Kb * s' * W :=
        mul_le_mul_of_nonneg_left (hs1e.trans hW1) (by positivity)
      have h2' : 4 * Kb * (B.G + 1) * (J * B.MJ J κ) ≤ 4 * Kb * (B.G + 1) * W :=
        mul_le_mul_of_nonneg_left hW2 (by positivity)
      linarith
    calc ‖P‖ * ‖B.DJ τ J‖ ≤ e * (√t)⁻¹ * ‖B.DJ τ J‖ :=
          mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = e * ((√t)⁻¹ * ‖B.DJ τ J‖) := by ring
      _ ≤ e * ((4 * Kb * (B.G + 1) + 160 * B.G * Kb * s') * W) :=
          mul_le_mul_of_nonneg_left (hb1.trans hb2) (by positivity)
      _ = _ := by ring
  have hPe : ‖P‖ * ‖ε‖ ≤ e * |C2| * (1 / t ^ 2) * W := by
    have hk0e : Real.exp (-(κ₀ * κ)) ≤ Real.exp (-(k1 * κ)) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right (min_le_left κ₀ B.s1) hκ.le; linarith)
    have hC : ‖ε‖ ≤ |C2| / t * Real.exp (-(k1 * κ)) :=
      h1.trans (mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) ht.le) hk0e
        (Real.exp_pos _).le (by positivity))
    calc ‖P‖ * ‖ε‖ ≤ (e * (√t)⁻¹) * (|C2| / t * Real.exp (-(k1 * κ))) :=
          mul_le_mul hP hC (norm_nonneg _) (by positivity)
      _ = e * |C2| * ((√t)⁻¹ / t) * Real.exp (-(k1 * κ)) := by ring
      _ ≤ e * |C2| * (1 / t ^ 2) * W := by gcongr
  have hsum : ‖X + P * (B.DJ τ J + ε)‖ ≤ C / t ^ 2 * W := by
    have h0 : ‖X + P * (B.DJ τ J + ε)‖ ≤ ‖X‖ + (‖P‖ * ‖B.DJ τ J‖ + ‖P‖ * ‖ε‖) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    have hW0 : 0 ≤ W := by positivity
    have hA0 : 0 ≤ CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s' := by positivity
    have hT : (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W ≤
        (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * (1 / t ^ 2) * W := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hA0) hW0
      rwa [mul_one] at this
    have e2 : C / t ^ 2 * W = (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') *
        (1 / t ^ 2) * W + e * |C2| * (1 / t ^ 2) * W := by simp only [C]; ring
    rw [e2]
    have hPD' := hPD
    have hsplit : (CX + 4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W =
        CX * W + (4 * e * Kb * (B.G + 1) + 160 * e * B.G * Kb * s') * W := by ring
    linarith
  calc ‖E‖ * ‖X + P * (B.DJ τ J + ε)‖ ≤ ‖E‖ * (C / t ^ 2 * W) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = _ := by ring

end BD

/-! ### The instance from the saddle data -/

namespace SaddleData

variable (D : SaddleData)

/-- `𝔟_i = e^{−iπ/4}·bB û` on `|σ| < R²/2`, `σ₁ = r²/2`, `ρ = (σ₁ + R²/2)/2`. -/
def bd : BD where
  b σ := cexp (-(π / 4 : ℂ) * I) * V210.bB D.uh σ
  s1 := D.rr ^ 2 / 2
  ρ := (D.rr ^ 2 / 2 + D.R ^ 2 / 2) / 2
  ρ' := D.R ^ 2 / 2
  hs1 := by have := D.rr_pos; positivity
  hs1ρ := by
    have := D.rr_pos; have h := D.rr_lt_R
    have : D.rr ^ 2 < D.R ^ 2 := by nlinarith
    linarith
  hρ' := by
    have := D.rr_pos; have h := D.rr_lt_R
    have : D.rr ^ 2 < D.R ^ 2 := by nlinarith
    linarith
  diff := (differentiableOn_bB' D.hypL).const_mul _

/-- `bd` with a chosen radius `σ₁ < ρ < R²/2`. -/
def bdR (ρ : ℝ) (h1 : D.rr ^ 2 / 2 < ρ) (h2 : ρ < D.R ^ 2 / 2) : BD where
  b σ := cexp (-(π / 4 : ℂ) * I) * V210.bB D.uh σ
  s1 := D.rr ^ 2 / 2
  ρ := ρ
  ρ' := D.R ^ 2 / 2
  hs1 := by have := D.rr_pos; positivity
  hs1ρ := h1
  hρ' := h2
  diff := (differentiableOn_bB' D.hypL).const_mul _

lemma hFormR (ρ : ℝ) (h1 : D.rr ^ 2 / 2 < ρ) (h2 : ρ < D.R ^ 2 / 2) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ (D.bdR ρ h1 h2).HForm t₀ D.κL := by
  obtain ⟨t₀, C, ht₀, h⟩ := D.laplaceX
  refine ⟨min t₀ (1 / 2), lt_min ht₀ (by norm_num), min_le_right _ _, C,
    fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  obtain ⟨ε, h1, h2⟩ := h t σ ht (ht0.trans (min_le_left _ _)) hσ0 hσ
  exact ⟨ε, h1, h2⟩

lemma hForm : ∃ t₀ κ₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧ 0 < κ₀ ∧ D.bd.HForm t₀ κ₀ := by
  obtain ⟨t₀, C, κ₀, ht₀, hκ₀, h⟩ := D.laplace
  refine ⟨min t₀ (1 / 2), κ₀, lt_min ht₀ (by norm_num), min_le_right _ _, hκ₀, C,
    fun t σ ht ht0 hσ0 hσ ↦ ?_⟩
  obtain ⟨ε, h1, h2⟩ := h t σ ht (ht0.trans (min_le_left _ _)) hσ0 hσ
  exact ⟨ε, h1, h2⟩

end SaddleData

/-- **Lemma P247 (a)** of v211, a soft form.

[formalises: v211 Lemma P247 (a, soft)]

Scope: there are `𝔟_i = e^{−iπ/4}·bB û` (of `lemmaP246_b`; `BD`: holomorphic on `|σ| < ρ′`,
`0 < σ₁ < ρ < ρ′`) such that the identity of formal series
`(2/√3)^{1/2}Σ_j b_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j` holds coefficientwise,
`(2/√3)^{1/2}b_j = Σ_{i+m=j} c_i/(8^m m!)` with `c_i = (2π)^{−1/2}𝔟_{i,i}Γ(i + ½)` (`BD.dK`), and
`|b_j| ≤ K·j!·ρ^{−j}` for all `j`. Here `b_j = bP j` are the coefficients of Lemma P192 (a) of
v190 (as formalised there). The radius `ρ` is not explicit (v211: `ρ_i = 0.28`). -/
theorem lemmaP247_a : ∃ B : BD, (∀ j : ℕ, ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = B.dK j) ∧
    ∃ K, ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * B.ρ⁻¹ ^ j := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, κ₀, ht₀, -, hκ₀, hF⟩ := D.hForm
  exact ⟨D.bd, D.bd.coeff_eq ht₀ hκ₀ hF, D.bd.bP_bound ht₀ hκ₀ hF⟩

/-- **Lemma P247 (b)** of v211, a soft form.

[formalises: v211 Lemma P247 (b, soft)]

Scope: there are `B : BD` (as in (a)), `t₀, κ₁ > 0` and `C` such that for `0 < t ≤ t₀`,
`0 ≤ σ ≤ λ = √15`, `τ = t(1 + iσ)`, `ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g_i(τ) − (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} b_jτ^j| ≤ C·t^{−2}·|e^{A₁/τ}|·(e^{−κ₁ϰ} + J·𝔐_J(ϰ))`,
with `𝔐_J(ϰ) = B.MJ J ϰ` the maximum of `Γ(x + ½)(ρϰ)^{−x}` over real
`x ∈ [min(J, 0.9σ₁ϰ), J]`. The power `t^{−2}` stands for the `t^{−C}` of v211; `κ₁ = min(κ₀, σ₁)`;
the constants are not explicit. -/
theorem lemmaP247_b : ∃ B : BD, ∃ t₀ κ₁ C : ℝ, 0 < t₀ ∧ 0 < κ₁ ∧
    ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 → 1 ≤ J →
      ‖V189.gc I ((t : ℂ) * (1 + σ * I)) - ((√(2 / √3) : ℝ) : ℂ) *
          cexp (A1 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.bP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C / t ^ 2 * ‖cexp (A1 / ((t : ℂ) * (1 + σ * I)))‖ *
          (Real.exp (-(κ₁ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨D⟩ := exists_saddleData
  obtain ⟨t₀, κ₀, ht₀, ht₀1, hκ₀, hF⟩ := D.hForm
  obtain ⟨C, hC⟩ := D.bd.P247_b ht₀ ht₀1 hκ₀ hF
  exact ⟨D.bd, t₀, min κ₀ D.bd.s1, C, ht₀, lt_min hκ₀ D.bd.hs1, hC⟩

end MockTheta.V211
