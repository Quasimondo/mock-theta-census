module

public import MockTheta.LemmaP242
public import MockTheta.LemmaP192b
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic

/-!
# v210: Lemma P243, the bounds with factorials

(a) As formal series `(2/√5)^{1/2}Σ_j a_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_jΓ(j + ½)τ^j`, stated
coefficientwise, and `|a_j| ≤ K·j!·ρ^{−j}`. (b) For `0 < t ≤ 1/2`, `|σ| ≤ λ`, `J ≥ 1`:
`|g₁(τ) − (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j| ≤ Ct^{−1/2}e^{0.2445/t} +
Ce^{A₀ϰ}(e^{−σ₁ϰ} + J·𝔐_J(ϰ))`.

`∫₀^∞ e^{−wx}x^{s−1} dx = Γ(s)w^{−s}` for `Re w > 0` by the identity theorem from real `w`.
With the Taylor coefficients `𝔟_j` of `𝔟` on `|σ| ≤ ρ`,
`D_J = ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟 − Σ_{j<J} 𝔟_jΓ(j + ½)τ^{j+1/2}` is the Laplace integral of the
Taylor remainder minus the tails `∫_{σ₁}^∞`, bounded in the two cases `j − ½ ≶ 0.9σ₁ϰ`.
Lemma P242 (b) then gives formula (1) of the proof. (a) follows at real `τ = t` from uniqueness of
asymptotic expansions against Lemma P192 (b) of v190; (b) from (1), (a) and the tail of the
exponential series, with `J! ≤ (J + ½)^{1/2}Γ(J + ½)` (log-convexity of `Γ`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### `∫₀^∞ e^{−wx}x^{s−1} dx = Γ(s)w^{−s}` for complex `w`, `Re w > 0` -/

/-- The integrand `e^{−wx}x^{s−1}`. -/
def gI (s : ℝ) (w : ℂ) (x : ℝ) : ℂ := cexp (-(w * x)) * ((x ^ (s - 1) : ℝ) : ℂ)

lemma norm_gI (s : ℝ) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖gI s w x‖ = x ^ (s - 1) * Real.exp (-w.re * x) := by
  rw [gI, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hx.le _)]
  rw [show (-(w * (x : ℂ))).re = -w.re * x by simp]; ring

lemma continuousOn_rpow_Ioi (a : ℝ) : ContinuousOn (fun x : ℝ ↦ x ^ a) (Ioi 0) := fun x hx ↦
  (Real.continuousAt_rpow_const x a (Or.inl (ne_of_gt hx))).continuousWithinAt

lemma integrableOn_rpow_exp {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * Real.exp (-b * x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha one_pos hb
  simpa only [Real.rpow_one] using h

lemma aesm_gI (s : ℝ) (w : ℂ) : AEStronglyMeasurable (gI s w) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  exact (by fun_prop : Continuous fun x : ℝ ↦ cexp (-(w * x))).continuousOn.mul
    (continuous_ofReal.comp_continuousOn (continuousOn_rpow_Ioi _))

lemma integrable_gI {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (gI s w) (Ioi 0) := by
  exact Integrable.mono' (integrableOn_rpow_exp (a := s - 1) (by linarith) hw) (aesm_gI s w)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ (norm_gI s w hx).le))

lemma differentiableAt_intgI {s : ℝ} (hs : 0 < s) {w0 : ℂ} (hw0 : 0 < w0.re) :
    DifferentiableAt ℂ (fun w ↦ ∫ x in Ioi (0 : ℝ), gI s w x) w0 := by
  set c := w0.re / 2
  have hc : 0 < c := by positivity
  set F' : ℂ → ℝ → ℂ := fun w x ↦ -(x : ℂ) * gI s w x
  have hball : ∀ w ∈ ball w0 c, c < w.re := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have := Complex.abs_re_le_norm (w - w0)
    rw [sub_re] at this
    have := (abs_lt.1 (this.trans_lt hw)).1
    simp only [c] at *; linarith
  have hd : ∀ x : ℝ, ∀ w : ℂ, HasDerivAt (fun w ↦ gI s w x) (F' w x) w := fun x w ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w * x)) (-(x : ℂ)) w :=
      (hasDerivAt_mul_const (x : ℂ)).fun_neg
    have h2 := h1.cexp.mul_const (((x ^ (s - 1) : ℝ) : ℂ))
    exact h2.congr_deriv (by simp only [F', gI]; ring)
  have hF'm : AEStronglyMeasurable (F' w0) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ -(x : ℂ)).aestronglyMeasurable).mul (aesm_gI s w0)
  have hb := integrableOn_rpow_exp (a := s) (by linarith) hc
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w x ↦ gI s w x) (F' := F') (x₀ := w0)
    (bound := fun x ↦ x ^ s * Real.exp (-c * x)) (ball_mem_nhds w0 hc)
    (Eventually.of_forall fun w ↦ aesm_gI s w) (integrable_gI hs hw0) hF'm
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx w hw ↦ by
      have hx0 : 0 < x := hx
      simp only [F']
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le, norm_gI s w hx0]
      have h1 : Real.exp (-w.re * x) ≤ Real.exp (-c * x) :=
        Real.exp_le_exp.2 (by nlinarith [hball w hw])
      calc x * (x ^ (s - 1) * Real.exp (-w.re * x)) = x ^ s * Real.exp (-w.re * x) := by
            rw [← mul_assoc, ← Real.rpow_one_add' hx0.le (by linarith)]; ring_nf
        _ ≤ x ^ s * Real.exp (-c * x) := by gcongr))
    hb (ae_of_all _ fun x w _ ↦ hd x w)
  exact hI.2.differentiableAt

lemma intgI_real {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioi (0 : ℝ), gI s r x = (1 / (r : ℂ)) ^ (s : ℂ) * Real.Gamma s := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr
  have e : ∀ x : ℝ, gI s r x = ((x ^ (s - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) := fun x ↦ by
    rw [gI, ofReal_mul, ofReal_exp]; push_cast; ring
  simp_rw [e]
  rw [integral_complex_ofReal, h, ofReal_mul, ofReal_cpow (by positivity)]
  push_cast; ring

/-- `∫₀^∞ e^{−wx}x^{s−1} dx = w^{−s}Γ(s)` for `Re w > 0`, `s > 0`. -/
lemma intgI {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : 0 < w.re) :
    ∫ x in Ioi (0 : ℝ), gI s w x = (1 / w) ^ (s : ℂ) * Real.Gamma s := by
  set U : Set ℂ := {w | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ (fun w ↦ ∫ x in Ioi (0 : ℝ), gI s w x) U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (differentiableAt_intgI hs hw).differentiableWithinAt)
      hU
  have hG : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 / w) ^ (s : ℂ) * Real.Gamma s) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU
    have hw' : 0 < w.re := hw
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw'; exact lt_irrefl _ hw'
    have hsl : 1 / w ∈ slitPlane := by
      refine Or.inl ?_
      rw [one_div, inv_re]; exact div_pos hw' (normSq_pos.2 hw0)
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / w) w :=
      (differentiableAt_const _).div differentiableAt_id hw0
    have hd2 := hd1.cpow (differentiableAt_const (s : ℂ)) hsl
    exact (hd2.mul_const ((Real.Gamma s : ℝ) : ℂ)).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  refine hF.eqOn_of_preconnected_of_frequently_eq hG (convex_halfSpace_re_gt 0).isPreconnected h1
    ?_ hw
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  refine ⟨((1 + ε / 2 : ℝ) : ℂ), hεV ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  · exact intgI_real hs (by positivity)


/-! ### The Taylor coefficients `𝔟_j` -/

/-- `𝔟_j = 𝔟^{(j)}(0)/j!`. -/
def bj (u : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j (bB u) 0 / j.factorial

lemma rhoB_pos : (0 : ℝ) < rhoB := by norm_num [rhoB]

lemma bj_bound {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ Kb, 0 ≤ Kb ∧ (∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) ∧
      ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j := by
  obtain ⟨ρ', hρ', hd⟩ := exists_bB_diff hu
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

lemma taylor_rem {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {σ : ℂ} (hσ : ‖σ‖ ≤ sig1) (J : ℕ) :
    ‖bB u σ - ∑ j ∈ Finset.range J, bj u j * σ ^ j‖ ≤ 26 * Kb * (‖σ‖ / rhoB) ^ J := by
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


/-! ### The integrals `∫ e^{−σ/τ}σ^{j−1/2}` over `[0, σ₁]` and `[σ₁, ∞)` -/

lemma intgI_tau {τ : ℂ} (hτ : 0 < τ.re) {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), gI s (1 / τ) x = τ ^ (s : ℂ) * Real.Gamma s := by
  rw [intgI hs (inv_re_pos hτ), one_div_one_div]

lemma realGamma_int {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-κ * x) = Real.Gamma s * κ ^ (-s) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hκ
  simp_rw [neg_mul] at *
  rw [h, one_div, Real.inv_rpow hκ.le, Real.rpow_neg hκ.le]; ring

lemma split_gI {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..sig1, gI s w x =
      (∫ x in Ioi (0 : ℝ), gI s w x) - ∫ x in Ioi sig1, gI s w x := by
  have hi := integrable_gI hs hw
  rw [intervalIntegral.integral_of_le sig1_pos.le, ← Ioc_union_Ioi_eq_Ioi sig1_pos.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi sig1_pos.le))]
  ring

lemma norm_tail_gI_le {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : 0 < s) :
    ‖∫ x in Ioi sig1, gI s w x‖ ≤ Real.Gamma s * w.re ^ (-s) := by
  have hb := integrableOn_rpow_exp (a := s - 1) (by linarith) hw
  have h1 : ‖∫ x in Ioi sig1, gI s w x‖ ≤ ∫ x in Ioi sig1, x ^ (s - 1) * Real.exp (-w.re * x) :=
    norm_integral_le_of_norm_le (hb.mono_set (Ioi_subset_Ioi sig1_pos.le))
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
        (norm_gI s w (sig1_pos.trans hx)).le))
  refine h1.trans ?_
  rw [← realGamma_int hs hw]
  exact setIntegral_mono_set hb ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioi_subset_Ioi sig1_pos.le))

/-- `x^a ≤ σ₁^a·e^{a⁺(x − σ₁)/σ₁}` for `x ≥ σ₁` (concavity of the logarithm). -/
lemma rpow_le_exp_lin {a x : ℝ} (hx : sig1 ≤ x) :
    x ^ a ≤ sig1 ^ a * Real.exp (max a 0 * (x - sig1) / sig1) := by
  have h0 := sig1_pos
  have hx0 : 0 < x := h0.trans_le hx
  have e : x ^ a = sig1 ^ a * (x / sig1) ^ a := by
    rw [Real.div_rpow hx0.le h0.le]; field_simp
  rw [e]
  gcongr
  have hy : 1 ≤ x / sig1 := by rw [le_div_iff₀ h0]; linarith
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.2
    have hl := Real.log_le_sub_one_of_pos (show 0 < x / sig1 by linarith)
    have : (x - sig1) / sig1 = x / sig1 - 1 := by field_simp
    rw [mul_div_assoc, this, mul_comm]
    exact mul_le_mul_of_nonneg_left hl ha
  · rw [max_eq_right ha.le, zero_mul, zero_div, Real.exp_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy ha.le

lemma norm_tail_gI_small {w : ℂ} (hw : 0 < w.re) {s : ℝ}
    (hsmall : s - 1 ≤ 0.9 * sig1 * w.re) :
    ‖∫ x in Ioi sig1, gI s w x‖ ≤ 10 * sig1 ^ (s - 1) * Real.exp (-(sig1 * w.re)) / w.re := by
  set κ := w.re
  set a := s - 1
  set b := max a 0 / sig1
  have h0 := sig1_pos
  have hb0 : 0 ≤ b := div_nonneg (le_max_right _ _) h0.le
  have hb9 : b ≤ 0.9 * κ := by
    rw [div_le_iff₀ h0]
    rcases le_or_gt 0 a with ha | ha
    · rw [max_eq_left ha]; linarith
    · rw [max_eq_right ha.le]; positivity
  have hk : 0 < κ - b := by linarith
  set g : ℝ → ℝ := fun x ↦ sig1 ^ a * Real.exp (-(b * sig1)) * Real.exp (-(κ - b) * x)
  have hgi : IntegrableOn g (Ioi sig1) :=
    (exp_neg_integrableOn_Ioi sig1 hk).const_mul _
  have h1 : ‖∫ x in Ioi sig1, gI s w x‖ ≤ ∫ x in Ioi sig1, g x := by
    refine norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx ↦ ?_))
    have hx : sig1 < x := hx
    rw [norm_gI s w (h0.trans hx)]
    have h2 := rpow_le_exp_lin (a := a) hx.le
    calc x ^ a * Real.exp (-κ * x)
        ≤ sig1 ^ a * Real.exp (max a 0 * (x - sig1) / sig1) * Real.exp (-κ * x) := by gcongr
      _ = g x := by
          simp only [g, b]
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  refine h1.trans ?_
  have h3 : ∫ x in Ioi sig1, g x =
      sig1 ^ a * Real.exp (-(b * sig1)) * (Real.exp (-(κ - b) * sig1) / (κ - b)) := by
    simp only [g]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _, neg_div_neg_eq]
  rw [h3]
  have h4 : Real.exp (-(b * sig1)) * Real.exp (-(κ - b) * sig1) = Real.exp (-(sig1 * κ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 / (κ - b) ≤ 10 / κ := by
    rw [div_le_div_iff₀ hk hw]; linarith
  have hsa : 0 ≤ sig1 ^ a := Real.rpow_nonneg h0.le _
  calc sig1 ^ a * Real.exp (-(b * sig1)) * (Real.exp (-(κ - b) * sig1) / (κ - b))
      = sig1 ^ a * Real.exp (-(sig1 * κ)) * (1 / (κ - b)) := by
        rw [← h4]; ring
    _ ≤ sig1 ^ a * Real.exp (-(sig1 * κ)) * (10 / κ) := by gcongr
    _ = 10 * sig1 ^ a * Real.exp (-(sig1 * κ)) / κ := by ring


/-! ### The decomposition of `∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` -/

/-- The main integral of Lemma P242 (b). -/
def mainI (u : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x

/-- `∫_{σ₁}^∞ e^{−σ/τ}σ^{j−1/2} dσ`. -/
def Tj (τ : ℂ) (j : ℕ) : ℂ := ∫ x in Ioi sig1, gI ((j : ℝ) + 1 / 2) (1 / τ) x

/-- `𝔟(σ) − Σ_{j<J} 𝔟_jσ^j`. -/
def RJ (u : ℂ → ℂ) (J : ℕ) (σ : ℂ) : ℂ := bB u σ - ∑ j ∈ Finset.range J, bj u j * σ ^ j

lemma rpow_half_eq {x : ℝ} (hx : 0 < x) (j : ℕ) :
    x ^ ((j : ℝ) + 1 / 2 - 1) = x ^ j * (√x)⁻¹ := by
  rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) + -(1 / 2) by ring, Real.rpow_add hx,
    Real.rpow_natCast, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

lemma gI_eq (τ : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    gI ((j : ℝ) + 1 / 2) (1 / τ) x = cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * (x : ℂ) ^ j := by
  rw [gI, rpow_half_eq hx, ofReal_mul, ofReal_pow,
    show -(1 / τ * (x : ℂ)) = -(x : ℂ) / τ by ring]
  ring

lemma half_pos' (j : ℕ) : (0 : ℝ) < (j : ℝ) + 1 / 2 := by positivity

lemma norm_rem_le {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    (τ : ℂ) (J : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 sig1) :
    ‖cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x‖ ≤
      26 * Kb * rhoB⁻¹ ^ J * (x ^ ((J : ℝ) + 1 / 2 - 1) * Real.exp (-(1 / τ).re * x)) := by
  have hx0 := hx.1
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hr := taylor_rem hu hKb hbj (σ := x) (by rw [hn]; exact hx.2) J
  rw [hn] at hr
  rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), rpow_half_eq hx0, RJ]
  have hs : 0 ≤ (√x)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * ‖bB u x - ∑ j ∈ Finset.range J, bj u j * x ^ j‖
      ≤ Real.exp (-(1 / τ).re * x) * (√x)⁻¹ * (26 * Kb * (x / rhoB) ^ J) := by gcongr
    _ = 26 * Kb * rhoB⁻¹ ^ J * (x ^ J * (√x)⁻¹ * Real.exp (-(1 / τ).re * x)) := by
        rw [div_pow, inv_pow]; ring

lemma continuousOn_rem {u : ℂ → ℂ} (hu : Hyp240 u) (τ : ℂ) (J : ℕ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x)
      (Ioc 0 sig1) := by
  obtain ⟨ρ', hρ', hd⟩ := exists_bB_diff hu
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

lemma integrable_rem {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x)
      (Ioc 0 sig1) := by
  have hb := ((integrableOn_rpow_exp (a := (J : ℝ) + 1 / 2 - 1) (by
    have := half_pos' J; linarith) (inv_re_pos hτ)).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0)).const_mul (26 * Kb * rhoB⁻¹ ^ J)
  exact hb.mono' ((continuousOn_rem hu τ J).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx ↦ by
      have := norm_rem_le hu hKb hbj τ J hx
      simpa [one_div] using this))

lemma norm_int_rem_le {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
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
      (ae_of_all _ fun x hx ↦ norm_rem_le hu hKb hbj τ J hx))).trans ?_
  rw [integral_const_mul, ← realGamma_int (half_pos' J) hκ]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) hK0)
    (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _))
  exact setIntegral_mono_set hbi ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le))
    (Eventually.of_forall (Ioc_subset_Ioi_self : Ioc (0 : ℝ) sig1 ⊆ Ioi 0))


lemma intervalIntegrable_gI {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    IntervalIntegrable (gI ((j : ℝ) + 1 / 2) (1 / τ)) volume 0 sig1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le]
  exact (integrable_gI (half_pos' j) (inv_re_pos hτ)).mono_set Ioc_subset_Ioi_self

/-- `D_J = ∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ − Σ_{j<J} 𝔟_jΓ(j + ½)τ^{j+1/2}`. -/
def DJ (u : ℂ → ℂ) (τ : ℂ) (J : ℕ) : ℂ :=
  mainI u τ - ∑ j ∈ Finset.range J,
    bj u j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))

lemma DJ_eq {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    DJ u τ J = (∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) -
      ∑ j ∈ Finset.range J, bj u j * Tj τ j := by
  have hrem : IntervalIntegrable
      (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * RJ u J x) volume 0 sig1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le sig1_pos.le]
    exact integrable_rem hu hKb hbj hτ J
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

/-- `(2πτ)^{−1/2}τ^{j+1/2} = (2π)^{−1/2}τ^j`. -/
lemma cpow_combine {τ : ℂ} (hτ : τ ≠ 0) (j : ℕ) :
    (2 * π * τ) ^ (-(1 / 2 : ℂ)) * τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * τ ^ j := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have e1 : (2 * π * τ : ℂ) = ((2 * π : ℝ) : ℂ) * τ := by push_cast; ring
  have hne : ((2 * π : ℝ) : ℂ) * τ ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 h2π.ne') hτ
  rw [e1, show ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) = (j : ℂ) + 1 / 2 by push_cast; ring,
    cpow_add _ _ hτ, cpow_natCast, cpow_def_of_ne_zero hne, Complex.log_ofReal_mul h2π hτ,
    cpow_def_of_ne_zero hτ, cpow_def_of_ne_zero (ofReal_ne_zero.2 h2π.ne'), ← ofReal_log h2π.le]
  rw [mul_comm (τ ^ j), ← mul_assoc, ← Complex.exp_add]
  congr 2; ring


lemma DJ_bound {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ}
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖DJ u τ J‖ ≤ 26 * Kb * rhoB⁻¹ ^ J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (1 / τ).re ^ (-((J : ℝ) + 1 / 2))) +
      ∑ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * ‖Tj τ j‖ := by
  rw [DJ_eq hu hKb hbj hτ J]
  refine (norm_sub_le _ _).trans (add_le_add (norm_int_rem_le hu hKb hbj hτ J) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbj j) (norm_nonneg _)

lemma Tj_le1 {τ : ℂ} (hτ : 0 < τ.re) (j : ℕ) :
    ‖Tj τ j‖ ≤ Real.Gamma ((j : ℝ) + 1 / 2) * (1 / τ).re ^ (-((j : ℝ) + 1 / 2)) :=
  norm_tail_gI_le (inv_re_pos hτ) (half_pos' j)

lemma Tj_le2 {τ : ℂ} (hτ : 0 < τ.re) {j : ℕ} (hj : (j : ℝ) - 1 / 2 ≤ 0.9 * sig1 * (1 / τ).re) :
    ‖Tj τ j‖ ≤ 10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * (1 / τ).re)) / (1 / τ).re := by
  have h := norm_tail_gI_small (inv_re_pos hτ) (s := (j : ℝ) + 1 / 2) (by
    rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]; exact hj)
  rwa [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring] at h

/-- `e^{−c/t} ≤ N!·(t/c)^N`. -/
lemma exp_neg_div_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (N : ℕ) :
    Real.exp (-(c / t)) ≤ N.factorial * (t / c) ^ N := by
  have h := Real.pow_div_factorial_le_exp (c / t) (by positivity) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hf] at h
  calc (1 : ℝ) = (c / t) ^ N * (t / c) ^ N := by
        rw [← mul_pow, div_mul_div_comm, mul_comm c t, div_self (by positivity), one_pow]
    _ ≤ (Real.exp (c / t) * N.factorial) * (t / c) ^ N := by gcongr
    _ = _ := by ring

/-- For real `τ = t` and fixed `J`: `D_J = O(t^{J+1/2})`. -/
lemma DJ_small {u : ℂ → ℂ} (hu : Hyp240 u) (J : ℕ) :
    ∃ C t1 : ℝ, 0 < t1 ∧ ∀ t : ℝ, 0 < t → t ≤ t1 → ‖DJ u t J‖ ≤ C * t ^ ((J : ℝ) + 1 / 2) := by
  obtain ⟨Kb, hK0, hKb, hbj⟩ := bj_bound hu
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
  have hb := DJ_bound hu hKb hbj hτ J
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


/-! ### Formula (1) of the proof -/

/-- Formula (1): `g₁ = e^{A₀/τ}[(2π)^{−1/2}e^{τ/8}Σ_{j<J} 𝔟_jΓ(j + ½)τ^j +
(2πτ)^{−1/2}e^{τ/8}(D_J + ε₁)] + ε₂`, with `ε₁`, `ε₂` of Lemma P242 (b). -/
lemma formula1 {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB →
      ∃ ε₁ ε₂ : ℂ,
        ‖ε₁‖ ≤ C * t * Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) ∧
        ‖ε₂‖ ≤ C * (√t)⁻¹ * Real.exp (0.2445 / t) ∧
        ∀ J : ℕ, V189.gc 1 ((t : ℂ) * (1 + σ * I)) =
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
            (((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) * (1 + σ * I) / 8) *
              (∑ j ∈ Finset.range J, bj u j * Real.Gamma ((j : ℝ) + 1 / 2) *
                ((t : ℂ) * (1 + σ * I)) ^ j) +
             (2 * π * ((t : ℂ) * (1 + σ * I))) ^ (-(1 / 2 : ℂ)) *
              cexp ((t : ℂ) * (1 + σ * I) / 8) * (DJ u ((t : ℂ) * (1 + σ * I)) J + ε₁)) + ε₂ := by
  obtain ⟨C, hC⟩ := lemmaP242_b hu hb
  refine ⟨C, fun t σ ht ht1 hσ ↦ ?_⟩
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC t σ ht ht1 hσ
  refine ⟨ε₁, ε₂, h1, h2, fun J ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ0 : τ ≠ 0 := by
    have : 0 < τ.re := by simpa [τ] using ht
    intro h; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hm : (∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x) =
      (∑ j ∈ Finset.range J, bj u j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) + DJ u τ J := by
    rw [DJ, mainI]; ring
  rw [h3, hm]
  have hc : ∀ j : ℕ, (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (bj u j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) * Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        (bj u j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j) := fun j ↦ by
    have := cpow_combine hτ0 j
    linear_combination (cexp (τ / 8) * bj u j * Real.Gamma ((j : ℝ) + 1 / 2)) * this
  have hs : (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (∑ j ∈ Finset.range J, bj u j * (τ ^ ((((j : ℝ) + 1 / 2 : ℝ)) : ℂ) *
        Real.Gamma ((j : ℝ) + 1 / 2))) =
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
        ∑ j ∈ Finset.range J, bj u j * Real.Gamma ((j : ℝ) + 1 / 2) * τ ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hc j
  linear_combination cexp (A0 / τ) * hs


/-! ### Uniqueness of the asymptotic expansion -/

/-- If `Σ_{k<J} d_kt^k = O(t^J)` as `t → 0+`, then `d_k = 0` for `k < J`. -/
lemma poly_zero {d : ℕ → ℂ} {J : ℕ} {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 0 < t → t ≤ δ → ‖∑ k ∈ Finset.range J, d k * (t : ℂ) ^ k‖ ≤ C * t ^ J) :
    ∀ k < J, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  set g : ℝ → ℂ := fun t ↦ ∑ i ∈ Finset.Ico k J, d i * (t : ℂ) ^ (i - k)
  have hsplit : ∀ t : ℝ, ∑ i ∈ Finset.range J, d i * (t : ℂ) ^ i = (t : ℂ) ^ k * g t := by
    intro t
    rw [← Finset.sum_range_add_sum_Ico _ hk.le]
    have h0 : ∑ i ∈ Finset.range k, d i * (t : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi) (by
        linarith [Finset.mem_range.1 hi]), zero_mul]
    rw [h0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : k ≤ i := (Finset.mem_Ico.1 hi).1
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hki]
  have hg : ∀ t : ℝ, 0 < t → t ≤ δ → ‖g t‖ ≤ C * t ^ (J - k) := by
    intro t ht htd
    have h1 := h t ht htd
    rw [hsplit, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le] at h1
    have htk : 0 < t ^ k := pow_pos ht k
    rw [show J = k + (J - k) by omega, pow_add] at h1
    have : t ^ k * ‖g t‖ ≤ t ^ k * (C * t ^ (J - k)) := by linarith
    exact le_of_mul_le_mul_left this htk
  have hg0 : g 0 = d k := by
    simp only [g]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 ⟨le_rfl, hk⟩)]
    · simp
    · intro i hi hne
      have : 0 < i - k := by have := (Finset.mem_Ico.1 hi).1; omega
      simp [zero_pow this.ne']
  have hgc : Continuous g := by simp only [g]; fun_prop
  have hT1 : Tendsto g (𝓝[>] 0) (𝓝 (d k)) := by
    rw [← hg0]; exact hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hT2 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ C * t ^ (J - k)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ C * t ^ (J - k)) (𝓝 0) (𝓝 (C * 0 ^ (J - k))) :=
        (continuous_const.mul (continuous_pow _)).tendsto 0
      rw [zero_pow (by omega), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hg t ht.1 ht.2.le
  exact tendsto_nhds_unique hT1 hT2


/-! ### Part (a): the coefficients -/

/-- `c_i = (2π)^{−1/2}𝔟_iΓ(i + ½)`. -/
def cB (u : ℂ → ℂ) (i : ℕ) : ℂ :=
  ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * bj u i * Real.Gamma ((i : ℝ) + 1 / 2)

/-- `Σ_{i+m=k} c_i/(8^m m!)`, the coefficients of `e^{τ/8}Σ_i c_iτ^i`. -/
def dK (u : ℂ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), cB u i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)

lemma exp_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {N : ℕ} (hN : 0 < N) :
    ‖cexp (x : ℂ) - ∑ m ∈ Finset.range N, (x : ℂ) ^ m / m.factorial‖ ≤ 2 * x ^ N := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hN
  have e : cexp (x : ℂ) - ∑ m ∈ Finset.range N, (x : ℂ) ^ m / m.factorial =
      ((Real.exp x - ∑ m ∈ Finset.range N, x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  refine h.trans ?_
  rw [abs_of_nonneg hx0]
  have hf : (1 : ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : ((N.succ : ℕ) : ℝ) / (N.factorial * N) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  calc x ^ N * (((N.succ : ℕ) : ℝ) / (N.factorial * N)) ≤ x ^ N * 2 := by gcongr
    _ = 2 * x ^ N := by ring

lemma sum_reindex (c : ℕ → ℂ) (x : ℂ) (J : ℕ) :
    ∑ i ∈ Finset.range J, c i * x ^ i *
        ∑ m ∈ Finset.range (J - i), (x / 8) ^ m / m.factorial =
      ∑ k ∈ Finset.range J, (∑ i ∈ Finset.range (k + 1),
        c i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial)) * x ^ k := by
  have h1 : ∀ i ∈ Finset.range J, c i * x ^ i *
      ∑ m ∈ Finset.range (J - i), (x / 8) ^ m / m.factorial =
      ∑ k ∈ Finset.Ico i J, c i * ((1 / 8 : ℂ) ^ (k - i) / (k - i).factorial) * x ^ k := by
    intro i hi
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show i + m - i = m by omega, pow_add, div_pow, one_div, inv_pow]; ring
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm' fun i k ↦ ?_
  simp only [Finset.mem_range, Finset.mem_Ico]
  omega

lemma F_minus_d (u : ℂ → ℂ) (J : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, dK u k * (t : ℂ) ^ k‖ ≤
      (∑ i ∈ Finset.range J, 2 * ‖cB u i‖) * t ^ J := by
  have hr := sum_reindex (cB u) (t : ℂ) J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), cB u i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = dK u k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hiJ : i < J := Finset.mem_range.1 hi
  have e : cexp ((t : ℂ) / 8) * (cB u i * (t : ℂ) ^ i) -
      cB u i * (t : ℂ) ^ i * ∑ m ∈ Finset.range (J - i), ((t : ℂ) / 8) ^ m / m.factorial =
      cB u i * (t : ℂ) ^ i * (cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial) := by
    push_cast; ring
  rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h8 := exp_tail_le (x := t / 8) (by positivity) (by linarith) (N := J - i) (by omega)
  have hp : (t / 8) ^ (J - i) ≤ t ^ (J - i) := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc ‖cB u i‖ * t ^ i * ‖cexp (((t / 8 : ℝ)) : ℂ) -
        ∑ m ∈ Finset.range (J - i), (((t / 8 : ℝ)) : ℂ) ^ m / m.factorial‖
      ≤ ‖cB u i‖ * t ^ i * (2 * t ^ (J - i)) := by gcongr; exact h8.trans (by linarith)
    _ = 2 * ‖cB u i‖ * t ^ J := by
        rw [← Nat.add_sub_cancel' hiJ.le, pow_add, Nat.add_sub_cancel_left]; ring


lemma A0_gt : (0.2445 : ℝ) < A0 := by
  unfold A0; nlinarith [Real.pi_gt_three]

lemma tau_real (t : ℝ) : (t : ℂ) * (1 + ((0 : ℝ) : ℂ) * I) = t := by simp

/-- The expansion of `g₁` at real `τ = t` with the coefficients `dK`, to order `t^J`. -/
lemma key_real {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) (J : ℕ) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖∑ k ∈ Finset.range J, (((√(2 / √5) : ℝ) : ℂ) * V190.aP k - dK u k) * (t : ℂ) ^ k‖ ≤
        M * t ^ J := by
  obtain ⟨C1, hC1⟩ := V190.lemmaP192_b J
  obtain ⟨C2, hC2⟩ := formula1 hu hb
  obtain ⟨CD, t1, ht1, hD⟩ := DJ_small hu J
  set c := A0 - 0.2445
  have hc : 0 < c := by simp only [c]; linarith [A0_gt]
  set sq := ((√(2 / √5) : ℝ) : ℂ)
  set M := (∑ i ∈ Finset.range J, 2 * ‖cB u i‖) +
    Real.exp 1 * (CD + C2 * J.factorial * (1 / sig1) ^ J) +
    C2 * (J + 1).factorial * (1 / c) ^ (J + 1) + ‖sq‖ * C1
  refine ⟨M, min (1 / 2) t1, lt_min (by norm_num) ht1, fun t ht htd ↦ ?_⟩
  have ht12 : t ≤ 1 / 2 := htd.trans (min_le_left _ _)
  have htt1 : t ≤ t1 := htd.trans (min_le_right _ _)
  have ht1' : t ≤ 1 := by linarith
  obtain ⟨ε, hε, h192⟩ := hC1 t 0 ht ht12 (by simp)
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC2 t 0 ht ht12 (by simp [lamB])
  have h3J := h3 J
  rw [tau_real] at h192 h3J h1
  have hτ : 0 < (t : ℂ).re := by simpa using ht
  have hκ : (1 / (t : ℂ)).re = 1 / t := by
    rw [show (1 / (t : ℂ)) = ((1 / t : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  rw [hκ] at h1
  set E := cexp (A0 / (t : ℂ))
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hE' : cexp (π ^ 2 / (20 * (t : ℂ))) = E := by
    simp only [E, A0]; congr 1; push_cast; ring
  rw [hE'] at h192
  set P := (2 * π * (t : ℂ)) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8)
  have hF : ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp ((t : ℂ) / 8) *
      (∑ j ∈ Finset.range J, bj u j * Real.Gamma ((j : ℝ) + 1 / 2) * (t : ℂ) ^ j) =
      cexp ((t : ℂ) / 8) * ∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [cB]; ring
  rw [hF] at h3J
  -- the main identity
  have hid : ∑ k ∈ Finset.range J, (sq * V190.aP k - dK u k) * (t : ℂ) ^ k =
      (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, dK u k * (t : ℂ) ^ k) + P * (DJ u t J + ε₁) + ε₂ * E⁻¹ - sq * ε := by
    have e1 : ∑ k ∈ Finset.range J, (sq * V190.aP k - dK u k) * (t : ℂ) ^ k =
        sq * ∑ k ∈ Finset.range J, V190.aP k * (t : ℂ) ^ k -
          ∑ k ∈ Finset.range J, dK u k * (t : ℂ) ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1]
    have e2 : E * (sq * (∑ k ∈ Finset.range J, V190.aP k * (t : ℂ) ^ k + ε)) =
        E * (cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i) +
          P * (DJ u t J + ε₁)) + ε₂ := by rw [← h192, h3J]
    field_simp
    linear_combination e2
  rw [hid]
  -- the bounds
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hsq1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1' |>.trans le_rfl
  have hst2 : √t * √t = t := Real.mul_self_sqrt ht.le
  have b1 := F_minus_d u J ht ht1'
  have hP : ‖P‖ ≤ Real.exp 1 * (√t)⁻¹ := by
    have := norm_pref_le (σ := 0) ht ht12
    rwa [tau_real] at this
  have hDt : ‖DJ u t J‖ ≤ CD * (t ^ J * √t) := by
    have := hD t ht htt1
    rwa [Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at this
  have he1 : ‖ε₁‖ ≤ C2 * J.factorial * (1 / sig1) ^ J * (t ^ J * √t) := by
    have hx := exp_neg_div_le sig1_pos ht J
    have hC2 : 0 ≤ C2 * t := by
      have := (norm_nonneg ε₁).trans h1
      exact nonneg_of_mul_nonneg_left (by simpa [mul_assoc] using this) (Real.exp_pos _)
    calc ‖ε₁‖ ≤ C2 * t * Real.exp (-(sig1 * (1 / t))) := h1
      _ = C2 * t * Real.exp (-(sig1 / t)) := by rw [mul_one_div]
      _ ≤ C2 * t * (J.factorial * (t / sig1) ^ J) := by gcongr
      _ = C2 * J.factorial * (1 / sig1) ^ J * t ^ J * (√t * √t) := by
          rw [hst2, div_pow, one_div_pow]; ring
      _ = C2 * J.factorial * (1 / sig1) ^ J * (t ^ J * √t) * √t := by ring
      _ ≤ C2 * J.factorial * (1 / sig1) ^ J * (t ^ J * √t) * 1 := by
          have h0 : 0 ≤ C2 * J.factorial * (1 / sig1) ^ J * (t ^ J * √t) := by
            have hC : 0 ≤ C2 := nonneg_of_mul_nonneg_left hC2 ht |>.trans le_rfl
            have : 0 ≤ 1 / sig1 := by unfold sig1; norm_num
            positivity
          exact mul_le_mul_of_nonneg_left hsq1 h0
      _ = _ := by ring
  have bP : ‖P * (DJ u t J + ε₁)‖ ≤
      Real.exp 1 * (CD + C2 * J.factorial * (1 / sig1) ^ J) * t ^ J := by
    rw [norm_mul]
    have hsum : ‖DJ u t J + ε₁‖ ≤ (CD + C2 * J.factorial * (1 / sig1) ^ J) * (t ^ J * √t) := by
      refine (norm_add_le _ _).trans ?_; linarith
    calc ‖P‖ * ‖DJ u t J + ε₁‖
        ≤ Real.exp 1 * (√t)⁻¹ * ((CD + C2 * J.factorial * (1 / sig1) ^ J) * (t ^ J * √t)) :=
          mul_le_mul hP hsum (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (CD + C2 * J.factorial * (1 / sig1) ^ J) * t ^ J := by
          field_simp
  have bE : ‖ε₂ * E⁻¹‖ ≤ C2 * (J + 1).factorial * (1 / c) ^ (J + 1) * t ^ J := by
    rw [norm_mul, norm_inv, Complex.norm_exp]
    have hre : (A0 / (t : ℂ)).re = A0 / t := by
      rw [show (A0 : ℂ) / (t : ℂ) = ((A0 / t : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    rw [hre]
    have hx := exp_neg_div_le hc ht (J + 1)
    have hC2' : 0 ≤ C2 := by
      have := (norm_nonneg ε₂).trans h2
      have h' : 0 ≤ (√t)⁻¹ * Real.exp (0.2445 / t) := by positivity
      by_contra hneg; push Not at hneg
      have : C2 * (√t)⁻¹ * Real.exp (0.2445 / t) < 0 := by
        rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    calc ‖ε₂‖ * (Real.exp (A0 / t))⁻¹
        ≤ C2 * (√t)⁻¹ * Real.exp (0.2445 / t) * (Real.exp (A0 / t))⁻¹ := by gcongr
      _ = C2 * (√t)⁻¹ * Real.exp (-(c / t)) := by
          rw [mul_assoc, ← Real.exp_neg, ← Real.exp_add]; congr 2; simp only [c]; ring
      _ ≤ C2 * (√t)⁻¹ * ((J + 1).factorial * (t / c) ^ (J + 1)) := by gcongr
      _ = C2 * (J + 1).factorial * (1 / c) ^ (J + 1) * t ^ J * ((√t)⁻¹ * t) := by
          rw [div_pow, one_div_pow, pow_succ]; ring
      _ = C2 * (J + 1).factorial * (1 / c) ^ (J + 1) * t ^ J * √t := by
          rw [show (√t)⁻¹ * t = √t by
            rw [inv_mul_eq_iff_eq_mul₀ hst.ne']; exact hst2.symm]
      _ ≤ C2 * (J + 1).factorial * (1 / c) ^ (J + 1) * t ^ J * 1 := by
          refine mul_le_mul_of_nonneg_left hsq1 ?_
          have : 0 ≤ 1 / c := by positivity
          positivity
      _ = _ := by ring
  have bS : ‖sq * ε‖ ≤ ‖sq‖ * C1 * t ^ J := by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hε (norm_nonneg _)
  calc ‖(cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, dK u k * (t : ℂ) ^ k) + P * (DJ u t J + ε₁) + ε₂ * E⁻¹ - sq * ε‖
      ≤ ‖cexp ((t : ℂ) / 8) * (∑ i ∈ Finset.range J, cB u i * (t : ℂ) ^ i) -
        ∑ k ∈ Finset.range J, dK u k * (t : ℂ) ^ k‖ + ‖P * (DJ u t J + ε₁)‖ + ‖ε₂ * E⁻¹‖ +
          ‖sq * ε‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ M * t ^ J := by simp only [M]; nlinarith


lemma coeff_eq {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) (j : ℕ) :
    ((√(2 / √5) : ℝ) : ℂ) * V190.aP j = dK u j := by
  obtain ⟨M, δ, hδ, h⟩ := key_real hu hb (j + 1)
  have := poly_zero (d := fun k ↦ ((√(2 / √5) : ℝ) : ℂ) * V190.aP k - dK u k) hδ h j
    (Nat.lt_succ_self j)
  exact sub_eq_zero.1 this

lemma gamma_half_le (i : ℕ) : Real.Gamma ((i : ℝ) + 1 / 2) ≤ √π * i.factorial := by
  induction i with
  | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Nat.factorial_zero,
      Nat.cast_one, mul_one]
  | succ n ih =>
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := half_pos' n
    rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', Nat.factorial_succ]
    push_cast
    have h1 : (n : ℝ) + 1 / 2 ≤ n + 1 := by linarith
    calc ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) ≤ (n + 1) * (√π * n.factorial) :=
          mul_le_mul h1 ih (Real.Gamma_pos_of_pos hpos).le (by positivity)
      _ = √π * ((n + 1) * n.factorial) := by ring

/-- **Lemma P243 (a)** of v210, from the hypotheses `Hyp240`, `Hyp241b`.

[formalises: v210 Lemma P243 (a)]

Scope: the identity of formal series
`(2/√5)^{1/2}Σ_j a_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_jΓ(j + ½)τ^j` is stated coefficientwise:
`(2/√5)^{1/2}a_j = Σ_{i+m=j} c_i/(8^m m!)` with `c_i = (2π)^{−1/2}𝔟_iΓ(i + ½)` (`cB`). Here
`a_j = aP j` are the coefficients of Lemma P192 (b) of v190 (as formalised there) and `𝔟_j` the
Taylor coefficients at `0` of `𝔟 = bB u` of Lemma P242. And `|a_j| ≤ K·j!·ρ^{−j}` for all `j`,
`ρ = 0.26`. Lemmas P240 and P241 (b) enter through the hypotheses `Hyp240`, `Hyp241b` of
Lemma P242. -/
theorem lemmaP243_a {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    (∀ j : ℕ, ((√(2 / √5) : ℝ) : ℂ) * V190.aP j =
      ∑ i ∈ Finset.range (j + 1), cB u i * ((1 / 8 : ℂ) ^ (j - i) / (j - i).factorial)) ∧
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * rhoB⁻¹ ^ j := by
  refine ⟨fun j ↦ coeff_eq hu hb j, ?_⟩
  obtain ⟨Kb, hK0, hKb, hbj⟩ := bj_bound hu
  set q := √(2 / √5)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  refine ⟨q⁻¹ * (c2 * Kb * √π * Real.exp (rhoB / 8)), fun j ↦ ?_⟩
  have hc : ∀ i : ℕ, ‖cB u i‖ ≤ c2 * Kb * √π * (i.factorial * rhoB⁻¹ ^ i) := fun i ↦ by
    rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.Gamma_pos_of_pos (half_pos' i)).le]
    have h1 := hbj i
    have h2 := gamma_half_le i
    calc c2 * ‖bj u i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
        ≤ c2 * (Kb * rhoB⁻¹ ^ i) * (√π * i.factorial) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
            (Real.Gamma_pos_of_pos (half_pos' i)).le
            (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _)))
      _ = _ := by ring
  have hd : ‖dK u j‖ ≤ c2 * Kb * √π * Real.exp (rhoB / 8) * (j.factorial * rhoB⁻¹ ^ j) := by
    rw [dK]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖cB u i * ((1 / 8 : ℂ) ^ (j - i) /
        (j - i).factorial)‖ ≤ c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ j) *
          ((rhoB / 8) ^ (j - i) / (j - i).factorial) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hn8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
      rw [hn8]
      have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
      have hρ : rhoB⁻¹ ^ i = rhoB⁻¹ ^ j * rhoB ^ (j - i) := by
        have hρ0 := rhoB_pos.ne'
        rw [inv_pow, inv_pow, ← Nat.add_sub_cancel' hij, pow_add, Nat.add_sub_cancel_left]
        field_simp
      have hfp : (0 : ℝ) < (j - i).factorial := by exact_mod_cast Nat.factorial_pos _
      have h0 : 0 ≤ c2 * Kb * √π := by positivity
      calc ‖cB u i‖ * ((1 / 8) ^ (j - i) / (j - i).factorial)
          ≤ c2 * Kb * √π * (i.factorial * rhoB⁻¹ ^ i) *
              ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact hc i
        _ ≤ c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ i) *
            ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact pow_nonneg (inv_nonneg.2 rhoB_pos.le) _
        _ = c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ j) *
            ((rhoB / 8) ^ (j - i) / (j - i).factorial) := by
            rw [hρ]; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range (j + 1), (rhoB / 8) ^ (j - i) / ((j - i).factorial : ℝ) ≤
        Real.exp (rhoB / 8) := by
      rw [Finset.sum_range_reflect (fun m ↦ (rhoB / 8) ^ m / (m.factorial : ℝ)) (j + 1)
        |>.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
          simp only [Nat.add_sub_cancel] ) |>.symm]
      exact Real.sum_le_exp_of_nonneg (by unfold rhoB; norm_num) _
    have h0 : 0 ≤ c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ j) := by
      have := pow_nonneg (inv_nonneg.2 rhoB_pos.le) j
      positivity
    calc c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ j) *
          ∑ i ∈ Finset.range (j + 1), (rhoB / 8) ^ (j - i) / ((j - i).factorial : ℝ)
        ≤ c2 * Kb * √π * (j.factorial * rhoB⁻¹ ^ j) * Real.exp (rhoB / 8) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = _ := by ring
  have he := coeff_eq hu hb j
  have hn : ‖V190.aP j‖ = q⁻¹ * ‖dK u j‖ := by
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, inv_mul_cancel_left₀ hq.ne']
  rw [hn]
  calc q⁻¹ * ‖dK u j‖ ≤ q⁻¹ * (c2 * Kb * √π * Real.exp (rhoB / 8) *
        (j.factorial * rhoB⁻¹ ^ j)) := by gcongr
    _ = _ := by ring


/-! ### Part (b): helpers -/

lemma cB_bound {u : ℂ → ℂ} {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    (i : ℕ) : ‖cB u i‖ ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π *
      (i.factorial * rhoB⁻¹ ^ i) := by
  rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos (half_pos' i)).le]
  calc ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * ‖bj u i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
      ≤ ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * (Kb * rhoB⁻¹ ^ i) * (√π * i.factorial) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbj i) (norm_nonneg _)) (gamma_half_le i)
          (Real.Gamma_pos_of_pos (half_pos' i)).le
          (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _)))
    _ = _ := by ring

lemma sum_refl_le_exp {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    ∑ i ∈ Finset.range J, x ^ (J - i) / ((J - i).factorial : ℝ) ≤ Real.exp x := by
  have h1 : ∑ i ∈ Finset.range J, x ^ (J - i) / ((J - i).factorial : ℝ) ≤
      ∑ i ∈ Finset.range (J + 1), x ^ (J - i) / ((J - i).factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ J))
      fun i _ _ ↦ by positivity
  refine h1.trans ?_
  rw [Finset.sum_range_reflect (fun m ↦ x ^ m / (m.factorial : ℝ)) (J + 1)
    |>.symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp only [Nat.add_sub_cancel]) |>.symm]
  exact Real.sum_le_exp_of_nonneg hx _

lemma fact_le_gamma (J : ℕ) :
    (J.factorial : ℝ) ≤ √((J : ℝ) + 1 / 2) * Real.Gamma ((J : ℝ) + 1 / 2) := by
  have hp : (0 : ℝ) < (J : ℝ) + 1 / 2 := half_pos' J
  have hG : 0 < Real.Gamma ((J : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos hp
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (J : ℝ) + 1 / 2)
    (t := (J : ℝ) + 1 / 2 + 1) hp (by linarith) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * ((J : ℝ) + 1 / 2) + 1 / 2 * ((J : ℝ) + 1 / 2 + 1) = (J : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hp.ne', Real.mul_rpow hp.le hG.le,
    mul_left_comm, ← Real.rpow_add hG, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  exact h

lemma geom26 (J : ℕ) : ∑ j ∈ Finset.range J, (sig1 / rhoB) ^ j ≤ 26 := by
  have h0 : 0 ≤ sig1 / rhoB := div_nonneg sig1_pos.le rhoB_pos.le
  have h1 : sig1 / rhoB < 1 := by unfold sig1 rhoB; norm_num
  calc ∑ j ∈ Finset.range J, (sig1 / rhoB) ^ j ≤ ∑' j : ℕ, (sig1 / rhoB) ^ j :=
        Summable.sum_le_tsum _ (fun j _ ↦ pow_nonneg h0 j) (summable_geometric_of_lt_one h0 h1)
    _ = 26 := by rw [tsum_geometric_of_lt_one h0 h1]; unfold sig1 rhoB; norm_num

/-- `𝔐_J(ϰ) = max{Γ(x + ½)(ρϰ)^{−x} : min(J, 0.9σ₁ϰ) ≤ x ≤ J}`. -/
def MJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (rhoB * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * sig1 * κ)) J)

lemma le_MJ {J : ℕ} {κ : ℝ} (hκ : 0 < κ) {x : ℝ}
    (hx : x ∈ Icc (min (J : ℝ) (0.9 * sig1 * κ)) J) :
    Real.Gamma (x + 1 / 2) * (rhoB * κ) ^ (-x) ≤ MJ J κ := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * sig1 * κ) :=
    le_min (Nat.cast_nonneg J) (by have := sig1_pos; positivity)
  have hc : ContinuousOn (fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (rhoB * κ) ^ (-x))
      (Icc (min (J : ℝ) (0.9 * sig1 * κ)) J) := by
    intro y hy
    have hy0 : 0 < y + 1 / 2 := by linarith [hy.1]
    have hG : ContinuousAt Real.Gamma (y + 1 / 2) :=
      (Real.differentiableAt_Gamma fun m ↦ by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        intro h; linarith).continuousAt
    have h1 : ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + 1 / 2)) y :=
      ContinuousAt.comp (g := Real.Gamma) hG (by fun_prop)
    have h2 : ContinuousAt (fun x : ℝ ↦ (rhoB * κ) ^ (-x)) y :=
      (Real.continuousAt_const_rpow (mul_pos rhoB_pos hκ).ne').comp continuous_neg.continuousAt
    exact (h1.mul h2).continuousWithinAt
  exact le_csSup (isCompact_Icc.bddAbove_image hc) (mem_image_of_mem _ hx)

lemma MJ_J {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (rhoB * κ) ^ (-(J : ℝ)) ≤ MJ J κ :=
  le_MJ hκ ⟨min_le_left _ _, le_rfl⟩

lemma MJ_nonneg {J : ℕ} {κ : ℝ} (hκ : 0 < κ) : 0 ≤ MJ J κ :=
  (mul_nonneg (Real.Gamma_pos_of_pos (half_pos' J)).le
    (Real.rpow_nonneg (mul_pos rhoB_pos hκ).le _)).trans (MJ_J hκ)

lemma rpow_split {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    rhoB⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2)) = (rhoB * κ) ^ (-(j : ℝ)) * κ ^ (-(1 / 2 : ℝ)) := by
  rw [show -((j : ℝ) + 1 / 2) = -(j : ℝ) + -(1 / 2) by ring, Real.rpow_add hκ,
    Real.mul_rpow rhoB_pos.le hκ.le, Real.rpow_neg rhoB_pos.le, Real.rpow_natCast, inv_pow]
  ring

/-- `|D_J| ≤ K_b(26 + J)𝔐_J(ϰ)ϰ^{−1/2} + 260K_bσ₁^{−1/2}e^{−σ₁ϰ}/ϰ`. -/
lemma DJ_bound2 {u : ℂ → ℂ} (hu : Hyp240 u) {Kb : ℝ} (hK0 : 0 ≤ Kb)
    (hKb : ∀ σ ∈ closedBall (0 : ℂ) rhoB, ‖bB u σ‖ ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ : 0 < τ.re) (J : ℕ) :
    ‖DJ u τ J‖ ≤ Kb * (26 + J) * MJ J (1 / τ).re * (1 / τ).re ^ (-(1 / 2 : ℝ)) +
      260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * (1 / τ).re)) / (1 / τ).re := by
  set κ := (1 / τ).re
  have hκ : 0 < κ := inv_re_pos hτ
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have hM := MJ_nonneg (J := J) hκ
  have hb := DJ_bound hu hKb hbj hτ J
  have h1 : 26 * Kb * rhoB⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) ≤
      26 * Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by
    rw [show 26 * Kb * rhoB⁻¹ ^ J * (Real.Gamma ((J : ℝ) + 1 / 2) * κ ^ (-((J : ℝ) + 1 / 2))) =
      26 * Kb * (Real.Gamma ((J : ℝ) + 1 / 2) * (rhoB⁻¹ ^ J * κ ^ (-((J : ℝ) + 1 / 2)))) by ring,
      rpow_split hκ, ← mul_assoc (Real.Gamma _), mul_assoc (26 * Kb) (MJ J κ)]
    gcongr
    exact MJ_J hκ
  set A : ℕ → ℝ := fun j ↦ 10 * Kb * (√sig1)⁻¹ * (sig1 / rhoB) ^ j * Real.exp (-(sig1 * κ)) / κ
  have h2 : ∀ j ∈ Finset.range J, Kb * rhoB⁻¹ ^ j * ‖Tj τ j‖ ≤ A j + Kb * MJ J κ *
      κ ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hjJ : (j : ℝ) < J := by exact_mod_cast Finset.mem_range.1 hj
    have hKj : 0 ≤ Kb * rhoB⁻¹ ^ j := mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 rhoB_pos.le) _)
    have hA : 0 ≤ A j := by
      simp only [A]; have := sig1_pos; have := rhoB_pos; positivity
    have hB : 0 ≤ Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by positivity
    by_cases hc : (j : ℝ) - 1 / 2 ≤ 0.9 * sig1 * κ
    · have h := Tj_le2 hτ hc
      have e : Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * κ)) / κ) =
          A j := by
        simp only [A]
        rw [show (j : ℝ) - 1 / 2 = (j : ℝ) + 1 / 2 - 1 by ring, rpow_half_eq sig1_pos, div_pow,
          inv_pow]
        ring
      calc Kb * rhoB⁻¹ ^ j * ‖Tj τ j‖
          ≤ Kb * rhoB⁻¹ ^ j * (10 * sig1 ^ ((j : ℝ) - 1 / 2) * Real.exp (-(sig1 * κ)) / κ) :=
            mul_le_mul_of_nonneg_left h hKj
        _ ≤ A j + Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by rw [e]; linarith
    · push Not at hc
      have hmem : (j : ℝ) ∈ Icc (min (J : ℝ) (0.9 * sig1 * κ)) J :=
        ⟨(min_le_right _ _).trans (by linarith), hjJ.le⟩
      have hM' := le_MJ hκ hmem
      calc Kb * rhoB⁻¹ ^ j * ‖Tj τ j‖
          ≤ Kb * rhoB⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) * κ ^ (-((j : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (Tj_le1 hτ j) hKj
        _ = Kb * (Real.Gamma ((j : ℝ) + 1 / 2) * (rhoB * κ) ^ (-(j : ℝ))) *
            κ ^ (-(1 / 2 : ℝ)) := by
            rw [show Kb * rhoB⁻¹ ^ j * (Real.Gamma ((j : ℝ) + 1 / 2) *
              κ ^ (-((j : ℝ) + 1 / 2))) = Kb * Real.Gamma ((j : ℝ) + 1 / 2) *
                (rhoB⁻¹ ^ j * κ ^ (-((j : ℝ) + 1 / 2))) by ring, rpow_split hκ]
            ring
        _ ≤ Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ A j + Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) := by linarith
  have h3 : ∑ j ∈ Finset.range J, (A j + Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ))) ≤
      260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ +
        J * (Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs : ∑ j ∈ Finset.range J, A j = 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ *
        ∑ j ∈ Finset.range J, (sig1 / rhoB) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [A]; ring
    have hc0 : 0 ≤ 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ := by positivity
    have := mul_le_mul_of_nonneg_left (geom26 J) hc0
    have e : 10 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ * 26 =
        260 * Kb * (√sig1)⁻¹ * Real.exp (-(sig1 * κ)) / κ := by ring
    rw [hs]; linarith
  calc ‖DJ u τ J‖ ≤ _ := hb
    _ ≤ 26 * Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)) + (260 * Kb * (√sig1)⁻¹ *
        Real.exp (-(sig1 * κ)) / κ + J * (Kb * MJ J κ * κ ^ (-(1 / 2 : ℝ)))) :=
        add_le_add h1 ((Finset.sum_le_sum h2).trans h3)
    _ = _ := by ring


lemma tau_facts {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : |σ| ≤ lamB) :
    0 < (1 / ((t : ℂ) * (1 + σ * I))).re ∧
    ‖(t : ℂ) * (1 + σ * I)‖ * (1 / ((t : ℂ) * (1 + σ * I))).re ≤ 1 ∧
    ‖(t : ℂ) * (1 + σ * I)‖ ≤ 2 ∧
    (√t)⁻¹ * (1 / ((t : ℂ) * (1 + σ * I))).re ^ (-(1 / 2 : ℝ)) ≤ 4 ∧
    (√t)⁻¹ / (1 / ((t : ℂ) * (1 + σ * I))).re ≤ 16 := by
  set a := ‖(1 : ℂ) + σ * I‖
  have ha2 : a ^ 2 = 1 + σ ^ 2 := by
    simp only [a]; rw [Complex.sq_norm, normSq_apply]; simp; ring
  have ha1 : 1 ≤ a := by
    have := Complex.abs_re_le_norm ((1 : ℂ) + σ * I); simpa using this
  have h15 := sq_le_15 hσ
  have ha4 : a ≤ 4 := by nlinarith
  have hn : ‖(t : ℂ) * (1 + σ * I)‖ = t * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hk : (1 / ((t : ℂ) * (1 + σ * I))).re = (t * a ^ 2)⁻¹ := by
    rw [re_inv_tau ht, ha2, one_div]
  have hX : 0 < t * a ^ 2 := by positivity
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst1 : √t ≤ 1 := Real.sqrt_le_one.2 (by linarith) |>.trans le_rfl
  rw [hn, hk]
  refine ⟨inv_pos.2 hX, ?_, by nlinarith, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hX]; nlinarith
  · rw [Real.rpow_neg (inv_nonneg.2 hX.le), Real.inv_rpow hX.le, inv_inv, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul ht.le, Real.sqrt_sq (by linarith), ← mul_assoc, inv_mul_cancel₀ hst.ne',
      one_mul]
    exact ha4
  · rw [div_inv_eq_mul]
    have : (√t)⁻¹ * t = √t := by
      rw [inv_mul_eq_iff_eq_mul₀ hst.ne', Real.mul_self_sqrt ht.le]
    rw [← mul_assoc, this]
    nlinarith

lemma X_bound {u : ℂ → ℂ} {Kb : ℝ} (hK0 : 0 ≤ Kb) (hbj : ∀ j, ‖bj u j‖ ≤ Kb * rhoB⁻¹ ^ j)
    {τ : ℂ} (hτ2 : ‖τ‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) (hτκ : ‖τ‖ * κ ≤ 1) {J : ℕ} (hJ : 1 ≤ J) :
    ‖cexp (τ / 8) * (∑ i ∈ Finset.range J, cB u i * τ ^ i) -
        ∑ k ∈ Finset.range J, dK u k * τ ^ k‖ ≤
      4 * (‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π) * Real.exp (rhoB / 8) * J *
        MJ J κ := by
  set cc := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ * Kb * √π
  have hcc : 0 ≤ cc := by positivity
  have hr := sum_reindex (cB u) τ J
  have hd : ∀ k, ∑ i ∈ Finset.range (k + 1), cB u i * ((1 / 8 : ℂ) ^ (k - i) /
      (k - i).factorial) = dK u k := fun k ↦ rfl
  simp only [hd] at hr
  rw [← hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set T := ‖τ‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hρ0 := rhoB_pos
  have hterm : ∀ i ∈ Finset.range J, ‖cexp (τ / 8) * (cB u i * τ ^ i) -
      cB u i * τ ^ i * ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖ ≤
      2 * cc * (T / rhoB) ^ J * J.factorial * ((rhoB / 8) ^ (J - i) / (J - i).factorial) := by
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
    have hci := cB_bound hK0 hbj (u := u) i
    have hfi : (i.factorial : ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le hiJ.le
    calc ‖cB u i‖ * T ^ i * ‖cexp (τ / 8) -
          ∑ m ∈ Finset.range (J - i), (τ / 8) ^ m / m.factorial‖
        ≤ cc * (i.factorial * rhoB⁻¹ ^ i) * T ^ i * (2 * (T / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
      _ = 2 * cc * (T / rhoB) ^ J * i.factorial * ((rhoB / 8) ^ (J - i) /
            (J - i).factorial) := by
          rw [← Nat.add_sub_cancel' hiJ.le]
          simp only [Nat.add_sub_cancel_left, div_pow, pow_add, inv_pow]
          field_simp
      _ ≤ 2 * cc * (T / rhoB) ^ J * J.factorial * ((rhoB / 8) ^ (J - i) /
            (J - i).factorial) := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hs := sum_refl_le_exp (x := rhoB / 8) (by positivity) J
  have hκ1 : (T / rhoB) ^ J ≤ (rhoB * κ) ^ (-(J : ℝ)) := by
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
  have hM := MJ_J (J := J) hκ
  have hG0 : 0 ≤ Real.Gamma ((J : ℝ) + 1 / 2) := (Real.Gamma_pos_of_pos (half_pos' J)).le
  have hp0 : 0 ≤ (T / rhoB) ^ J := by positivity
  have hf0 : (0 : ℝ) ≤ J.factorial := by positivity
  calc 2 * cc * (T / rhoB) ^ J * J.factorial *
        ∑ i ∈ Finset.range J, (rhoB / 8) ^ (J - i) / ((J - i).factorial : ℝ)
      ≤ 2 * cc * (T / rhoB) ^ J * J.factorial * Real.exp (rhoB / 8) := by gcongr
    _ ≤ 2 * cc * (rhoB * κ) ^ (-(J : ℝ)) * (2 * J * Real.Gamma ((J : ℝ) + 1 / 2)) *
        Real.exp (rhoB / 8) := by gcongr
    _ = 4 * cc * Real.exp (rhoB / 8) * J *
        (Real.Gamma ((J : ℝ) + 1 / 2) * (rhoB * κ) ^ (-(J : ℝ))) := by ring
    _ ≤ 4 * cc * Real.exp (rhoB / 8) * J * MJ J κ := by gcongr


/-- **Lemma P243 (b)** of v210, from the hypotheses `Hyp240`, `Hyp241b`.

[formalises: v210 Lemma P243 (b)]

Scope: for `0 < t ≤ 1/2`, `|σ| ≤ λ = √15`, `τ = t(1 + iσ)`, `ϰ = Re(1/τ)` and every `J ≥ 1`:
`|g₁(τ) − (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j| ≤ C·t^{−1/2}e^{0.2445/t} +
C·e^{A₀ϰ}(e^{−σ₁ϰ} + J·𝔐_J(ϰ))`,
with one constant `C`, `σ₁ = 1/4`, `a_j = aP j` of Lemma P192 (b) of v190, and `𝔐_J(ϰ) = MJ J ϰ` the
supremum (a maximum) of `Γ(x + ½)(ρϰ)^{−x}` over real `x ∈ [min(J, 0.9σ₁ϰ), J]`, `ρ = 0.26`. The
addendum's `t ≤ t₀` is `t ≤ 1/2` here. Lemmas P240 and P241 (b) enter through the hypotheses
`Hyp240`, `Hyp241b` of Lemma P242. -/
theorem lemmaP243_b {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - ((√(2 / √5) : ℝ) : ℂ) *
          cexp (A0 / ((t : ℂ) * (1 + σ * I))) *
          ∑ j ∈ Finset.range J, V190.aP j * ((t : ℂ) * (1 + σ * I)) ^ j‖ ≤
        C * (√t)⁻¹ * Real.exp (0.2445 / t) +
        C * Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) *
          (Real.exp (-(sig1 * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
            J * MJ J (1 / ((t : ℂ) * (1 + σ * I))).re) := by
  obtain ⟨C2, hC2⟩ := formula1 hu hb
  obtain ⟨Kb, hK0, hKb, hbj⟩ := bj_bound hu
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  set CX := 4 * (c2 * Kb * √π) * Real.exp (rhoB / 8)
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
  have hM := MJ_nonneg (J := J) hκ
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
  have hX := X_bound hK0 hbj hτ2 hκ hτκ hJ (u := u)
  have hD := DJ_bound2 hu hK0 hKb hbj hτre J
  have hκh : 0 ≤ κ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hκ.le _
  have he1 : 0 ≤ Real.exp (-(sig1 * κ)) := (Real.exp_pos _).le
  have hPD : ‖P‖ * ‖DJ u τ J‖ ≤ e * (108 * Kb * (J * MJ J κ) + 4160 * Kb * s1 *
      Real.exp (-(sig1 * κ))) := by
    have hb1 : (√t)⁻¹ * ‖DJ u τ J‖ ≤ 108 * Kb * (J * MJ J κ) + 4160 * Kb * s1 *
        Real.exp (-(sig1 * κ)) := by
      have hsi : 0 ≤ (√t)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left hD hsi
      refine this.trans ?_
      have ea : (√t)⁻¹ * (Kb * (26 + J) * MJ J κ * κ ^ (-(1 / 2 : ℝ)) +
          260 * Kb * s1 * Real.exp (-(sig1 * κ)) / κ) =
          Kb * (26 + J) * MJ J κ * ((√t)⁻¹ * κ ^ (-(1 / 2 : ℝ))) +
          260 * Kb * s1 * Real.exp (-(sig1 * κ)) * ((√t)⁻¹ / κ) := by ring
      rw [ea]
      have hA : 0 ≤ Kb * (26 + J) * MJ J κ := by positivity
      have hB : 0 ≤ 260 * Kb * s1 * Real.exp (-(sig1 * κ)) := by positivity
      have i1 := mul_le_mul_of_nonneg_left hq4 hA
      have i2 := mul_le_mul_of_nonneg_left hq16 hB
      have i3 : Kb * (26 + J) * MJ J κ * 4 ≤ 108 * Kb * (J * MJ J κ) := by
        have : (26 + (J : ℝ)) * 4 ≤ 108 * J := by linarith
        have h0 : 0 ≤ Kb * MJ J κ := mul_nonneg hK0 hM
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
        (Real.exp (-(sig1 * κ)) + J * MJ J κ) := by
    have hJM : 0 ≤ (J : ℝ) * MJ J κ := by positivity
    have hX' : ‖X‖ ≤ CX * (J * MJ J κ) := by
      have := hX; simp only [CX] at this ⊢; linarith
    have hc0 : 0 ≤ |C2| := abs_nonneg _
    have he0 : 0 ≤ e := by positivity
    have hk1 : 0 ≤ e * 108 * Kb := by positivity
    have hk2 : 0 ≤ e * 4160 * Kb * s1 := by positivity
    have hL : ‖X‖ + (‖P‖ * ‖DJ u τ J‖ + ‖P‖ * ‖ε₁‖) ≤ CX * (J * MJ J κ) +
        e * (108 * Kb * (J * MJ J κ) + 4160 * Kb * s1 * Real.exp (-(sig1 * κ))) +
        e * |C2| * Real.exp (-(sig1 * κ)) := by linarith
    have hdiff : (|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) *
        (Real.exp (-(sig1 * κ)) + J * MJ J κ) - (CX * (J * MJ J κ) +
        e * (108 * Kb * (J * MJ J κ) + 4160 * Kb * s1 * Real.exp (-(sig1 * κ))) +
        e * |C2| * Real.exp (-(sig1 * κ))) =
        (|C2| + e * 4160 * Kb * s1 + e * |C2|) * (J * MJ J κ) +
          (|C2| + CX + e * 108 * Kb) * Real.exp (-(sig1 * κ)) := by ring
    have hpos : 0 ≤ (|C2| + e * 4160 * Kb * s1 + e * |C2|) * (J * MJ J κ) +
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
          (Real.exp (-(sig1 * κ)) + J * MJ J κ)) + |C2| * (√t)⁻¹ * Real.exp (0.2445 / t) := by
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
            e * |C2|) * (Real.exp (-(sig1 * κ)) + J * MJ J κ)) =
            (|C2| + CX + e * 108 * Kb + e * 4160 * Kb * s1 + e * |C2|) * Real.exp (A0 * κ) *
              (Real.exp (-(sig1 * κ)) + J * MJ J κ) := by ring
        rw [e3]
        linarith

end MockTheta.V210
