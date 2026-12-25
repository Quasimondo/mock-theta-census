module

public import MockTheta.N76BT259g
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): Laplace's method for the blocks of `F(q; q)`

As `MockTheta.Z8.z8_laplace` (v231 Theorem 241 at `z = 1`) with `G` (`n76_p0_G`) in place of
`F(1; ·)`: on `|X − X*| ≤ 1/5`, `X = m²tx`, Lemma P300 (b) gives
`G(x) = e^{U(X)/T}·Σ_r ζ^r e^{−X/m}𝔞_r(X)e^{−rt + E_r}`, and Lemma P188 of v189 gives
`∫_{(X*−1/5)/T}^{(X*+1/5)/T} G = (2π/(Tβ))^{1/2}e^{π²/(60T)}(Σ_r ζ^r e^{−X*/m}𝔞_r(X*) + O(T))`.
-/

@[expose] public section

open Complex Finset Metric Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z2 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- The amplitude `Σ_r ζ^r e^{−(X* + v)/m}𝔞_r(X* + v)`. -/
def n76_p0_aS (m : ℕ) (ζ : ℂ) (v : ℂ) : ℂ :=
  ∑ r ∈ range m, ζ ^ r * cexp (-(((z8_Xs : ℂ) + v) / m)) * z8_a m ζ r (z8_Xs + v)

/-- `G((X* + v)/T)e^{−U(X* + v)/T}` with `T = Re τ`. -/
def n76_p0_A (m : ℕ) (ζ : ℂ) (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (-z8_U (z8_Xs + v) / τ) * n76_p0_G m ζ (τ.re / (m : ℝ) ^ 2) (((z8_Xs + v) / τ.re : ℝ) : ℂ)

/-- Laplace's method at the saddle (Lemma P188). -/
theorem n76_p0_laplace {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, 0 < t → (m : ℝ) ^ 2 * t < T₁ → ∃ e : ℂ,
      ‖e‖ ≤ C * ((m : ℝ) ^ 2 * t) ∧
      ∫ x in ((z8_Xs - 1 / 5) / ((m : ℝ) ^ 2 * t))..((z8_Xs + 1 / 5) / ((m : ℝ) ^ 2 * t)),
        n76_p0_G m ζ t x = ((√(2 * π / ((m : ℝ) ^ 2 * t * z8_beta)) *
          Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) : ℝ) : ℂ) * (n76_p0_aS m ζ 0 + e) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hXs := z8_Xs_bounds
  obtain ⟨C₁, hC₁⟩ := z8_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z8_a_bound hodd hζ
  set T₀ : ℝ := 1 / (|C₁| + 1) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set 𝒯 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ T₀} with h𝒯
  set K : ℝ := m * (2 * (|Ca| + 1) * (|C₁| + 1)) with hK
  have hτeq : ∀ τ ∈ 𝒯, τ = ((τ.re : ℝ) : ℂ) := fun τ hτ ↦ Complex.ext (by simp) (by simp [hτ.1])
  -- the open sets
  set S : Set ℂ := {v | (z8_Xs : ℂ) + v ∈ z8_St} with hS
  have hSo : IsOpen S := z8_isOpen_St.preimage (continuous_const.add continuous_id)
  have hS0 : (0 : ℂ) ∈ S := by
    change (z8_Xs : ℂ) + 0 ∈ z8_St; rw [add_zero]; exact z8_St_ofReal _
  set S' : Set ℂ := {v | 0 < ((z8_Xs : ℂ) + v).re} with hS'
  have hS'o : IsOpen S' := isOpen_lt continuous_const (continuous_re.comp
    (continuous_const.add continuous_id))
  have hS'0 : (0 : ℂ) ∈ S' := by change 0 < ((z8_Xs : ℂ) + 0).re; simp; linarith
  have haD : DifferentiableOn ℂ (n76_p0_aS m ζ) S' := fun v hv ↦ by
    change DifferentiableWithinAt ℂ (fun v ↦ ∑ r ∈ range m, ζ ^ r *
      cexp (-(((z8_Xs : ℂ) + v) / m)) * z8_a m ζ r (z8_Xs + v)) S' v
    refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).differentiableWithinAt
    exact ((differentiableAt_const _).mul (by fun_prop)).mul
      ((z8_differentiableAt_a hm hζ1 r hv).comp v
      ((differentiableAt_const _).add differentiableAt_id))
  -- hypotheses of Lemma P188
  have hΨc : ContinuousOn (fun v : ℝ ↦ z8_Ψ v) (Icc (-(1 / 5)) (1 / 5)) := fun v _ ↦ by
    have h1 : ContinuousAt (fun v : ℝ ↦ z8_U ((z8_Xs : ℂ) + v)) v := by
      have := z8_contAt_U (z8_Xs + v)
      push_cast at this
      exact ContinuousAt.comp (g := z8_U) (f := fun v : ℝ ↦ (z8_Xs : ℂ) + v) this (by fun_prop)
    exact (h1.sub continuousAt_const).continuousWithinAt
  have hac : ContinuousOn (fun v : ℝ ↦ n76_p0_aS m ζ v) (Icc (-(1 / 5)) (1 / 5)) := fun v hv ↦ by
    have hv' : (v : ℂ) ∈ S' := by
      change 0 < ((z8_Xs : ℂ) + v).re; simp; linarith [hv.1]
    exact ((haD.differentiableAt (hS'o.mem_nhds hv')).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hΨa : AnalyticAt ℂ z8_Ψ 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (z8_hasDerivAt_Ψ hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have haa : AnalyticAt ℂ (n76_p0_aS m ζ) 0 := haD.analyticAt (hS'o.mem_nhds hS'0)
  have hΨ0 : z8_Ψ 0 = 0 := by simp [z8_Ψ]
  have hΨ1 : deriv z8_Ψ 0 = 0 := by
    rw [(z8_hasDerivAt_Ψ hS0).deriv, add_zero, z8_U1_Xs]
  have hΨ2 : deriv (deriv z8_Ψ) 0 = -(z8_beta : ℂ) := by
    have hev : deriv z8_Ψ =ᶠ[𝓝 0] fun v ↦ z8_U1 (z8_Xs + v) := by
      filter_upwards [hSo.mem_nhds hS0] with v hv using (z8_hasDerivAt_Ψ hv).deriv
    rw [hev.deriv_eq]
    have hd := HasDerivAt.comp_const_add (z8_Xs : ℂ) 0
      (z8_hasDerivAt_U1 (by rw [add_zero]; exact z8_St_ofReal z8_Xs))
    rw [hd.deriv, add_zero, z8_U2_Xs]
  have hT0 : ∀ τ ∈ 𝒯, τ ≠ 0 := fun τ hτ h ↦ by
    have := hτ.2.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hT : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ 1 / 5 →
      (z8_Ψ v / τ).re ≤ -(1 / 2) * v ^ 2 / ‖τ‖ := fun τ hτ v _ ↦ by
    rw [hτeq τ hτ, div_ofReal_re, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le,
      div_le_div_iff_of_pos_right hτ.2.1]
    have := z8_Ψ_re_le v
    linarith
  have hAc : ∀ τ ∈ 𝒯, ContinuousOn (fun v : ℝ ↦ n76_p0_A m ζ v τ) (Icc (-(1 / 5)) (1 / 5)) :=
    fun τ hτ v hv ↦ by
      have ht : 0 < τ.re / (m : ℝ) ^ 2 := div_pos hτ.2.1 (by positivity)
      have h1 : ContinuousAt (fun v : ℝ ↦ z8_U ((z8_Xs : ℂ) + v)) v := by
        have := z8_contAt_U (z8_Xs + v)
        push_cast at this
        exact ContinuousAt.comp (g := z8_U) (f := fun v : ℝ ↦ (z8_Xs : ℂ) + v) this
          (by fun_prop)
      have hmem : ((((z8_Xs + v) / τ.re : ℝ)) : ℂ) ∈ z8_Om m := by
        change -(1 / (2 * (m : ℝ))) < ((((z8_Xs + v) / τ.re : ℝ)) : ℂ).re
        rw [ofReal_re]
        have : 0 ≤ (z8_Xs + v) / τ.re := div_nonneg (by linarith [hv.1]) hτ.2.1.le
        have : 0 < 1 / (2 * (m : ℝ)) := by positivity
        linarith
      have h2 : ContinuousAt (fun v : ℝ ↦ n76_p0_G m ζ (τ.re / (m : ℝ) ^ 2)
          ((((z8_Xs + v) / τ.re : ℝ)) : ℂ)) v :=
        ContinuousAt.comp (f := fun v : ℝ ↦ ((((z8_Xs + v) / τ.re : ℝ)) : ℂ))
          ((n76_p0_diff hm hζ.pow_eq_one _ ht).differentiableAt
          ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt (by fun_prop)
      exact ((h1.neg.div_const τ).cexp.mul h2).continuousWithinAt
  have hAK : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ 1 / 5 →
      ‖n76_p0_A m ζ v τ - n76_p0_aS m ζ v‖ ≤ K * ‖τ‖ := fun τ hτ v hv ↦ by
    set T := τ.re with hTd
    have hT0' : 0 < T := hτ.2.1
    set t := T / (m : ℝ) ^ 2 with htd
    have ht : 0 < t := div_pos hT0' (by positivity)
    have htT : t ≤ T := by
      rw [htd, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      nlinarith
    have hτT : (m : ℂ) ^ 2 * (t : ℂ) = τ := by
      rw [hτeq τ hτ, htd]; push_cast; field_simp; rfl
    have hTc' : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
    have hX : (m : ℂ) ^ 2 * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ) = (z8_Xs : ℂ) + v := by
      rw [htd]; push_cast; field_simp
    rw [abs_le] at hv
    have hXre : 0 ≤ ((m : ℂ) ^ 2 * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ)).re := by
      rw [hX]; simp; linarith
    have hXim : |((m : ℂ) ^ 2 * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ)).im| ≤ 1 := by
      rw [hX]; simp
    have hmx : (m : ℂ) * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ) = ((z8_Xs : ℂ) + v) / m := by
      rw [htd]; push_cast; field_simp
    have hY : ‖cexp (-(((z8_Xs : ℂ) + v) / m))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have : (-(((z8_Xs : ℂ) + v) / (m : ℂ))).re = -((z8_Xs + v) / m) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, neg_re, div_ofReal_re]; simp
      rw [this]
      have : 0 ≤ (z8_Xs + v) / m := div_nonneg (by linarith) hm'.le
      linarith
    have hrt : ∀ r ∈ range m, (r : ℝ) * t ≤ T := fun r hr ↦ by
      have h1 : (r : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hr).le
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      have : (m : ℝ) ^ 2 * t = T := by rw [htd]; field_simp
      nlinarith
    have hterm : ∀ r ∈ range m, ‖cexp (-z8_U (z8_Xs + v) / τ) *
        cexp (-((m : ℂ) * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ))) *
        ((ζ * cexp (-(t : ℂ))) ^ r * z8_f m ζ t r ((((z8_Xs + v) / T : ℝ)) : ℂ)) -
        ζ ^ r * cexp (-(((z8_Xs : ℂ) + v) / m)) * z8_a m ζ r (z8_Xs + v)‖ ≤
        2 * (|Ca| + 1) * (|C₁| + 1) * T := fun r hr ↦ by
      obtain ⟨E, hE, hf⟩ := hC₁ t ht r (mem_range.1 hr) _ hXre hXim
      have hqr : (ζ * cexp (-(t : ℂ))) ^ r = ζ ^ r * cexp (-((r : ℂ) * t)) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
      rw [hf, hX, hτT, hmx, hqr]
      set Y := cexp (-(((z8_Xs : ℂ) + v) / m))
      set a := z8_a m ζ r (z8_Xs + v)
      have h1 : cexp (-z8_U (z8_Xs + v) / τ) * Y * (ζ ^ r * cexp (-((r : ℂ) * t)) *
          (cexp (z8_U (z8_Xs + v) / τ) * a * cexp E)) - ζ ^ r * Y * a =
          ζ ^ r * Y * a * (cexp (-((r : ℂ) * t) + E) - 1) := by
        have : cexp (-z8_U (z8_Xs + v) / τ) * cexp (z8_U (z8_Xs + v) / τ) = 1 := by
          rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
        rw [Complex.exp_add]
        linear_combination (ζ ^ r * Y * a * cexp (-((r : ℂ) * t)) * cexp E) * this
      rw [h1, norm_mul, norm_mul, norm_mul, norm_pow, hζ1, one_pow, one_mul]
      have hz : ‖-((r : ℂ) * t) + E‖ ≤ (|C₁| + 1) * T := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, show (r : ℂ) * t = (((r : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have := hrt r hr
        nlinarith [le_abs_self C₁, abs_nonneg C₁]
      have hz1 : ‖-((r : ℂ) * t) + E‖ ≤ 1 := by
        refine hz.trans ?_
        have : (|C₁| + 1) * T ≤ (|C₁| + 1) * T₀ := by gcongr; exact hτ.2.2
        have h2 : (|C₁| + 1) * T₀ = 1 := by rw [hT₀]; field_simp
        linarith
      have h3 := norm_exp_sub_one_le hz1
      have h4 : ‖a‖ ≤ |Ca| + 1 := by
        have := hCa r (mem_range.1 hr) ((z8_Xs : ℂ) + v) (by simp; linarith) (by simp)
        linarith [le_abs_self Ca]
      calc ‖Y‖ * ‖a‖ * ‖cexp (-((r : ℂ) * t) + E) - 1‖ ≤
            1 * (|Ca| + 1) * (2 * ((|C₁| + 1) * T)) := by
            gcongr; exact h3.trans (by linarith)
        _ = _ := by ring
    have hsum : n76_p0_A m ζ v τ - n76_p0_aS m ζ v = ∑ r ∈ range m,
        (cexp (-z8_U (z8_Xs + v) / τ) *
        cexp (-((m : ℂ) * (t : ℂ) * ((((z8_Xs + v) / T : ℝ)) : ℂ))) *
        ((ζ * cexp (-(t : ℂ))) ^ r * z8_f m ζ t r ((((z8_Xs + v) / T : ℝ)) : ℂ)) -
        ζ ^ r * cexp (-(((z8_Xs : ℂ) + v) / m)) * z8_a m ζ r (z8_Xs + v)) := by
      change cexp (-z8_U (z8_Xs + v) / τ) * n76_p0_G m ζ t ((((z8_Xs + v) / T : ℝ)) : ℂ) -
        n76_p0_aS m ζ v = _
      rw [n76_p0_G, n76_p0_aS, mul_sum, mul_sum, sum_sub_distrib]
      refine congrArg₂ _ (sum_congr rfl fun r _ ↦ by ring) rfl
    have hn : ‖τ‖ = T := by
      conv_lhs => rw [hτeq τ hτ]
      rw [Complex.norm_real, Real.norm_of_nonneg hT0'.le]
    rw [hsum, hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, hK]; ring
  obtain ⟨C, hC⟩ := lemmaP188 (Ψ := z8_Ψ) (a := n76_p0_aS m ζ) (A := n76_p0_A m ζ)
    (β := (z8_beta : ℂ)) (T := 𝒯) (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (0 : ℝ) < 1 / 2)
    hΨc hac hΨa haa hΨ0 hΨ1 (by rw [hΨ2]) hT0 hT hAc hAK
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hCε⟩ := hC
  refine ⟨C, min ε T₀, lt_min hε hT₀0, fun t ht htT ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0' : 0 < T := by positivity
  have hτ : ((T : ℝ) : ℂ) ∈ 𝒯 := ⟨by simp, by simpa using hT0', by
    simpa using (htT.trans_le (min_le_right _ _)).le⟩
  have hdist : dist ((T : ℝ) : ℂ) 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hT0'.le]
    exact htT.trans_le (min_le_left _ _)
  obtain ⟨-, e, he, hI⟩ := hCε hdist hτ
  refine ⟨e, by simpa [Real.norm_of_nonneg hT0'.le] using he, ?_⟩
  -- the integrand
  have hpt : ∀ v : ℝ, n76_p0_A m ζ v (T : ℂ) * cexp (z8_Ψ v / (T : ℂ)) =
      ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * n76_p0_G m ζ t ((v / T + z8_Xs / T : ℝ) : ℂ) := by
    intro v
    have h1 : (T : ℂ).re / (m : ℝ) ^ 2 = t := by
      rw [ofReal_re, hTd]; field_simp
    have h2 : (z8_Xs + v) / (T : ℂ).re = v / T + z8_Xs / T := by rw [ofReal_re]; ring
    rw [n76_p0_A, h1, h2, z8_Ψ, z8_U_Xs, mul_comm, ← mul_assoc, ← Complex.exp_add]
    congr 1
    rw [ofReal_exp]; congr 1; push_cast; ring
  have hint : ∫ v in (-(1 / 5) : ℝ)..(1 / 5), n76_p0_A m ζ v (T : ℂ) * cexp (z8_Ψ v / (T : ℂ)) =
      ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * ((T : ℂ) *
        ∫ x in ((z8_Xs - 1 / 5) / T)..((z8_Xs + 1 / 5) / T), n76_p0_G m ζ t x) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add (f := fun x : ℝ ↦ n76_p0_G m ζ t x) hT0'.ne',
      Complex.real_smul]
    congr 3 <;> ring
  rw [hint] at hI
  have hsq : (2 * π * ((T : ℝ) : ℂ) / (z8_beta : ℂ)) ^ (1 / 2 : ℂ) =
      ((T * √(2 * π / (T * z8_beta)) : ℝ) : ℂ) := by
    have hb := z8_beta_pos
    have e1 : 2 * π * ((T : ℝ) : ℂ) / (z8_beta : ℂ) = ((2 * π * T / z8_beta : ℝ) : ℂ) := by
      push_cast; rfl
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show 2 * π * T / z8_beta = T ^ 2 * (2 * π / (T * z8_beta)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT0'.le]
  rw [hsq] at hI
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
  have hEc : ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have hEE : ((Real.exp (π ^ 2 / 60 / T)) : ℂ) * ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
  clear_value T
  set I := ∫ x in ((z8_Xs - 1 / 5) / T)..((z8_Xs + 1 / 5) / T), n76_p0_G m ζ t x
  calc I = (((Real.exp (π ^ 2 / 60 / T)) : ℂ) * ((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ)) *
        ((T : ℂ)⁻¹ * (T : ℂ)) * I := by rw [hEE, inv_mul_cancel₀ hTc]; ring
    _ = ((Real.exp (π ^ 2 / 60 / T)) : ℂ) * (T : ℂ)⁻¹ *
        (((Real.exp (-(π ^ 2 / 60 / T)) : ℝ) : ℂ) * ((T : ℂ) * I)) := by ring
    _ = _ := by
        rw [hI, ofReal_mul, ofReal_mul]
        have h1 : (T : ℂ)⁻¹ * (T : ℂ) = 1 := inv_mul_cancel₀ hTc
        linear_combination ((Real.exp (π ^ 2 / 60 / T) : ℂ) * ((√(2 * π / (T * z8_beta)) : ℝ) : ℂ)
          * (n76_p0_aS m ζ 0 + e)) * h1

end MockTheta.N76
