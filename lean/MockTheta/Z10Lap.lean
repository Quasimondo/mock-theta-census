module

public import MockTheta.Z10Dec
public import MockTheta.Z10Amp
import Mathlib.Tactic

/-!
# v231 Theorem 241 (a): Laplace's method at the complex saddle

On the horizontal line `Im X = y*` through the saddle `X* = s* + iy* = −log w`, with
`Ψ(v) = V_α(X* + v) − V_α(X*)`, `Re Ψ(v) ≤ −(2/5)v²` for real `|v| ≤ s*/2` (Lemma P302 (c),
`z10_concave`), `Ψ″(0) = −β`, `β = (1 + 2w)/(1 + w)`, and Lemma P188 of v189 (`lemmaP188`) with
`τ = T = m²t` gives

`∫_{(s*−δ)/T}^{(s*+δ)/T} F_z(x + iy*/T) dx = T⁻¹(2πT/β)^{1/2}e^{V_α(X*)/T}(Σ_r z^r𝔞_r(X*) + O(T))`,

`δ = s*/2` (`z10_laplace`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2

lemma z10_hasDerivAt_V (α : ℝ) {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt (z10_V α) (2 * π * I * α + z8_U1 X) X := by
  have h := ((hasDerivAt_id X).const_mul (2 * π * I * (α : ℂ))).fun_add (z10_hasDerivAt_U hX)
  simp only [mul_one, id] at h
  exact h

/-- `Ψ(v) = V_α(X* + v) − V_α(X*)`. -/
def z10_Ψ (α : ℝ) (Xs v : ℂ) : ℂ := z10_V α (Xs + v) - z10_V α Xs

/-- The amplitude `Σ_r z^r 𝔞_r(X* + v)`. -/
def z10_aS (m : ℕ) (ζ z Xs : ℂ) (v : ℂ) : ℂ := ∑ r ∈ range m, z ^ r * z8_a m ζ r (Xs + v)

/-- `F_z((X* + v)/T)e^{−V_α(X* + v)/τ}` with `T = Re τ`. -/
def z10_A (m : ℕ) (ζ z : ℂ) (α : ℝ) (Xs : ℂ) (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (-z10_V α (Xs + v) / τ) * z10_F m ζ (τ.re / (m : ℝ) ^ 2) z α ((Xs + v) / (τ.re : ℂ))

/-- `(r u)^{1/2} = √r·u^{1/2}` for `r > 0`. -/
lemma z10_cpow_half_mul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) :
    ((r : ℂ) * u) ^ (1 / 2 : ℂ) = (√r : ℂ) * u ^ (1 / 2 : ℂ) := by
  have hru : (r : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hu
  rw [cpow_def_of_ne_zero hru, cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, add_mul,
    Complex.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  push_cast; ring_nf

/-- **Laplace's method at the saddle** (Lemma P188 of v189 on the line `Im X = y*`). -/
theorem z10_laplace {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ C T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, 0 < t → (m : ℝ) ^ 2 * t < T₁ → ∃ e : ℂ,
      ‖e‖ ≤ C * ((m : ℝ) ^ 2 * t) ∧
      ∫ x in ((z10_Xs w).re - (z10_Xs w).re / 2) / ((m : ℝ) ^ 2 * t)..((z10_Xs w).re +
          (z10_Xs w).re / 2) / ((m : ℝ) ^ 2 * t),
        z10_F m ζ t z α (x + (((z10_Xs w).im / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I) =
        (((m : ℝ) ^ 2 * t : ℝ) : ℂ)⁻¹ *
          (2 * π * (((m : ℝ) ^ 2 * t : ℝ) : ℂ) / ((1 + 2 * w) / (1 + w))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / (((m : ℝ) ^ 2 * t : ℝ) : ℂ)) *
          (z10_aS m ζ z (z10_Xs w) 0 + e) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨hs0, -, hy3, hcos, -, -⟩ := z10_Xs_facts hα hw hw1
  set Xs := z10_Xs w with hXsd
  set s₀ := Xs.re with hs₀
  set y₀ := Xs.im with hy₀
  set δ := s₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith [Real.pi_pos]
  have hy₀3 : |y₀| ≤ 3 := by linarith [Real.pi_lt_d2]
  obtain ⟨C₁, hC₁⟩ := z10_P300b hodd hζ
  obtain ⟨Ca, hCa⟩ := z10_a_bound hodd hζ
  set T₀ : ℝ := 1 / (|C₁| + 1) with hT₀
  have hT₀0 : 0 < T₀ := by positivity
  set 𝒯 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ T₀} with h𝒯
  set K : ℝ := m * (2 * (|Ca| + 1) * (|C₁| + 1)) with hK
  have hτeq : ∀ τ ∈ 𝒯, τ = ((τ.re : ℝ) : ℂ) := fun τ hτ ↦ Complex.ext (by simp) (by simp [hτ.1])
  -- the open sets
  set S : Set ℂ := {v | Xs + v ∈ z10_St} with hS
  have hSo : IsOpen S := z10_isOpen_St.preimage (continuous_const.add continuous_id)
  have hSv : ∀ v : ℝ, ((v : ℂ)) ∈ S := fun v ↦ by
    change |(Xs + v).im| < π; simpa using hy₀π
  have hS0 : (0 : ℂ) ∈ S := by simpa using hSv 0
  set S' : Set ℂ := {v | 0 < (Xs + v).re} with hS'
  have hS'o : IsOpen S' := isOpen_lt continuous_const (continuous_re.comp
    (continuous_const.add continuous_id))
  have hS'0 : (0 : ℂ) ∈ S' := by change 0 < (Xs + 0).re; simpa using hs0
  have haD : DifferentiableOn ℂ (z10_aS m ζ z Xs) S' := fun v hv ↦ by
    change DifferentiableWithinAt ℂ (fun v ↦ ∑ r ∈ range m, z ^ r * z8_a m ζ r (Xs + v)) S' v
    refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).differentiableWithinAt
    exact ((z8_differentiableAt_a hm hζ1 r hv).comp v
      ((differentiableAt_const _).add differentiableAt_id)).const_mul _
  have hΨd : ∀ v ∈ S, HasDerivAt (z10_Ψ α Xs) (2 * π * I * α + z8_U1 (Xs + v)) v :=
    fun v hv ↦ (HasDerivAt.comp_const_add Xs v (z10_hasDerivAt_V α hv)).sub_const _
  have hVc : ∀ v : ℝ, ContinuousAt (fun v : ℝ ↦ z10_V α (Xs + v)) v := fun v ↦
    ContinuousAt.comp (g := z10_V α) (f := fun v : ℝ ↦ Xs + v)
      (z10_hasDerivAt_V α (hSv v)).differentiableAt.continuousAt (by fun_prop)
  -- hypotheses of Lemma P188
  have hΨc : ContinuousOn (fun v : ℝ ↦ z10_Ψ α Xs v) (Icc (-δ) δ) := fun v _ ↦
    ((hVc v).sub continuousAt_const).continuousWithinAt
  have hac : ContinuousOn (fun v : ℝ ↦ z10_aS m ζ z Xs v) (Icc (-δ) δ) := fun v hv ↦ by
    have hv' : (v : ℂ) ∈ S' := by
      change 0 < (Xs + v).re; simp; linarith [hv.1]
    exact ((haD.differentiableAt (hS'o.mem_nhds hv')).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hΨa : AnalyticAt ℂ (z10_Ψ α Xs) 0 :=
    DifferentiableOn.analyticAt (fun v hv ↦ (hΨd v hv).differentiableAt
      |>.differentiableWithinAt) (hSo.mem_nhds hS0)
  have haa : AnalyticAt ℂ (z10_aS m ζ z Xs) 0 := haD.analyticAt (hS'o.mem_nhds hS'0)
  have hΨ0 : z10_Ψ α Xs 0 = 0 := by simp [z10_Ψ]
  have hΨ1 : deriv (z10_Ψ α Xs) 0 = 0 := by
    rw [(hΨd 0 hS0).deriv, add_zero, hXsd, z10_U1_Xs hα hw hw1]; ring
  have hΨ2 : deriv (deriv (z10_Ψ α Xs)) 0 = -((1 + 2 * w) / (1 + w)) := by
    have hev : deriv (z10_Ψ α Xs) =ᶠ[𝓝 0] fun v ↦ 2 * π * I * α + z8_U1 (Xs + v) := by
      filter_upwards [hSo.mem_nhds hS0] with v hv using (hΨd v hv).deriv
    rw [hev.deriv_eq]
    have hd := (HasDerivAt.comp_const_add Xs 0
      (z10_hasDerivAt_U1 (by
        rw [add_zero]; change |Xs.im| < π; exact hy₀π))).const_add (2 * π * I * α)
    rw [hd.deriv, add_zero, hXsd, z10_U2_Xs hα hw hw1]
  have hT0 : ∀ τ ∈ 𝒯, τ ≠ 0 := fun τ hτ h ↦ by
    have := hτ.2.1; rw [h, zero_re] at this; exact lt_irrefl _ this
  have hc : (z8_U1 ((s₀ : ℂ) + y₀ * I)).re = 0 := by
    rw [← hXs, hXsd, z10_U1_Xs hα hw hw1]; simp
  have hT : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ δ →
      (z10_Ψ α Xs v / τ).re ≤ -(2 / 5) * v ^ 2 / ‖τ‖ := fun τ hτ v hv ↦ by
    rw [hτeq τ hτ, div_ofReal_re, Complex.norm_real, Real.norm_of_nonneg hτ.2.1.le,
      div_le_div_iff_of_pos_right hτ.2.1]
    have hv' := (abs_le.1 hv).1
    have h := z10_concave hy₀π hcos.le hs0.le hc (s := s₀ + v) (by linarith)
    have e : ((s₀ + v : ℝ) : ℂ) + y₀ * I = Xs + v := by rw [hXs]; push_cast; ring
    rw [e, ← hXs] at h
    rw [z10_Ψ, sub_re, z10_V_re, z10_V_re]
    simp only [add_im, ofReal_im, add_zero]
    nlinarith
  have hAc : ∀ τ ∈ 𝒯, ContinuousOn (fun v : ℝ ↦ z10_A m ζ z α Xs v τ) (Icc (-δ) δ) :=
    fun τ hτ v hv ↦ by
      have ht : 0 < τ.re / (m : ℝ) ^ 2 := div_pos hτ.2.1 (by positivity)
      have hmem : (Xs + v) / (τ.re : ℂ) ∈ z8_Om m := by
        change -(1 / (2 * (m : ℝ))) < ((Xs + v) / (τ.re : ℂ)).re
        rw [div_ofReal_re]
        have : 0 ≤ (Xs + v).re / τ.re := div_nonneg (by simp; linarith [hv.1]) hτ.2.1.le
        have : 0 < 1 / (2 * (m : ℝ)) := by positivity
        linarith
      have h2 : ContinuousAt (fun v : ℝ ↦ z10_F m ζ (τ.re / (m : ℝ) ^ 2) z α
          ((Xs + v) / (τ.re : ℂ))) v :=
        ContinuousAt.comp (f := fun v : ℝ ↦ (Xs + v) / (τ.re : ℂ))
          ((z10_differentiableOn_F hm hζ.pow_eq_one ht z α).differentiableAt
          ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt (by fun_prop)
      exact (((hVc v).neg.div_const τ).cexp.mul h2).continuousWithinAt
  have hAK : ∀ τ ∈ 𝒯, ∀ v : ℝ, |v| ≤ δ →
      ‖z10_A m ζ z α Xs v τ - z10_aS m ζ z Xs v‖ ≤ K * ‖τ‖ := fun τ hτ v hv ↦ by
    set T := τ.re with hTd
    have hT0' : 0 < T := hτ.2.1
    set t := T / (m : ℝ) ^ 2 with htd
    have ht : 0 < t := div_pos hT0' (by positivity)
    have htT : t ≤ T := by
      rw [htd, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      nlinarith
    have hτT : (m : ℂ) ^ 2 * (t : ℂ) = τ := by
      rw [hτeq τ hτ, ← hTd, htd]; push_cast; field_simp
    have hTc' : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
    have hX : (m : ℂ) ^ 2 * (t : ℂ) * ((Xs + v) / (T : ℂ)) = Xs + v := by
      rw [htd]; push_cast; field_simp
    rw [abs_le] at hv
    have hXre : 0 ≤ ((m : ℂ) ^ 2 * (t : ℂ) * ((Xs + v) / (T : ℂ))).re := by
      rw [hX]; simp; linarith
    have hXim : |((m : ℂ) ^ 2 * (t : ℂ) * ((Xs + v) / (T : ℂ))).im| ≤ 3 := by
      rw [hX]; simpa using hy₀3
    have hterm : ∀ r ∈ range m, ‖z ^ r * (cexp (-z8_U (Xs + v) / τ) *
        z8_f m ζ t r ((Xs + v) / (T : ℂ)) - z8_a m ζ r (Xs + v))‖ ≤
        2 * (|Ca| + 1) * (|C₁| + 1) * T := fun r hr ↦ by
      obtain ⟨E, hE, hf⟩ := hC₁ t ht r (mem_range.1 hr) _ hXre hXim
      rw [hf, hX, hτT, norm_mul, norm_pow, hz, one_pow, one_mul]
      have h1 : cexp (-z8_U (Xs + v) / τ) * (cexp (z8_U (Xs + v) / τ) *
          z8_a m ζ r (Xs + v) * cexp E) - z8_a m ζ r (Xs + v) =
          z8_a m ζ r (Xs + v) * (cexp E - 1) := by
        have : cexp (-z8_U (Xs + v) / τ) * cexp (z8_U (Xs + v) / τ) = 1 := by
          rw [← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero]
        linear_combination (z8_a m ζ r (Xs + v) * cexp E) * this
      rw [h1, norm_mul]
      have hE1 : ‖E‖ ≤ 1 := by
        refine hE.trans ?_
        have : |C₁| * t ≤ |C₁| * T₀ := by gcongr; exact htT.trans hτ.2.2
        have h2 : |C₁| * T₀ ≤ 1 := by
          rw [hT₀, mul_one_div, div_le_one (by positivity)]; linarith
        nlinarith [le_abs_self C₁, abs_nonneg C₁]
      have h3 := norm_exp_sub_one_le hE1
      have h4 : ‖z8_a m ζ r (Xs + v)‖ ≤ |Ca| + 1 := by
        have := hCa r (mem_range.1 hr) (Xs + v) (by simp; linarith) (by simpa using hy₀3)
        linarith [le_abs_self Ca]
      have h5 : ‖E‖ ≤ (|C₁| + 1) * T := by
        refine hE.trans ?_
        nlinarith [le_abs_self C₁, abs_nonneg C₁]
      calc ‖z8_a m ζ r (Xs + v)‖ * ‖cexp E - 1‖ ≤ (|Ca| + 1) * (2 * ((|C₁| + 1) * T)) := by
            gcongr; exact h3.trans (by linarith)
        _ = _ := by ring
    have hexp : cexp (-z10_V α (Xs + v) / τ) * cexp (2 * π * I * α * ((Xs + v) / (T : ℂ))) =
        cexp (-z8_U (Xs + v) / τ) := by
      rw [← Complex.exp_add, hτeq τ hτ, ← hTd, z10_V]
      congr 1
      field_simp
      ring
    have hsum : z10_A m ζ z α Xs v τ - z10_aS m ζ z Xs v = ∑ r ∈ range m,
        z ^ r * (cexp (-z8_U (Xs + v) / τ) * z8_f m ζ t r ((Xs + v) / (T : ℂ)) -
          z8_a m ζ r (Xs + v)) := by
      rw [z10_A, z10_F, ← hTd, ← htd, ← mul_assoc, hexp, z10_aS, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      ring
    have hn : ‖τ‖ = T := by
      conv_lhs => rw [hτeq τ hτ]
      rw [Complex.norm_real, Real.norm_of_nonneg hT0'.le]
    rw [hsum, hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, hK]; ring
  obtain ⟨C, hC⟩ := lemmaP188 (Ψ := z10_Ψ α Xs) (a := z10_aS m ζ z Xs) (A := z10_A m ζ z α Xs)
    (β := (1 + 2 * w) / (1 + w)) (T := 𝒯) hδ0 (by norm_num : (0 : ℝ) < 2 / 5) hΨc hac hΨa haa
    hΨ0 hΨ1 hΨ2 hT0 hT hAc hAK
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
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0'.ne'
  -- the integrand
  have hpt : ∀ v : ℝ, z10_A m ζ z α Xs v (T : ℂ) * cexp (z10_Ψ α Xs v / (T : ℂ)) =
      cexp (-z10_V α Xs / T) *
        z10_F m ζ t z α (((v / T + s₀ / T : ℝ) : ℂ) + ((y₀ / T : ℝ) : ℂ) * I) := by
    intro v
    have h1 : (T : ℂ).re / (m : ℝ) ^ 2 = t := by
      rw [ofReal_re, hTd]; field_simp
    have h2 : (Xs + v) / ((T : ℂ).re : ℂ) =
        ((v / T + s₀ / T : ℝ) : ℂ) + ((y₀ / T : ℝ) : ℂ) * I := by
      rw [ofReal_re, hXs]; push_cast; field_simp; ring
    rw [z10_A, h1, h2, z10_Ψ, mul_comm, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hint : ∫ v in (-δ)..δ, z10_A m ζ z α Xs v (T : ℂ) * cexp (z10_Ψ α Xs v / (T : ℂ)) =
      cexp (-z10_V α Xs / T) * ((T : ℂ) *
        ∫ x in (s₀ - δ) / T..(s₀ + δ) / T, z10_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div_add
        (f := fun x : ℝ ↦ z10_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)) hT0'.ne',
      Complex.real_smul]
    congr 3 <;> ring
  rw [hint] at hI
  have hE1 : cexp (z10_V α Xs / T) * cexp (-z10_V α Xs / T) = 1 := by
    rw [← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero]
  set J := ∫ x in (s₀ - δ) / T..(s₀ + δ) / T, z10_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)
  calc J = (cexp (z10_V α Xs / T) * cexp (-z10_V α Xs / T)) * ((T : ℂ)⁻¹ * (T : ℂ)) * J := by
        rw [hE1, inv_mul_cancel₀ hTc]; ring
    _ = (T : ℂ)⁻¹ * cexp (z10_V α Xs / T) * (cexp (-z10_V α Xs / T) * ((T : ℂ) * J)) := by ring
    _ = _ := by rw [hI]; ring

end MockTheta.Z10
