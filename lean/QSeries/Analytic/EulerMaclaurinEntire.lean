module

public import QSeries.Analytic.EulerMaclaurinOffset
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

/-!
# Scaled Euler–Maclaurin summation for entire functions with exponential decay

For an entire `f` with `|f(z)| ≤ C·e^{−X}` on the discs `|z − X| ≤ 1`, `X ≥ 0`:

* `norm_iteratedDeriv_le_of_decay`: `|f⁽ᵏ⁾(X)| ≤ k!·C·e^{−X}` (Cauchy's estimate);
* `integrableOn_Ioi_of_decay`, `summable_of_decay`: integrability on `(0, ∞)` and summability of
  `f(h(a + α))`;
* `hasSum_eulerMaclaurin_entire`: for every `K ≥ 1` there is `M_K` (depending only on `K`) such
  that for `α ∈ [0, 1]` and `h > 0`
  `Σ_{a≥0} f(h(a + α)) = h⁻¹∫₀^∞ f − Σ_{k<K} B_{k+1}(α)/(k+1)!·hᵏf⁽ᵏ⁾(0) + ρ`,
  `|ρ| ≤ M_K·C·h^{K−1}` (`tendsto_eulerMaclaurin_sum` for `y ↦ f(hy)`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Finset
open scoped Nat

noncomputable section

namespace QSeries.Analytic

variable {f : ℂ → ℂ} {C : ℝ}

/-- The decay hypothesis: `|f(z)| ≤ C·e^{−X}` for `|z − X| ≤ 1`, `X ≥ 0`. -/
def ExpDecayDisc (f : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ X : ℝ, 0 ≤ X → ∀ z : ℂ, ‖z - X‖ ≤ 1 → ‖f z‖ ≤ C * Real.exp (-X)

lemma ExpDecayDisc.nonneg (h : ExpDecayDisc f C) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h 0 le_rfl 0 (by simp))
  simpa using this

lemma ExpDecayDisc.real (h : ExpDecayDisc f C) {X : ℝ} (hX : 0 ≤ X) :
    ‖f X‖ ≤ C * Real.exp (-X) := h X hX X (by simp)

/-- Cauchy's estimate: `|f⁽ᵏ⁾(X)| ≤ k!·C·e^{−X}`. -/
theorem norm_iteratedDeriv_le_of_decay (hf : Differentiable ℂ f) (h : ExpDecayDisc f C) (k : ℕ)
    {X : ℝ} (hX : 0 ≤ X) : ‖iteratedDeriv k f X‖ ≤ k ! * C * Real.exp (-X) := by
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (X : ℂ)) (R := 1)
    (C := C * Real.exp (-X)) k one_pos hf.diffContOnCl
    (fun z hz ↦ h X hX z (by rw [mem_sphere_iff_norm] at hz; rw [hz]))
  simpa [mul_assoc] using this

/-- Integrability on `(0, ∞)` from a bound `|g(y)| ≤ A·e^{−uy}`, `u > 0`. -/
lemma integrableOn_Ioi_of_bound {g : ℝ → ℂ} (hg : Continuous g) {A u : ℝ} (hu : 0 < u)
    (hb : ∀ y : ℝ, 0 ≤ y → ‖g y‖ ≤ A * Real.exp (-(u * y))) : IntegrableOn g (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hu).const_mul A)
    hg.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
  simpa [neg_mul] using hb y (le_of_lt hy)

lemma integrableOn_Ioi_of_decay (hf : Differentiable ℂ f) (h : ExpDecayDisc f C) :
    IntegrableOn (fun x : ℝ ↦ f x) (Ioi 0) :=
  integrableOn_Ioi_of_bound (hf.continuous.comp continuous_ofReal) one_pos
    fun y hy ↦ by simpa using h.real hy

lemma summable_of_decay (h : ExpDecayDisc f C) {α h₀ : ℝ} (hα : 0 ≤ α) (hh : 0 < h₀) :
    Summable fun a : ℕ ↦ f ((h₀ * (a + α) : ℝ) : ℂ) := by
  have hr : Real.exp (-h₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left C)
    fun a ↦ ?_
  have hy : 0 ≤ h₀ * (a + α) := by positivity
  have hC := h.nonneg
  refine (h.real hy).trans ?_
  rw [← Real.exp_nat_mul]
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

lemma hasDerivAt_scaled_iteratedDeriv (hf : Differentiable ℂ f) (h₀ : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (h₀ : ℂ) ^ k * iteratedDeriv k f ((h₀ * y : ℝ) : ℂ))
      ((h₀ : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) f ((h₀ * y : ℝ) : ℂ)) y := by
  have hc : ContDiff ℂ ⊤ f := hf.contDiff
  have hd : Differentiable ℂ (iteratedDeriv k f) := hc.differentiable_iteratedDeriv k
    (by exact_mod_cast WithTop.coe_lt_top _)
  have h1 : HasDerivAt (fun w : ℂ ↦ (h₀ : ℂ) ^ k * iteratedDeriv k f ((h₀ : ℂ) * w))
      ((h₀ : ℂ) ^ k * (iteratedDeriv (k + 1) f ((h₀ : ℂ) * y) * h₀)) (y : ℂ) := by
    refine HasDerivAt.const_mul _ ?_
    have h2 := (hd ((h₀ : ℂ) * y)).hasDerivAt
    rw [← iteratedDeriv_succ] at h2
    exact h2.comp (y : ℂ) ((hasDerivAt_id _).const_mul _ |>.congr_deriv (by simp))
  have h3 := h1.comp_ofReal
  convert h3 using 1
  · funext y; push_cast; rfl
  · push_cast; ring

/-- **Scaled Euler–Maclaurin for entire functions**: for every `K ≥ 1` there is `M_K` such that for
entire `f` with `|f(z)| ≤ C·e^{−X}` on `|z − X| ≤ 1` (`X ≥ 0`), `α ∈ [0, 1]` and `h > 0`,
`Σ_{a≥0} f(h(a + α)) = h⁻¹∫₀^∞ f − Σ_{k<K} B_{k+1}(α)/(k+1)!·hᵏf⁽ᵏ⁾(0) + ρ` with
`|ρ| ≤ M_K·C·h^{K−1}`. -/
theorem hasSum_eulerMaclaurin_entire {K : ℕ} (hK : 1 ≤ K) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : ℂ → ℂ) (C : ℝ), Differentiable ℂ f → ExpDecayDisc f C → ∀ α ∈ Icc (0 : ℝ) 1,
      ∀ h₀ : ℝ, 0 < h₀ → ∃ ρ : ℂ, ‖ρ‖ ≤ M * C * h₀ ^ (K - 1) ∧
        HasSum (fun a : ℕ ↦ f ((h₀ * (a + α) : ℝ) : ℂ))
          ((h₀ : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) - ∑ k ∈ range K,
            ((bernoulliFun (k + 1) α / (k + 1)! : ℝ) : ℂ) * ((h₀ : ℂ) ^ k * iteratedDeriv k f 0)
            + ρ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := bernoulliFun K) (by fun_prop)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M, hM0, fun f C hf hC α hα h₀ hh ↦ ?_⟩
  have hC0 := hC.nonneg
  set D : ℕ → ℝ → ℂ := fun k y ↦ (h₀ : ℂ) ^ k * iteratedDeriv k f ((h₀ * y : ℝ) : ℂ) with hD
  have hDb : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y →
      ‖D k y‖ ≤ h₀ ^ k * k ! * C * Real.exp (-(h₀ * y)) := by
    intro k y hy
    simp only [hD, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have := norm_iteratedDeriv_le_of_decay hf hC k (X := h₀ * y) (by positivity)
    calc h₀ ^ k * ‖iteratedDeriv k f ((h₀ * y : ℝ) : ℂ)‖ ≤
        h₀ ^ k * (k ! * C * Real.exp (-(h₀ * y))) := by gcongr
      _ = _ := by ring
  have hcontD : ∀ k, Continuous (D k) := fun k ↦
    continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_scaled_iteratedDeriv hf h₀ k y).continuousAt
  have hint : IntegrableOn (D 0) (Ioi 0) :=
    integrableOn_Ioi_of_bound (hcontD 0) hh fun y hy ↦ hDb 0 y hy
  obtain ⟨ρ, hρ, hT⟩ := tendsto_eulerMaclaurin_sum (D := D) hK (a := α) (M := M)
    (A := h₀ ^ K * K ! * C) (u := h₀) (I := ∫ y in Ioi (0 : ℝ), D 0 y) hα hh
    (fun k _ y _ ↦ hasDerivAt_scaled_iteratedDeriv hf h₀ k y) (hcontD K).continuousOn
    (fun v hv ↦ by have := hM v hv; rwa [Real.norm_eq_abs] at this)
    (fun y hy ↦ hDb K y hy)
    (fun k _ ↦ by
      refine squeeze_zero_norm (fun N : ℕ ↦ hDb k N (Nat.cast_nonneg N)) ?_
      have : Tendsto (fun N : ℕ ↦ Real.exp (-(h₀ * N))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hh))
      simpa using this.const_mul (h₀ ^ k * k ! * C))
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_natCast_atTop_atTop)
  refine ⟨ρ, ?_, ?_⟩
  · calc ‖ρ‖ ≤ M / K ! * (h₀ ^ K * K ! * C / h₀) := hρ
      _ = M * C * h₀ ^ (K - 1) := by
          have hKf : (K ! : ℝ) ≠ 0 := by positivity
          obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]
          field_simp
  · have hs := summable_of_decay hC hα.1 hh
    have hI : ∫ y in Ioi (0 : ℝ), D 0 y = (h₀ : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) := by
      simp only [hD, pow_zero, one_mul, iteratedDeriv_zero]
      rw [integral_comp_mul_left_Ioi (fun x : ℝ ↦ f x) 0 hh, mul_zero, Complex.real_smul,
        Complex.ofReal_inv]
    have hlim := hs.hasSum.tendsto_sum_nat
    have heq : (fun N : ℕ ↦ ∑ n ∈ range N, D 0 (n + α)) =
        fun N : ℕ ↦ ∑ n ∈ range N, f ((h₀ * (n + α) : ℝ) : ℂ) := by
      funext N; simp [hD]
    rw [heq] at hT
    have := tendsto_nhds_unique hlim hT
    have key : ∑' n : ℕ, f ((h₀ * (n + α) : ℝ) : ℂ) = (h₀ : ℂ)⁻¹ * (∫ x in Ioi (0 : ℝ), f x) -
        ∑ k ∈ range K, ((bernoulliFun (k + 1) α / (k + 1)! : ℝ) : ℂ) *
          ((h₀ : ℂ) ^ k * iteratedDeriv k f 0) + ρ := by
      rw [this, hI]; simp [hD]
    exact key ▸ hs.hasSum

end QSeries.Analytic
