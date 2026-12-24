module

public import QSeries.Analytic.HankelPath
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
# Paths in `ℂ ∖ {0}` with a continuous logarithm

For `g` with a primitive `Φ` of `w ↦ g(e^w)e^w` (`QSeries.Analytic.exists_logPrim`) and a path
`γ : ℝ → ℂ` with a continuous logarithm `ℓ` (`e^{ℓ(s)} = γ(s)`), differentiable off a countable
set: `∫_a^b g(γ)γ' = Φ(ℓ(b)) − Φ(ℓ(a))` (`integral_eq_logPrim_lift_sub_of_countable`). This
extends `integral_slit_eq_logPrim_sub_of_countable` (`ℓ = log γ` in the slit plane) to paths
that cross the negative real axis. Every continuous path in `ℂ ∖ {0}` has a continuous logarithm
(`exists_continuous_log`, from the covering map `exp`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Real Set Filter Topology MeasureTheory
open scoped Interval

variable {g : ℂ → ℂ}

/-- Every continuous path in `ℂ ∖ {0}` has a continuous logarithm. -/
lemma exists_continuous_log {γ : ℝ → ℂ} (hγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ∀ s, cexp (ℓ s) = γ s := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (A := ℝ) ⟨γ, hγ⟩ (a₀ := 0) (e₀ := Complex.log (γ 0)) (exp_log (h0 0)) (fun s ↦ h0 s)
  exact ⟨F, F.continuous, fun s ↦ congrFun hF s⟩

/-- Two logarithms of one number whose imaginary parts differ by less than `2π` are equal. -/
lemma eq_of_exp_eq_of_abs_im_sub_lt {w₁ w₂ : ℂ} (h : cexp w₁ = cexp w₂)
    (him : |w₁.im - w₂.im| < 2 * π) : w₁ = w₂ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hi : w₁.im - w₂.im = k * (2 * π) := by
    rw [hk]; simp
  have hπ : 0 < 2 * π := by positivity
  have hk0 : |(k : ℝ)| < 1 := by
    rw [hi, abs_mul, abs_of_pos hπ] at him
    nlinarith
  have : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk0
    rw [abs_lt] at this
    omega
  rw [hk, this]; simp

/-- Near a point, a continuous logarithm of a path is `ℓ(s₀) + log(γ(s)/γ(s₀))`. -/
lemma eventually_eq_lift_log {γ ℓ : ℝ → ℂ} (hγ : ContinuousAt γ s₀) (hℓ : ContinuousAt ℓ s₀)
    (hexp : ∀ s, cexp (ℓ s) = γ s) :
    ∀ᶠ s in 𝓝 s₀, ℓ s = ℓ s₀ + Complex.log (γ s / γ s₀) := by
  have h0 : γ s₀ ≠ 0 := by rw [← hexp]; exact exp_ne_zero _
  have hq : Tendsto (fun s ↦ γ s / γ s₀) (𝓝 s₀) (𝓝 1) := by
    simpa [div_self h0] using (hγ.div_const (γ s₀)).tendsto
  have hlog : Tendsto (fun s ↦ ℓ s₀ + Complex.log (γ s / γ s₀)) (𝓝 s₀) (𝓝 (ℓ s₀)) := by
    have := (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hq
    simpa using tendsto_const_nhds.add this
  have hd : Tendsto (fun s ↦ ℓ s - (ℓ s₀ + Complex.log (γ s / γ s₀))) (𝓝 s₀) (𝓝 0) := by
    simpa using hℓ.tendsto.sub hlog
  filter_upwards [hd.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 2 * π)),
    hq.eventually (Metric.ball_mem_nhds 1 one_pos)] with s hs hs1
  have hγs : γ s ≠ 0 := by rw [← hexp]; exact exp_ne_zero _
  have hne : γ s / γ s₀ ≠ 0 := div_ne_zero hγs h0
  refine eq_of_exp_eq_of_abs_im_sub_lt ?_ ?_
  · rw [Complex.exp_add, exp_log hne, hexp, hexp]; field_simp
  · rw [dist_zero_right] at hs
    refine lt_of_le_of_lt ?_ hs
    rw [← sub_im]
    exact Complex.abs_im_le_norm _

/-- The derivative of `Φ(ℓ(s))` for a continuous logarithm `ℓ` of a path `γ`:
`(Φ ∘ ℓ)' = g(γ)γ'`. -/
lemma hasDerivAt_logPrim_lift {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w)
    {γ ℓ : ℝ → ℂ} {γ' : ℂ} {s₀ : ℝ} (hγ : HasDerivAt γ γ' s₀) (hℓ : ContinuousAt ℓ s₀)
    (hexp : ∀ s, cexp (ℓ s) = γ s) :
    HasDerivAt (fun s ↦ Φ (ℓ s)) (g (γ s₀) * γ') s₀ := by
  have h0 : γ s₀ ≠ 0 := by rw [← hexp]; exact exp_ne_zero _
  have hev := eventually_eq_lift_log hγ.continuousAt hℓ hexp
  have hq : HasDerivAt (fun s ↦ γ s / γ s₀) (γ' / γ s₀) s₀ := hγ.div_const _
  have h1 : γ s₀ / γ s₀ ∈ slitPlane := by rw [div_self h0]; simp
  have hl := ((hasDerivAt_log h1).comp s₀ hq).const_add (ℓ s₀)
  have h := (hΦ _).comp s₀ hl
  refine (h.congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [hs])).congr_deriv ?_
  simp only [Function.comp, div_self h0, Complex.log_one, add_zero, hexp, inv_one, one_mul]
  field_simp

/-- The integral along a path with a continuous logarithm `ℓ`, differentiable off a countable
set: `∫_a^b g(γ)γ' = Φ(ℓ(b)) − Φ(ℓ(a))`. -/
lemma integral_eq_logPrim_lift_sub_of_countable {Φ : ℂ → ℂ}
    (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w) {γ γ' ℓ : ℝ → ℂ}
    (hℓ : Continuous ℓ) (hexp : ∀ s, cexp (ℓ s) = γ s) {C : Set ℝ} (hC : C.Countable)
    (hd : ∀ s ∉ C, HasDerivAt γ (γ' s) s) {a b : ℝ}
    (hi : IntervalIntegrable (fun s ↦ g (γ s) * γ' s) volume a b) :
    ∫ s in a..b, g (γ s) * γ' s = Φ (ℓ b) - Φ (ℓ a) := by
  refine integral_eq_of_hasDerivAt_off_countable (fun s ↦ Φ (ℓ s)) _ hC
    (fun s _ ↦ ((hΦ _).continuousAt.comp hℓ.continuousAt).continuousWithinAt)
    (fun s hs ↦ hasDerivAt_logPrim_lift hΦ (hd s hs.2) hℓ.continuousAt hexp) hi

end QSeries.Analytic
