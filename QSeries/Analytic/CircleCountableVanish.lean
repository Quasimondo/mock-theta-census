module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# A holomorphic function on the complement of a countable set that vanishes on a circle

* `exists_frequently_circle_compl`: for a countable `C ⊆ ℂ` and `R > 0` there is a point `z₀`
  of the circle `|z| = R` outside `C` that is a limit of other points of the circle outside `C`;
* `eqOn_zero_of_circle_compl_countable`: a function holomorphic on `ℂ ∖ C`, `C` countable and
  closed, that vanishes at the points of a circle `|z| = R > 0` outside `C`, vanishes on `ℂ ∖ C`
  (`ℂ ∖ C` is connected, and the identity theorem applies at `z₀`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Filter Topology Set
open scoped Real

/-- The circle `θ ↦ R·e^{iθ}`. -/
def circlePt (R θ : ℝ) : ℂ := (R : ℂ) * cexp (θ * I)

lemma circlePt_eq_iff {R : ℝ} (hR : R ≠ 0) {θ θ₁ : ℝ} :
    circlePt R θ = circlePt R θ₁ ↔ ∃ n : ℤ, θ = θ₁ + 2 * π * n := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  rw [circlePt, circlePt, mul_right_inj' hR', Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg Complex.im h
    simp at this
    linarith
  · rw [h]; push_cast; ring

/-- The points `θ` with `R·e^{iθ} ∈ C` form a countable set if `C` is countable. -/
lemma countable_preimage_circlePt {C : Set ℂ} (hC : C.Countable) {R : ℝ} (hR : R ≠ 0) :
    (circlePt R ⁻¹' C).Countable := by
  have e : circlePt R ⁻¹' C = ⋃ c ∈ C, circlePt R ⁻¹' {c} := by ext; simp
  rw [e]
  refine hC.biUnion fun c _ ↦ ?_
  rcases (circlePt R ⁻¹' {c}).eq_empty_or_nonempty with h | ⟨θ₁, hθ₁⟩
  · rw [h]; exact countable_empty
  refine (countable_range fun k : ℤ ↦ θ₁ + 2 * π * k).mono fun θ hθ ↦ ?_
  simp only [mem_preimage, mem_singleton_iff] at hθ hθ₁
  obtain ⟨n, hn⟩ := (circlePt_eq_iff hR).1 (hθ.trans hθ₁.symm)
  exact ⟨n, hn.symm⟩

lemma norm_circlePt {R : ℝ} (hR : 0 < R) (θ : ℝ) : ‖circlePt R θ‖ = R := by
  rw [circlePt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

/-- On a circle `|z| = R > 0` there is a point `z₀ ∉ C` (`C` countable) that is a limit of other
points of the circle outside `C`. -/
theorem exists_frequently_circle_compl {C : Set ℂ} (hC : C.Countable) {R : ℝ} (hR : 0 < R) :
    ∃ z₀ : ℂ, ‖z₀‖ = R ∧ z₀ ∉ C ∧ ∃ᶠ z in 𝓝[≠] z₀, ‖z‖ = R ∧ z ∉ C := by
  have hS := countable_preimage_circlePt hC hR.ne'
  obtain ⟨θ₀, hθ₀⟩ := (hS.dense_compl ℝ).nonempty
  refine ⟨circlePt R θ₀, norm_circlePt hR θ₀, hθ₀, ?_⟩
  -- frequently near `θ₀` outside the preimage
  have hS' : (circlePt R ⁻¹' C ∪ {θ₀}).Countable := hS.union (countable_singleton θ₀)
  have hfreq : ∃ᶠ θ in 𝓝[≠] θ₀, θ ∈ (circlePt R ⁻¹' C)ᶜ := by
    rw [← mem_closure_ne_iff_frequently_within]
    have hd := hS'.dense_compl ℝ
    have : (circlePt R ⁻¹' C ∪ {θ₀})ᶜ = (circlePt R ⁻¹' C)ᶜ \ {θ₀} := by
      ext; simp [not_or, and_comm]
    rw [← this, hd.closure_eq]; trivial
  -- the circle map is continuous and locally injective
  have hcont : Continuous (circlePt R) := by
    unfold circlePt; fun_prop
  have hT : Tendsto (circlePt R) (𝓝[≠] θ₀) (𝓝[≠] (circlePt R θ₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.continuousAt.mono_left nhdsWithin_le_nhds) ?_
    have hball : Metric.ball θ₀ (2 * π) ∈ 𝓝 θ₀ := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with θ h1 h2
    intro h
    obtain ⟨n, hn⟩ := (circlePt_eq_iff hR.ne').1 h
    rw [Metric.mem_ball, Real.dist_eq, hn, add_sub_cancel_left, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
    have hn0 : n = 0 := by
      by_contra hn0
      have : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_pos]
    rw [hn0, Int.cast_zero, mul_zero, add_zero] at hn
    exact h2 hn
  refine hT.frequently (hfreq.mono fun θ hθ ↦ ⟨norm_circlePt hR θ, hθ⟩)

/-- **Vanishing on a circle.** Let `C ⊆ ℂ` be countable and closed and `f` holomorphic on
`ℂ ∖ C`. If `f(z) = 0` for every `z ∉ C` with `|z| = R` (`R > 0`), then `f = 0` on `ℂ ∖ C`. -/
theorem eqOn_zero_of_circle_compl_countable {C : Set ℂ} (hC : C.Countable) (hCc : IsClosed C)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Cᶜ) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ z : ℂ, z ∉ C → ‖z‖ = R → f z = 0) : EqOn f 0 Cᶜ := by
  obtain ⟨z₀, hz₀R, hz₀C, hfreq⟩ := exists_frequently_circle_compl hC hR
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hconn := (hC.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  exact (hf.analyticOnNhd hCc.isOpen_compl).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconn hz₀C (hfreq.mono fun z hz ↦ h0 z hz.2 hz.1)

end QSeries.Analytic
