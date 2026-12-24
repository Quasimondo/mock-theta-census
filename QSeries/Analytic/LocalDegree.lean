module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# A zero of order `n ≥ 3` makes a function at least `3`-to-`1` nearby

If `f = (z − z₀)ⁿ·g` near `z₀` with `g(z₀) ≠ 0` and `n ≥ 3`, then every neighbourhood of `z₀`
contains three distinct points with the same value of `f` (`exists_three_points_of_order`).
Proof: `f = hⁿ` with `h = (z − z₀)·g^{1/n}`, a local coordinate (`h'(z₀) ≠ 0`); take the
preimages under `h` of `t`, `tζ`, `tζ²`, `ζ = e^{2πi/n}`.
-/

@[expose] public section

open Filter Topology Set Metric Complex
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- **Three points with the same value** near a zero of order `n ≥ 3`. -/
theorem exists_three_points_of_order {f g : ℂ → ℂ} {z₀ : ℂ} {n : ℕ} (hn : 3 ≤ n)
    (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) (hf : f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ n * g z)
    {V : Set ℂ} (hV : V ∈ 𝓝 z₀) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = f b ∧ f a = f c := by
  have hn0 : n ≠ 0 := by omega
  set g₀ := g z₀
  set k : ℂ → ℂ := fun z ↦ g₀ ^ ((n : ℂ)⁻¹) * (g z / g₀) ^ ((n : ℂ)⁻¹)
  have hk : AnalyticAt ℂ k z₀ := by
    refine analyticAt_const.mul ((hg.div analyticAt_const hg0).cpow analyticAt_const ?_)
    simp [g₀, div_self hg0]
  have hk0 : k z₀ ≠ 0 := by
    simp only [k, g₀, div_self hg0, one_cpow, mul_one]
    rw [Ne, cpow_eq_zero_iff]; tauto
  have hkn : ∀ z, k z ^ n = g z := fun z ↦ by
    simp only [k, mul_pow, cpow_nat_inv_pow _ hn0]
    field_simp
  set h : ℂ → ℂ := fun z ↦ (z - z₀) * k z
  have hh : AnalyticAt ℂ h z₀ := (analyticAt_id.sub analyticAt_const).mul hk
  have hd : HasDerivAt h (k z₀) z₀ := by
    have := ((hasDerivAt_id z₀).sub_const z₀).mul hk.differentiableAt.hasDerivAt
    convert this using 1
    · funext z; simp [h]
    · simp
  have hs : HasStrictDerivAt h (k z₀) z₀ := by
    have := hh.hasStrictDerivAt; rwa [hd.deriv] at this
  have hmap : map h (𝓝 z₀) = 𝓝 0 := by
    rw [hs.map_nhds_eq hk0]; simp [h]
  set W : Set ℂ := V ∩ {z | f z = h z ^ n}
  have hW : W ∈ 𝓝 z₀ := inter_mem hV (hf.mono fun z hz ↦ by
    simp only [hz, h, mul_pow, hkn])
  have hhW : h '' W ∈ 𝓝 (0 : ℂ) := by rw [← hmap]; exact image_mem_map hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hhW
  set ζ : ℂ := cexp (2 * π * I / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn0
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := by
    have := hζ.pow_ne_one_of_pos_of_lt one_ne_zero (show 1 < n by omega); rwa [pow_one] at this
  have hζ2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt two_ne_zero (show 2 < n by omega)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hnζ : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
  set t : ℂ := ((ε / 2 : ℝ) : ℂ)
  have ht0 : t ≠ 0 := by
    simp only [t, ne_eq, Complex.ofReal_eq_zero]; exact (half_pos hε).ne'
  have htn : ‖t‖ < ε := by
    simp only [t, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)]
    linarith
  have hmem : ∀ j : ℕ, t * ζ ^ j ∈ ball (0 : ℂ) ε := fun j ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, hnζ, one_pow, mul_one]; exact htn
  obtain ⟨a, ⟨haV, haf⟩, ha⟩ := hball (hmem 0)
  obtain ⟨b, ⟨hbV, hbf⟩, hb⟩ := hball (hmem 1)
  obtain ⟨c, ⟨hcV, hcf⟩, hc⟩ := hball (hmem 2)
  simp only [mem_ofPred_eq] at haf hbf hcf
  refine ⟨a, haV, b, hbV, c, hcV, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; rw [e, hb] at ha
    apply hζ1
    have := mul_left_cancel₀ ht0 (ha.trans (by ring : t * ζ ^ 0 = t * 1))
    simpa using this
  · intro e; rw [e, hc] at ha
    apply hζ2
    exact mul_left_cancel₀ ht0 (ha.trans (by ring : t * ζ ^ 0 = t * 1))
  · intro e; rw [e, hc] at hb
    apply hζ1
    have h1 : (t * ζ) * ζ = (t * ζ) * 1 := by
      calc (t * ζ) * ζ = t * ζ ^ 2 := by ring
        _ = t * ζ ^ 1 := hb
        _ = (t * ζ) * 1 := by ring
    exact mul_left_cancel₀ (mul_ne_zero ht0 hζ0) h1
  · rw [haf, hbf, ha, hb]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 0 n, mul_comm 1 n, pow_mul, pow_mul,
      hζn]; simp
  · rw [haf, hcf, ha, hc]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 0 n, mul_comm 2 n, pow_mul, pow_mul,
      hζn]; simp

end QSeries.Analytic
