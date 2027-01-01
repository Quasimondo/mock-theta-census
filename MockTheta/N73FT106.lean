module

public import MockTheta.N73FT104
public import QSeries.Analytic.PeriodRationalExpansions
import Mathlib.Tactic

/-!
# v98 Theorem 106 (a): complete asymptotic expansions of the two halves at the rationals

Setting of `MockTheta.N73FT104` (Lemma P71 with `s = ½`, `F = n65fF`). With Lemma P77 (i) for
`Ψ` at `0` (inside the double cones, by `n73f_abs_arg_le`), `Ψ` holomorphic on the positive reals,
`F(z + 1) = e(κ)F(z)` and the decay of `F`, the general argument
`QSeries.Analytic.ntexp_rational` gives expansions to all orders of `F` inside every double cone
at every rational point. At `0` the coefficients are those of `Ψ`,
`C_j = ((2πi)^j/j!)·D⁺(−j)` (Lemma P77 (ii)).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → ℝ} {A : ι → ℤ → ℂ}
  {W : Matrix ι ι ℂ} {U : ι → ℂ → ℂ}

/-- Lemma P77 (i) inside the double cones at `0`. -/
lemma n73f_Psi_ntexp (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    (k : ι) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ),
      ‖Φ k z - ∑ j ∈ Finset.range n, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ n := by
  have hδ : 0 < Real.arcsin (1 / √(1 + K ^ 2)) := Real.arcsin_pos.2 (by positivity)
  obtain ⟨M, hM⟩ := n73f_lemmaP77_i hS hd he hδ n
  refine ⟨M, ?_⟩
  have hball : ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ), ‖z‖ ≤ 1 := by
    rw [ofReal_zero]
    exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)) fun z hz ↦ by simpa using hz
  filter_upwards [hball, self_mem_nhdsWithin] with z h1 hz
  have hz0 := ne_zero_of_mem_ntCone hz
  exact hM k z hz0 (n73f_abs_arg_le hK hz0 (by simpa using hz.2)) h1

/-- **v98 Theorem 106 (a)**, and (b) at `x₀ = 0`, for every vector as in Lemma P71 with
`s = ½`. Let `F = n65fF` (positive half above, negative half below the axis), `Ψ = Φ` as in
Lemma P71, and suppose `F(z) = O(e^{−c|Im z|})` for `|Im z| ≥ 1`. Then:

* at every rational `x₀`, for every order `n` and every double cone `|Re z − x₀| ≤ K|Im z|`,
  `Im z ≠ 0`, there is a polynomial `p` with `F_k(z) = p(z − x₀) + O(|z − x₀|ⁿ)` inside the cone,
  so one expansion from above and from below (`NTE`);
* at `x₀ = 0` the coefficients are `C_j = ((2πi)^j/j!)·D⁺(−j)` (`n73fC`, Lemma P77 (ii)):
  `F_k(z) = Σ_{j<n} C_j z^j + O(|z|ⁿ)` inside every double cone.

Scope: as in `n73f_theorem104_a` (setting `n73f_Setting`; the decay of `F` is a hypothesis);
the identification of the coefficients at `x₀ ≠ 0` with the formal series of the `q`-series
(part (b) via Lemma P78) and part (c) are not formalised.
[formalises: v98 Theorem 106 (a and b at 0, for vectors as in Lemma P71, given the decay of F)] -/
theorem n73f_theorem106_a (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| →
      ‖n65fF κ A (1 / 2) k z‖ ≤ C * Real.exp (-(c * |z.im|))) :
    (∀ x₀ : ℚ, NTE (n65fF κ A (1 / 2)) x₀) ∧
    (∀ k (j : ℕ), n73fC κ A k j = (2 * π * I) ^ j / j.factorial * n73fDPlus κ A k (-(j : ℂ))) ∧
    ∀ k (K : ℝ) (n : ℕ), ∃ M : ℝ, ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ),
      ‖n65fF κ A (1 / 2) k z - ∑ j ∈ Finset.range n, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ n := by
  have hrel : ∀ k z, z.im ≠ 0 → n65fF κ A (1 / 2) k z =
      Φ k z + z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z) := fun k z hz ↦ by
    rw [he k z hz]; ring
  have hΨa : ∀ k (x : ℝ), 0 < x → AnalyticAt ℂ (Φ k) x := fun k x hx ↦
    (hd k).analyticAt (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hx))
  have hexp0 : ∀ k (K : ℝ) (n : ℕ), ∃ M : ℝ, ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ),
      ‖Φ k z - ∑ j ∈ Finset.range n, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ n := by
    intro k K n
    rcases lt_or_ge K 0 with hK | hK
    · exact ⟨0, by rw [ntCone_eq_empty hK, nhdsWithin_empty]; exact Filter.eventually_bot⟩
    · exact n73f_Psi_ntexp hS hd he k hK n
  have hΨ0 : ∀ k K, HasPolyExp (Φ k) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ)) 0 := by
    intro k K n
    obtain ⟨M, hM⟩ := hexp0 k K n
    refine ⟨∑ j ∈ Finset.range n, Polynomial.C (n73fC κ A k j) * Polynomial.X ^ j, M, ?_⟩
    filter_upwards [hM] with z hz
    simpa [Polynomial.eval_finsetSum] using hz
  refine ⟨fun x₀ ↦ ntexp_rational (d := fun k ↦ cexp (2 * π * I * κ k))
      (fun k ↦ Complex.exp_ne_zero _) (fun k z _ ↦ n73f_F_add_one _ k z) hS.hW hrel hΨa hΨ0
      hdec x₀, fun k j ↦ ((n73f_lemmaP77_ii hS).2.1 k j).2, fun k K n ↦ ?_⟩
  obtain ⟨M, hM⟩ := hexp0 k K n
  obtain ⟨M', hM'⟩ := ntexp_zero_flat (N := W) hdec k K n
  refine ⟨M + M', ?_⟩
  filter_upwards [hM, hM', self_mem_nhdsWithin] with z h1 h2 hz
  rw [ofReal_zero, sub_zero] at h2
  rw [hrel k z hz.1, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

end MockTheta.N73
