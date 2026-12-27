module

public import MockTheta.N77U2C150a
public import MockTheta.N77U2T325w
import Mathlib.Tactic

/-!
# v282 Corollary 150: `𝓑(e^{2πia}; q)` has no expansion at the cusp `0`

For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not of the form
`e^{2πiατ}τ^{−k}Σ_j A_j e^{2πiμ_j(−1/τ)}` (`n77_u2_SExp`): such expansions have the same slope
`lim (2πr/sin ε)·log|g(re^{iε})|` on every ray, while by Theorem 325 the slope of `𝓑` is
`Vol·cot ε + R_g`, strictly decreasing on `[10°, 17°]` (`a ≥ ½`) or on `[163°, 170°]`
(`a ≤ ½`, with `1 − a`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N46 MockTheta.N53 MockTheta.V189 QSeries.Modular

/-- `r_g(a, ε)/sin ε = Vol(a) cot ε + R_g(a)` is strictly larger at `10°` than at `17°`. -/
lemma n77_u2_slope_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    n77_p9_rg a (17 * π / 180) / Real.sin (17 * π / 180) <
      n77_p9_rg a (π / 18) / Real.sin (π / 18) := by
  have hpi := Real.pi_pos
  have hV := n53_vv_Vol_pos ha0 ha1
  have hs1 : 0 < Real.sin (π / 18) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hs2 : 0 < Real.sin (17 * π / 180) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : Real.cos (17 * π / 180) < Real.cos (π / 18) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hsn : Real.sin (π / 18) < Real.sin (17 * π / 180) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc2 : 0 < Real.cos (17 * π / 180) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold n77_p9_rg
  rw [div_lt_div_iff₀ hs2 hs1]
  nlinarith [mul_lt_mul hc hsn.le hs1 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).le,
    mul_pos hV hs1, mul_pos hV hs2, mul_lt_mul_of_pos_left hsn hc2]

/-- The slope along a ray from the growth exponent. -/
lemma n77_u2_slope_of_lim {G : ℝ → ℝ} {L θ : ℝ} (hs : 0 < Real.sin θ)
    (h : Tendsto (fun r ↦ 2 * π * r * G r) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r ↦ 2 * π * r / Real.sin θ * G r) (𝓝[>] 0) (𝓝 (L / Real.sin θ)) := by
  have := h.div_const (Real.sin θ)
  refine this.congr fun r ↦ ?_
  field_simp

/-- **Corollary 150 (1) and (2), analytic form.** For every `a ∈ (0, 1)`,
`τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` has no expansion `n77_u2_SExp`. -/
theorem n77_u2_BB_not_SExp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ n77_u2_SExp fun τ ↦ n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) := by
  intro h
  obtain ⟨L, hL⟩ := n77_u2_SExp_lim h
  have hpi := Real.pi_pos
  have hε1 : π / 18 ≤ π / 18 ∧ π / 18 ≤ 17 * π / 180 := ⟨le_rfl, by linarith⟩
  have hε2 : π / 18 ≤ 17 * π / 180 ∧ 17 * π / 180 ≤ 17 * π / 180 := ⟨by linarith, le_rfl⟩
  rcases le_or_gt (1 / 2) a with hha | hha
  · have hlim : ∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
        L = n77_p9_rg a ε / Real.sin ε := by
      intro ε h0 h1
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h0
      have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      have hg := ((n77_u2_theorem325_2).1 a ε hha ha1 h0 h1)
      have hpos : 0 < n77_p9_rg a ε := lt_of_lt_of_le hg.2 hg.1
      have h325 := ((n77_u2_theorem325_1 ha0 ha1 h0 (by linarith)).1 hpos).2
      exact tendsto_nhds_unique (hL ε hε0 (by linarith)) (n77_u2_slope_of_lim hs h325)
    have := n77_u2_slope_lt ha0 ha1
    rw [← hlim _ hε1.1 hε1.2, ← hlim _ hε2.1 hε2.2] at this
    exact lt_irrefl _ this
  · have hb0 : 0 < 1 - a := by linarith
    have hb1 : 1 - a < 1 := by linarith
    have hlim : ∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
        L = n77_p9_rg (1 - a) ε / Real.sin ε := by
      intro ε h0 h1
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h0
      have hs : 0 < Real.sin (π - ε) := by
        rw [Real.sin_pi_sub]; exact Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      have hpos : 0 < n77_p9_rg (1 - a) ε :=
        (n77_u2_theorem325_2).2 a ε ha0 hha.le h0 h1
      have h325 := ((n77_u2_theorem325_1 ha0 ha1 h0 (by linarith)).2.2.2.1 hpos).2
      have := tendsto_nhds_unique (hL (π - ε) (by linarith) (by linarith))
        (n77_u2_slope_of_lim hs h325)
      rwa [Real.sin_pi_sub] at this
    have := n77_u2_slope_lt hb0 hb1
    rw [← hlim _ hε1.1 hε1.2, ← hlim _ hε2.1 hε2.2] at this
    exact lt_irrefl _ this

/-- `𝓑(−1; q) = ψ₁*(q) − ½f₁*(q)` with `ψ₁* = F(−1; q)`, `f₁* = f(−q; q)`. -/
lemma n77_u2_BB_neg_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u1_BB (-1) q = n21_F q (-1) - 1 / 2 * n77_u1_f (-q) q := by
  rw [n77_u1_BB_eq hq0 hq (by norm_num), div_neg, div_one]
  ring

lemma n77_u2_exp_half : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]

/-- **v282 Corollary 150.** (1)–(2) For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not
of the form `e^{2πiατ}τ^{−k}Σ_j A_j e^{2πiμ_j(−1/τ)}` (leading exponent `μ₀` with a gap,
absolute convergence on `Im τ > 0`); (3) `𝓑(−1; q) = ψ₁*(q) − ½f₁*(q)` is not of this form
either, and on `10° ≤ ε ≤ 17°` its ray growth rate is `v₃ cos ε − (π²/3) sin ε > 0`.

Scope: `𝓑 = n77_u1_BB`, `ψ₁* = n21_F q (−1)`, `f₁* = n77_u1_f (−q) q`, `v₃ = Cl2 (π/3)`, the
class `n77_u2_SExp` (any complex `α`, `k`, with `τ^{−k}` the principal power). Not formalised:
that a weakly holomorphic modular form (weight `k ∈ ½ℤ`, finite-index `Γ′`, multiplier,
`q^α`), or the specialisation at real `ζ = a` of a weak Jacobi form, or the elliptic shift
used for `B₀`, has such an expansion (the `S`-transformation, grouping of equal exponents);
the text's argument from the expansion on is formalised (`n77_u2_SExp_lim`). Also `𝓑 ≢ 0`
is not needed: the class requires `A₀ ≠ 0`.
[formalises: v282 Corollary 150 (for expansions at the cusp 0)] -/
theorem n77_u2_cor150 :
    (∀ a : ℝ, 0 < a → a < 1 →
      ¬ n77_u2_SExp fun τ ↦ n77_u1_BB (cexp (2 * π * I * a)) (qOf τ)) ∧
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_u1_BB (-1) q = n21_F q (-1) - 1 / 2 * n77_u1_f (-q) q) ∧
    (¬ n77_u2_SExp fun τ ↦ n77_u1_BB (-1) (qOf τ)) ∧
    (∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      0 < Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r * Real.log ‖n77_u1_BB (-1) (qOf (n77_p9_ray ε r))‖)
        (𝓝[>] 0) (𝓝 (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε))) := by
  have hpi := Real.pi_pos
  refine ⟨fun a h0 h1 ↦ n77_u2_BB_not_SExp h0 h1, fun q h0 h1 ↦ n77_u2_BB_neg_one h0 h1, ?_,
    fun ε h0 h1 ↦ ?_⟩
  · have := n77_u2_BB_not_SExp (a := 1 / 2) (by norm_num) (by norm_num)
    rwa [n77_u2_exp_half] at this
  · have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h0
    have hpos := n77_u2_lam_pos hε0.le h1
    refine ⟨hpos, ?_⟩
    have hg : 0 < n77_p9_rg (1 / 2) ε := by rw [n77_u2_rg_half]; exact hpos
    have h := ((n77_u2_theorem325_1 (a := 1 / 2) (by norm_num) (by norm_num) h0
      (by linarith)).1 hg).2
    rw [n77_u2_exp_half, n77_u2_rg_half] at h
    exact h

end MockTheta.N77
