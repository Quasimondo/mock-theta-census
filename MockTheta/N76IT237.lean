module

public import MockTheta.N76IT237c
public import MockTheta.OddEven
import Mathlib.Tactic

/-!
# v227 Theorem 237 (d) and the whole Theorem 237

(d): in the lower directions `τ = ρe^{−iφ}` (`π/12 ≤ φ < π/2`, `ρ ≤ 1/2`),
`J₁(τ) = e₁(p)G(i; q) − o₁(p)G(−i; q) = (2/√3)^{1/2}e^{iV/(2τ)}(1 + O(|τ|))`: `J₁(τ)` is the
complex conjugate of `K₋(τ̄)` (`n76_iu_J1_conj`; `G(c̄; e^{−τ̄}) = conj G(c; e^{−τ})`,
`MockTheta.V189.gc_conj`, `e₁` has real and `o₁` imaginary coefficients), and (c) applies at `τ̄`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

lemma n76_iu_p2_conj (τ : ℂ) : n76_p2 (starRingEnd ℂ τ) = starRingEnd ℂ (n76_p2 τ) := by
  rw [n76_p2, n76_p2, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_neg, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]

lemma n76_iu_dt_conj (s : ℕ) (τ : ℂ) (n : ℕ) :
    starRingEnd ℂ (n76_dt s (starRingEnd ℂ τ) n) = (-1) ^ n * n76_dt s τ n := by
  have hp : ∀ Q : ℂ, starRingEnd ℂ (pochQ Q n) = pochQ (starRingEnd ℂ Q) n := fun Q ↦ by
    simp [pochQ, map_prod]
  rw [n76_dt, n76_dt, map_div₀, map_mul, map_pow, hp, n76_iu_p2_conj, Complex.conj_conj,
    ← Complex.exp_conj, Complex.conj_I]
  have e : starRingEnd ℂ (-((π : ℂ) ^ 2 / starRingEnd ℂ τ) * ((n : ℂ) * (n + 2 * s + 1) / 2)) =
      -((π : ℂ) ^ 2 / τ) * ((n : ℂ) * (n + 2 * s + 1) / 2) := by
    simp [map_div₀, map_neg, map_mul, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [e, neg_pow]
  ring

lemma n76_iu_e1_conj (τ : ℂ) : starRingEnd ℂ (n76_e1 (starRingEnd ℂ τ)) = n76_e1 τ := by
  rw [n76_e1, n76_e1, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · rw [n76_iu_dt_conj, h.neg_one_pow, one_mul]
  · simp

lemma n76_iu_o1_conj (τ : ℂ) : starRingEnd ℂ (n76_o1 (starRingEnd ℂ τ)) = -n76_o1 τ := by
  rw [n76_o1, n76_o1, Complex.conj_tsum, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · simp
  · rw [n76_iu_dt_conj, (Nat.not_even_iff_odd.1 h).neg_one_pow]; ring

/-- `conj K₋(τ̄) = e₁(p)G(i; q) − o₁(p)G(−i; q) = J₁(τ)`. -/
lemma n76_iu_J1_conj (τ : ℂ) :
    starRingEnd ℂ (n76_Km (starRingEnd ℂ τ)) = n76_e1 τ * gc I τ - n76_o1 τ * gc (-I) τ := by
  have h1 : starRingEnd ℂ (gc I (starRingEnd ℂ τ)) = gc (-I) τ := by
    rw [← gc_conj, Complex.conj_conj, Complex.conj_I]
  have h2 : starRingEnd ℂ (gc (-I) (starRingEnd ℂ τ)) = gc I τ := by
    rw [← gc_conj, Complex.conj_conj, map_neg, Complex.conj_I, neg_neg]
  rw [n76_Km, map_add, map_mul, map_mul, h1, h2, n76_iu_e1_conj, n76_iu_o1_conj]
  ring

/-- **Theorem 237 (d)** of v227 (the lower directions): for `τ = ρe^{−iφ}`, `0 < ρ ≤ 1/2`,
`π/12 ≤ φ < π/2`: `J₁(τ) = e₁(p)G(i; q) − o₁(p)G(−i; q) = (2/√3)^{1/2}e^{iV/(2τ)}(1 + θ)` with
`|θ| ≤ C|τ|`, `C` absolute.

Scope: `G(c; q) = gc c τ`, `e₁ = n76_e1`, `o₁ = n76_o1`, `V = Vcl`; `O(|τ|)` is made explicit as
`|θ| ≤ C|τ|` with one constant for the whole region.

[formalises: v227 Theorem 237 (d)] -/
theorem n76_T237d : ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
    ∃ θ : ℂ, n76_e1 (ρ * cexp (-(φ * I))) * gc I (ρ * cexp (-(φ * I))) -
      n76_o1 (ρ * cexp (-(φ * I))) * gc (-I) (ρ * cexp (-(φ * I))) =
      (Real.sqrt (2 / Real.sqrt 3) : ℂ) * cexp (I * Vcl / (2 * (ρ * cexp (-(φ * I))))) * (1 + θ) ∧
      ‖θ‖ ≤ C * ρ := by
  obtain ⟨C, hC⟩ := n76_T237c
  refine ⟨C, fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  obtain ⟨θ, hK, hθ⟩ := hC ρ φ hρ hρ2 hφ1 hφ2
  have hc : starRingEnd ℂ (ρ * cexp (-(φ * I))) = ρ * cexp (φ * I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  refine ⟨starRingEnd ℂ θ, ?_, by rw [Complex.norm_conj]; exact hθ⟩
  rw [← n76_iu_J1_conj, hc, hK, map_mul, map_mul, map_add, map_one, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 3
  rw [← hc]
  simp [map_div₀, map_neg, map_mul, Complex.conj_ofReal, map_ofNat]

/-- **Theorem 237** of v227 (all parts), for `τ ∈ 𝒰` (`τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`,
`π/12 ≤ φ < π/2`): (a) the integral formula for `K₋` over `ℒ′`; (b) `|K₋| ≤ Ce^{−V sin φ/(2|τ|)}`;
(c) `K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ)`, `|θ| ≤ C|τ|`; (d) the lower directions
`τ = ρe^{−iφ}`: `J₁ = (2/√3)^{1/2}e^{iV/(2τ)}(1 + θ)`, `|θ| ≤ C|τ|`; the constants absolute.

Scope: as in `n76_T237a_full`, `n76_T237b_full`, `n76_T237c`, `n76_T237d`.

[formalises: v227 Theorem 237] -/
theorem n76_T237 :
    (∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      n76_Km (ρ * cexp (φ * I)) = -I * n76_p (ρ * cexp (φ * I)) * n76_cz0 (ρ * cexp (φ * I)) *
        ∫ l : ℝ, n76_N (ρ * cexp (φ * I)) (7 * π / 6 + l * cexp (φ * I)) * cexp (φ * I) ∧
      n76_Km (ρ * cexp (φ * I)) = -I * n76_cz0 (ρ * cexp (φ * I)) *
        cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * cexp (φ * I) *
        ∫ l : ℝ, cexp (I * (7 * π / 6 + l * cexp (φ * I)) / 2) *
          n76_sq (7 * π / 6 + l * cexp (φ * I) + π / 2) *
          n48_fB (ρ * cexp (φ * I)) φ (7 * π / 6 + l * cexp (φ * I) + π / 2) *
          cexp (-(n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I))) /
            (ρ * cexp (φ * I)))) ∧
    (∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ‖n76_Km (ρ * cexp (φ * I))‖ ≤ C * Real.exp (-(Vcl * Real.sin φ / (2 * ρ)))) ∧
    (∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ θ : ℂ, n76_Km (ρ * cexp (φ * I)) = (Real.sqrt (2 / Real.sqrt 3) : ℂ) *
        cexp (-(I * Vcl) / (2 * (ρ * cexp (φ * I)))) * (1 + θ) ∧ ‖θ‖ ≤ C * ρ) ∧
    (∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → π / 12 ≤ φ → φ < π / 2 →
      ∃ θ : ℂ, n76_e1 (ρ * cexp (-(φ * I))) * gc I (ρ * cexp (-(φ * I))) -
        n76_o1 (ρ * cexp (-(φ * I))) * gc (-I) (ρ * cexp (-(φ * I))) =
        (Real.sqrt (2 / Real.sqrt 3) : ℂ) * cexp (I * Vcl / (2 * (ρ * cexp (-(φ * I))))) *
          (1 + θ) ∧ ‖θ‖ ≤ C * ρ) :=
  ⟨fun _ _ hρ hρ2 hφ1 hφ2 ↦ n76_T237a_full hρ hρ2 hφ1 hφ2, n76_T237b_full, n76_T237c, n76_T237d⟩

end MockTheta.N76
