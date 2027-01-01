module

public import MockTheta.N75MT181b
import Mathlib.Tactic

/-!
# v178 Theorem 181: the pointwise bound for `g_r(k)`

For `κ = Re k ≥ −J − ½`, with `U⁺ = max(N²tκ, 0)` (`n75_m_Up`), `Θ = N²t|Im k|`, `v = gt`,
`V = Nv`: `|g_r(k)| ≤ (C/t^p)·e^{Ex(V, U⁺, Θ)/(N²t) + |δ|U⁺/(2N)}·e^{c₁v}` with
`Ex(V, U, Θ) = −αU²/2 − bVU + R(U; Θ) + αΘ²/2` (`n75_m_Ex`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

/-- `U⁺ = max(N²tκ, 0)`. -/
def n75_m_Up (M : ℕ) (t κ : ℝ) : ℝ := max ((2 * M : ℝ) ^ 2 * t * κ) 0

/-- `Ex(V, U, Θ) = −αU²/2 − bVU + R(U; Θ) + αΘ²/2`. -/
def n75_m_Ex (α b : ℤ) (V U Θ : ℝ) : ℝ :=
  -(α * U ^ 2 / 2) - b * V * U + n75_R U Θ + α * Θ ^ 2 / 2

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_norm_sigma {σ : ℂ} (hσ : σ ^ 2 = 1) : ‖σ‖ = 1 := by
  have h : ‖σ‖ ^ 2 = 1 := by rw [← norm_pow, hσ, norm_one]
  have h0 := norm_nonneg σ
  nlinarith [sq_nonneg (‖σ‖ - 1), sq_nonneg (‖σ‖ + 1)]

lemma n75_m_Up_nonneg (M : ℕ) (t κ : ℝ) : 0 ≤ n75_m_Up M t κ := le_max_right _ _

lemma n75_m_exp_aux {a b c d e C P : ℝ} (h : a + b = c + d + e) :
    Real.exp a * (C / P * Real.exp b) = C * Real.exp c / P * Real.exp d * Real.exp e := by
  rw [show C * Real.exp c / P * Real.exp d * Real.exp e = C / P * Real.exp (c + d + e) by
    rw [Real.exp_add, Real.exp_add]; ring, ← h, Real.exp_add]
  ring

/-- The pointwise bound for `g_r(k)`. -/
theorem n75_m_G_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) (J : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ, r < 2 * M → ∀ k : ℂ,
      -(J : ℝ) - 1 / 2 ≤ k.re →
      ‖n75_m_G M ζ α δ b σ t g r k‖ ≤ C / t ^ p *
        Real.exp (n75_m_Ex α b (2 * M * (g * t)) (n75_m_Up M t k.re)
            ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t) +
          |(δ : ℝ)| * n75_m_Up M t k.re / (2 * (2 * M))) *
        Real.exp (|(b : ℝ)| * (2 * M) * (J + 2) * (g * t)) := by
  obtain ⟨C, p, hC, hD⟩ := n75_m_P172c hζ hM J
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  refine ⟨C * Real.exp (|(δ : ℝ)| * (2 * M) * (J + 2) / 2), p, by positivity,
    fun t ht ht1 g r hr k hk ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hG := n75_m_gauss_le (δ := δ) (b := b) (M := M) hα ht ht1 hk g r hr (τ := k.im)
  have hDk := hD t ht ht1 r hr k hk
  unfold n75_m_G
  rw [norm_mul, norm_mul, norm_mul, norm_pow, n75_m_norm_sigma hσ, one_pow, one_mul,
    norm_zpow, hζ1, one_zpow, one_mul, n75_m_norm_cexp_Phi]
  calc Real.exp _ * ‖n75_m_D M ζ t r k‖
      ≤ Real.exp ((-(α * (n75_m_Up M t k.re) ^ 2 / 2) -
          b * (2 * M * (g * t)) * n75_m_Up M t k.re +
          α * ((2 * M : ℝ) ^ 2 * t * |k.im|) ^ 2 / 2) / ((2 * M : ℝ) ^ 2 * t) +
        |(δ : ℝ)| * n75_m_Up M t k.re / (2 * (2 * M)) +
        |(δ : ℝ)| * (2 * M) * (J + 2) / 2 + |(b : ℝ)| * (2 * M) * (J + 2) * (g * t)) *
        (C / t ^ p * Real.exp (n75_R (n75_m_Up M t k.re)
          ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t))) := by
        gcongr
        · exact hG
        · exact hDk
    _ = _ := by
        refine n75_m_exp_aux ?_
        unfold n75_m_Ex
        field_simp
        ring


end MockTheta.N75
