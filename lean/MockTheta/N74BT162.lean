module

public import MockTheta.N74AT161
public import MockTheta.N6V170T164
import Mathlib.Tactic

/-!
# v169 Theorem 162 (i): `Λ₀(ζ), Λ₂(ζ) ≠ 0` for `5 ∤ N`, and the growth of `f₀`, `f₁`

The non-vanishing is the remark in the proof of Theorem 164 of v170 (`n6_v170_theorem164_i`,
via the finite sums `rk_lam163`, which are `Λ₀`, `Λ₂` of Theorem 161); the rest is Theorem 161.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.RK MockTheta.N6

lemma n74_b_x_eq (M : ℕ) (hM : 0 < M) :
    ((n74_a_x M : ℝ) : ℂ) = ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ) := by
  congr 1
  rw [n74_a_x, n57c_uN, Real.rpow_def_of_pos Real.goldenRatio_pos]
  congr 1; push_cast; ring

lemma n74_b_Lam_eq_rk {M : ℕ} (hM : 0 < M) (ζ : ℂ) (k : ℕ) :
    n74_a_Lam M ζ k = rk_lam163 ζ ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ) (2 * M) k := by
  rw [n74_a_Lam, rk_lam163, n74_b_x_eq M hM]
  refine sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [rk_P163, qPochhammer]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

/-- **v169 Theorem 162 (i).** Let `5 ∤ N`, `ζ` a primitive root of unity of even order `N = 2M`.
Then `Λ₀(ζ) ≠ 0` and `Λ₂(ζ) ≠ 0`; so at `q = ζe^{−t}` both `|f₀|` and `|f₁|` are at least
`c·t·e^{π²/(15N²t)}` for small `t`, and `f₁/f₀ → ρ(ζ) = Λ₂/Λ₀ ≠ 0`.

Scope: `Λ_{2k} = n74_a_Lam M ζ k`, `f₀ = Φ(0)`, `f₁ = Φ(2)` (`n74_a_Phi`) as in Theorem 161;
the lower bounds hold for `0 < t < t₀`. Not formalised: (ii) `ρ = (1/φ − 𝑴₁₁)/𝑴₁₂` and
(iii) `ρ·σ(ρ̄) = −1` (they need `√5 ∉ ℚ(ζ)` and the Galois conjugation `σ`).
[formalises: v169 Theorem 162 (i)] -/
theorem n74_b_theorem162_i {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M)
    (h5 : ¬ 5 ∣ 2 * M) :
    n74_a_Lam M ζ 0 ≠ 0 ∧ n74_a_Lam M ζ 1 ≠ 0 ∧
    (∃ c t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      c * t * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) ≤ ‖n74_a_Phi ζ t 0‖ ∧
      c * t * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) ≤ ‖n74_a_Phi ζ t 1‖) ∧
    Tendsto (fun t ↦ n74_a_Phi ζ t 1 / n74_a_Phi ζ t 0) (𝓝[>] 0)
      (𝓝 (n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0)) ∧
    n74_a_Lam M ζ 1 / n74_a_Lam M ζ 0 ≠ 0 := by
  obtain ⟨h0, h1, -⟩ := n6_v170_theorem164_i M hM ζ hζ h5
  rw [← n74_b_Lam_eq_rk hM] at h0 h1
  obtain ⟨⟨c, CE, t₀, hc, ht₀, hE⟩, hLam, -, hrat⟩ := n74_a_T161 hζ hM
  have hp0 : 0 < ‖n74_a_Lam M ζ 0‖ := norm_pos_iff.2 h0
  have hp1 : 0 < ‖n74_a_Lam M ζ 1‖ := norm_pos_iff.2 h1
  set m := min ‖n74_a_Lam M ζ 0‖ ‖n74_a_Lam M ζ 1‖
  have hm : 0 < m := lt_min hp0 hp1
  have ev0 := (tendsto_order.1 (hLam 0).norm).1 (m / 2) (by
    linarith [min_le_left ‖n74_a_Lam M ζ 0‖ ‖n74_a_Lam M ζ 1‖])
  have ev1 := (tendsto_order.1 (hLam 1).norm).1 (m / 2) (by
    linarith [min_le_right ‖n74_a_Lam M ζ 0‖ ‖n74_a_Lam M ζ 1‖])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (ev0.and ev1))
  refine ⟨h0, h1, ⟨m / 2 * c, min δ t₀, by positivity, lt_min hδ ht₀, fun t ht htt ↦ ?_⟩,
    hrat h0, div_ne_zero h1 h0⟩
  have hlt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact htt.trans_le (min_le_left _ _)
  obtain ⟨g0, g1⟩ := hδ' hlt ht
  have hlo := (hE t ht (htt.trans_le (min_le_right _ _)).le).1
  have hEp : 0 < ‖n74_a_E M ζ t‖ := lt_of_lt_of_le (by positivity) hlo
  rw [norm_div, lt_div_iff₀ hEp] at g0 g1
  have hH : n74_a_H M = π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) := rfl
  rw [hH] at hlo
  have key : m / 2 * c * t * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) ≤
      m / 2 * ‖n74_a_E M ζ t‖ := by
    have := mul_le_mul_of_nonneg_left hlo (show 0 ≤ m / 2 by positivity)
    linarith [show m / 2 * c * t * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t) =
      m / 2 * (c * t * Real.exp (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2) / t)) by ring]
  exact ⟨by linarith, by linarith⟩

end MockTheta.N74
