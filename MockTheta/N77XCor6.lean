module

public import MockTheta.N77XProp32
import Mathlib.Tactic

/-!
# v99 Corollary 6 for every `k`, given (R)

Statement (P) of the corollary (the positive halves of the components `(2k + 1, β)` and `(1, β)`
are `q^{Q(a)}F₁(k, ℓ; q)` and `−q^{Q(a)}F₃(k, ℓ; q)`) is now proved for every `k ≥ 1`
(`n77_xx_P1`, `n77_xx_P3`, from `MockTheta.N77XProp32`), so only (R), the radial limits of
`F₁(k, ℓ; q)` and `F₃(k, ℓ; q)` at the roots of unity, remains a hypothesis of
`N73.n73f_corollary6`.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-- The index `(i, t) = (k, k − ℓ)` of `(α, β) = (2k + 1, 2k − 2ℓ + 1)` (the form of `F₁`). -/
def n77_xx_i1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : Fin (k + 1) × Fin k :=
  (⟨k, Nat.lt_succ_self k⟩, ⟨k - ℓ, by omega⟩)

/-- The index `(i, t) = (0, k − ℓ)` of `(α, β) = (1, 2k − 2ℓ + 1)` (the form of `F₃`). -/
def n77_xx_i3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : Fin (k + 1) × Fin k :=
  (⟨0, Nat.succ_pos k⟩, ⟨k - ℓ, by omega⟩)

lemma n77_xx_cls1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    n73f_cls k (n77_xx_i1 k ℓ h1 h2) =
      n60f_ev k (2 * (k : ℕ) + 1) (2 * ((k : ℤ) - ℓ) + 1) := by
  simp only [n73f_cls, n77_xx_i1]
  congr 2
  push_cast [h2]; ring

lemma n77_xx_cls3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) :
    n73f_cls k (n77_xx_i3 k ℓ h1 h2) =
      n60f_ev k (2 * ((0 : ℕ) : ℤ) + 1) (2 * ((k : ℤ) - ℓ) + 1) := by
  simp only [n73f_cls, n77_xx_i3]
  congr 2
  push_cast [h2]; ring

lemma n77_xx_q_norm {z : ℂ} (hz : 0 < z.im) : ‖cexp (2 * π * I * z)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (2 * π * I * z).re = -(2 * π * z.im) := by simp [Complex.mul_re]
  rw [this, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- The positive half of a class `(2a + 1, β)` is `e(Q(a)z)` times the cone sum at `q = e(z)`. -/
lemma n77_xx_half (k ℓ a : ℕ) (ha : a ≤ k) {z : ℂ} (hz : 0 < z.im) :
    ∑' n, n73f_gp k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) z n =
      cexp (2 * π * I * z * n60f_Q k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1))) *
        ∑' p, n77_xx_f k ℓ a (cexp (2 * π * I * z)) p ∧
    Summable (n77_xx_f k ℓ a (cexp (2 * π * I * z))) := by
  set c := cexp (2 * π * I * z * n60f_Q k (n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hgp := n73f_gp_summable (k := k)
    (a := n60f_ev k (2 * a + 1) (2 * ((k : ℤ) - ℓ) + 1)) hz
  have he := n77_xx_gp k ℓ a ha z
  refine ⟨by rw [← tsum_mul_left]; exact tsum_congr he, ?_⟩
  refine (hgp.mul_left c⁻¹).congr fun p ↦ ?_
  rw [he, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **(P) for `F₁`**: `N⁺_a(q) = q^{Q(a)}F₁(k, ℓ; q)` for `(α, β) = (2k + 1, 2k − 2ℓ + 1)`. -/
theorem n77_xx_P1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (z : ℂ) (hz : 0 < z.im) :
    ∑' n, n73f_gp k (n73f_cls k (n77_xx_i1 k ℓ h1 h2)) z n =
      1 * (cexp (2 * π * I * z * n73f_kap k (n77_xx_i1 k ℓ h1 h2)) *
        n77_xx_F1 k ℓ (cexp (2 * π * I * z))) := by
  obtain ⟨e, hs⟩ := n77_xx_half k ℓ k le_rfl hz
  rw [one_mul, n73f_kap, n77_xx_cls1, e, n77_xx_cone_F1 k ℓ h1 h2 (Complex.exp_ne_zero _)
    (n77_xx_q_norm hz) hs]

/-- **(P) for `F₃`**: `N⁺_a(q) = −q^{Q(a)}F₃(k, ℓ; q)` for `(α, β) = (1, 2k − 2ℓ + 1)`. -/
theorem n77_xx_P3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (z : ℂ) (hz : 0 < z.im) :
    ∑' n, n73f_gp k (n73f_cls k (n77_xx_i3 k ℓ h1 h2)) z n =
      -1 * (cexp (2 * π * I * z * n73f_kap k (n77_xx_i3 k ℓ h1 h2)) *
        n77_xx_F3 k ℓ (cexp (2 * π * I * z))) := by
  obtain ⟨e, hs⟩ := n77_xx_half k ℓ 0 (Nat.zero_le k) hz
  rw [n73f_kap, n77_xx_cls3, e, n77_xx_cone_F3 k ℓ h1 h2 (Complex.exp_ne_zero _)
    (n77_xx_q_norm hz) hs]
  ring

/-- The finite sum `F₁(k, ℓ; ξ) = Σ_{n<m} (−1)ⁿξ^{n(n+1)/2}(ξ)_n H_n(k, ℓ; 0; ξ)`, `m` the order
of `ξ`. -/
def n77_xx_F1fin (k ℓ : ℕ) (ξ : ℂ) : ℂ :=
  ∑ n ∈ range (orderOf ξ), (-1) ^ n * ξ ^ ((n + 1).choose 2) * (ξ; ξ)_n * N6.n6_t278_H ξ k ℓ 0 n

/-- The finite sum `F₃(k, ℓ; ξ) = Σ_{1≤n≤m} (−1)ⁿξ^{n(n+1)/2}(ξ)_{n−1} H_n(k, ℓ; 1; ξ)`. -/
def n77_xx_F3fin (k ℓ : ℕ) (ξ : ℂ) : ℂ :=
  ∑ n ∈ range (orderOf ξ), (-1) ^ (n + 1) * ξ ^ ((n + 2).choose 2) * (ξ; ξ)_n *
    N6.n6_t278_H ξ k ℓ 1 (n + 1)

/-- Statement (R) of v99 Corollary 6 for `F₁(k, ℓ; q)`: radial limits at the roots of unity are the
finite sums. -/
def n77_xx_R1 (k ℓ : ℕ) : Prop :=
  ∀ x₀ : ℚ, Tendsto (fun ρ : ℝ ↦ n77_xx_F1 k ℓ ((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ))))
    (𝓝[<] 1) (𝓝 (n77_xx_F1fin k ℓ (cexp (2 * π * I * (x₀ : ℂ)))))

/-- Statement (R) of v99 Corollary 6 for `F₃(k, ℓ; q)`. -/
def n77_xx_R3 (k ℓ : ℕ) : Prop :=
  ∀ x₀ : ℚ, Tendsto (fun ρ : ℝ ↦ n77_xx_F3 k ℓ ((ρ : ℂ) * cexp (2 * π * I * (x₀ : ℂ))))
    (𝓝[<] 1) (𝓝 (n77_xx_F3fin k ℓ (cexp (2 * π * I * (x₀ : ℂ)))))

/-- **v99 Corollary 6, given (R)**: for `1 ≤ ℓ ≤ k` and every root of unity `ζ = e(w₀)`, as
`Q = e(w) → ζ` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; ζ⁻¹)` for `(α, β) = (2k + 1, 2k − 2ℓ + 1)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(k, ℓ; ζ⁻¹)` for `(α, β) = (1, 2k − 2ℓ + 1)`, with `F_j(k, ℓ; ξ)` the finite
sums up to the order of `ξ`.

Scope: every `k ≥ 1`; `N_a^−` and the cone filter are those of `N73.n73f_corollary6`. Statement
(P) of the text (Proposition 3.2 of Bringmann–Lovejoy–Rolen for `F₁`, `F₃`) is proved here
(`n77_xx_P1`, `n77_xx_P3`); statement (R) (the radial limits of `F₁`, `F₃` at the roots of unity
are the finite sums) is a hypothesis, `n77_xx_R1 k ℓ` and `n77_xx_R3 k ℓ`.
[formalises: v99 Corollary 6 (given R)] -/
theorem n77_xx_corollary6 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (hR1 : n77_xx_R1 k ℓ)
    (hR3 : n77_xx_R3 k ℓ) (w₀ : ℚ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i1 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i1 k ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin k ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i3 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i3 k ℓ h1 h2)) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin k ℓ (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) := by
  constructor
  · have h := n73f_corollary6 (n77_xx_i1 k ℓ h1 h2) 1 (n77_xx_F1 k ℓ) (n77_xx_F1fin k ℓ)
      (n77_xx_P1 k ℓ h1 h2) hR1 w₀ K
    simpa using h
  · have h := n73f_corollary6 (n77_xx_i3 k ℓ h1 h2) (-1) (n77_xx_F3 k ℓ) (n77_xx_F3fin k ℓ)
      (n77_xx_P3 k ℓ h1 h2) hR3 w₀ K
    simpa using h

end MockTheta.N77
