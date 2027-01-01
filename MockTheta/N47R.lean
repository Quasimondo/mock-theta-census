module

public import MockTheta.N21Defs
public import QSeries.Analytic.RadialBlocks
public import QSeries.Analytic.StolzDual
import Mathlib.Tactic

/-!
# v20 Lemmas R1 and R2: radial limits at an even root of unity and at `p = 1`

Notation of v20 §1: `X = 2M` even, `q₀ = e^{2πi/X}`,
`ψ₁*(q) = Σ (−1)ⁿq^{n(n+1)/2}(−q; q)_n`, `ψ₀*(q) = Σ (−1)ⁿq^{(n+1)(n+2)/2}(−q; q)_n`
(`n47_psi1s`, `n47_psi0s`; they are `F(−1)` and `q·F(−q)` of v12, `n47_psi1s_eq`,
`n47_psi0s_eq`), and `W(p) = 𝒲(1; p)`, `W₃(p) = 𝒲(p²; p)` with
`𝒲(T; p) = Σ (−T)^k p^{k²+k}(p; p²)_k` (`n21_W`).

* `n47_lemmaR1` (Lemma R1): as `ρ → 1⁻`, `ψ₁*(ρq₀) → Σ_{n<M} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`, and
  likewise for `ψ₀*`. The proof is `QSeries.Analytic.tendsto_radial_sum`: the block estimates
  of the text give one geometric bound for all `ρ`, and Tannery's theorem applies;
* `n47_lemmaR2` (Lemma R2): as `p → 1` with `‖p‖ < 1` and `‖1 − p‖ ≤ (3/2)(1 − ‖p‖)`,
  `W(p) → 1`, `W₃(p) → 1` (and `p·W₃(p) → 1`). The proof is
  `QSeries.Analytic.tendsto_stolz_sum`, with the estimates of the text made uniform in `k`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N47

open MockTheta.N21

/-- `ψ₁*(q) = Σ (−1)ⁿq^{n(n+1)/2}(−q; q)_n`. -/
def n47_psi1s (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n * (n + 1) / 2) * (-q; q)_n

/-- `ψ₀*(q) = Σ (−1)ⁿq^{(n+1)(n+2)/2}(−q; q)_n`. -/
def n47_psi0s (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) * (n + 2) / 2) * (-q; q)_n

/-- `q₀ = e^{2πi/X}`. -/
def n47_q0 (X : ℕ) : ℂ := cexp (2 * π * I / X)

/-- `ψ₁*(q) = F(−1)` with `F(z) = Σ q^{n(n+1)/2}zⁿ(−q; q)_n` of v12. -/
theorem n47_psi1s_eq (q : ℂ) : n47_psi1s q = n21_F q (-1) := by
  unfold n47_psi1s n21_F; exact tsum_congr fun n ↦ by ring

lemma n47_tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

/-- `ψ₀*(q) = q·F(−q)`. -/
theorem n47_psi0s_eq (q : ℂ) : n47_psi0s q = q * n21_F q (-q) := by
  unfold n47_psi0s n21_F
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [n47_tri_succ, pow_add, pow_succ q n]; ring

/-- `(−q; q)_n = Π_{k<n}(1 + q^{k+1})`. -/
lemma n47_poch_neg (q : ℂ) (n : ℕ) : (-q; q)_n = ∏ k ∈ range n, (1 + q ^ (k + 1)) := by
  simp only [qPochhammer]
  exact prod_congr rfl fun k _ ↦ by ring

/-- `(p; p²)_k = Π_{i<k}(1 − p^{2i+1})`. -/
lemma n47_poch_odd (p : ℂ) (k : ℕ) : (p; p ^ 2)_k = ∏ i ∈ range k, (1 - p ^ (2 * i + 1)) := by
  simp only [qPochhammer]
  exact prod_congr rfl fun i _ ↦ by ring

lemma n47_isPrimitiveRoot {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (n47_q0 (2 * M)) (2 * M) := by
  have := Complex.isPrimitiveRoot_exp (2 * M) (by omega)
  simpa [n47_q0] using this

/-- **Lemma R1** of v20: let `X = 2M` be even, `X ≥ 2`, and `q₀ = e^{2πi/X}`. As `ρ → 1⁻`,
`ψ₁*(ρq₀) → Σ_{n<M} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n` and
`ψ₀*(ρq₀) → Σ_{n<M} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`.

Scope: every even `X ≥ 2` (the text has `X ≥ 4` in Theorem 9, and Lemma R1 for all even `X`).
The proof replaces the case analysis of the text by one geometric bound `K·sⁿ` for the terms,
valid for all `0 < ρ < 1`, and Tannery's theorem.
[formalises: v20 Lemma R1] -/
theorem n47_lemmaR1 {M : ℕ} (hM : 0 < M) :
    Tendsto (fun ρ : ℝ ↦ n47_psi1s (ρ * n47_q0 (2 * M))) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n * (n + 1) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n)) ∧
    Tendsto (fun ρ : ℝ ↦ n47_psi0s (ρ * n47_q0 (2 * M))) (𝓝[<] 1)
      (𝓝 (∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
        (-n47_q0 (2 * M); n47_q0 (2 * M))_n)) := by
  have hζ := n47_isPrimitiveRoot hM
  have hX : Even (2 * M) := even_two_mul M
  have hX0 : 0 < 2 * M := by omega
  have hM2 : 2 * M / 2 = M := by omega
  constructor
  · have h := QSeries.Analytic.tendsto_radial_sum hζ hX hX0 (fun n _ ↦ (-1) ^ n)
      (fun n q _ ↦ by simp) (fun n ↦ continuousAt_const)
    rw [hM2] at h
    simp only [n47_psi1s, n47_poch_neg]
    exact h
  · have h := QSeries.Analytic.tendsto_radial_sum hζ hX hX0 (fun n q ↦ (-1) ^ n * q ^ (n + 1))
      (fun n q hq ↦ by
        rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact pow_le_one₀ (norm_nonneg _) hq)
      (fun n ↦ by fun_prop)
    rw [hM2] at h
    simp only [n47_psi0s, n47_poch_neg]
    have e2 : ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ ((n + 1) * (n + 2) / 2) *
        ∏ k ∈ range n, (1 + n47_q0 (2 * M) ^ (k + 1)) =
        ∑ n ∈ range M, (-1) ^ n * n47_q0 (2 * M) ^ (n + 1) *
          n47_q0 (2 * M) ^ (n * (n + 1) / 2) * ∏ k ∈ range n, (1 + n47_q0 (2 * M) ^ (k + 1)) :=
      sum_congr rfl fun n _ ↦ by rw [n47_tri_succ, pow_add]; ring
    rw [e2]
    refine h.congr fun ρ ↦ tsum_congr fun n ↦ ?_
    rw [n47_tri_succ, pow_add]; ring

/-- **Lemma R2** of v20: as `p → 1` with `‖p‖ < 1` and `‖1 − p‖ ≤ (3/2)(1 − ‖p‖)`,
`W(p) → 1` and `W₃(p) → 1`, hence also `p·W₃(p) → 1`.

Scope: as stated; `W(p) = n21_W p 1`, `W₃(p) = n21_W p (p²)`. The estimates of the text
(`j₁ = ⌊1/(2Kδ)⌋`, `K = 3/2`) are made uniform in `k` (a bound `10e²·e^{−k/5}` for
`1 − ‖p‖ ≤ 1/100`), and Tannery's theorem applies.
[formalises: v20 Lemma R2] -/
theorem n47_lemmaR2 :
    Tendsto (fun p ↦ n21_W p 1) (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) ∧
    Tendsto (fun p ↦ n21_W p (p ^ 2))
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) ∧
    Tendsto (fun p ↦ p * n21_W p (p ^ 2))
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) := by
  have h1 := QSeries.Analytic.tendsto_stolz_sum (fun k _ ↦ (-1 : ℂ) ^ k)
    (fun k p _ ↦ by simp) (fun p ↦ by simp) (fun k ↦ continuousAt_const)
  have h3 := QSeries.Analytic.tendsto_stolz_sum (fun k p ↦ (-p ^ 2) ^ k)
    (fun k p hp ↦ by
      rw [norm_pow, norm_neg, norm_pow]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hp.le))
    (fun p ↦ by simp) (fun k ↦ by fun_prop)
  have hW : ∀ p : ℂ, n21_W p 1 = ∑' k, (-1 : ℂ) ^ k * p ^ (k ^ 2 + k) *
      ∏ i ∈ range k, (1 - p ^ (2 * i + 1)) := fun p ↦ by
    simp only [n21_W, n47_poch_odd]
  have hW3 : ∀ p : ℂ, n21_W p (p ^ 2) = ∑' k, (-p ^ 2) ^ k * p ^ (k ^ 2 + k) *
      ∏ i ∈ range k, (1 - p ^ (2 * i + 1)) := fun p ↦ by
    simp only [n21_W, n47_poch_odd]
  have hW' : Tendsto (fun p ↦ n21_W p 1)
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) := by
    simp only [hW]; exact h1
  have hW3' : Tendsto (fun p ↦ n21_W p (p ^ 2))
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) := by
    simp only [hW3]; exact h3
  refine ⟨hW', hW3', ?_⟩
  have hp : Tendsto (fun p : ℂ ↦ p)
      (𝓝[{p : ℂ | ‖p‖ < 1 ∧ ‖1 - p‖ ≤ 3 / 2 * (1 - ‖p‖)}] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using hp.mul hW3'

end MockTheta.N47
