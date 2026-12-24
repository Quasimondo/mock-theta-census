module

public import MockTheta.Theorem219
import Mathlib.Tactic

/-!
# v99 Theorem 108 (c): the matrix `W_k` is symmetric and `W_k² = 1`

For `k ≥ 0`, `p = 2k + 3`, `p′ = 2k + 1`, index the pairs `(α, β) ∈ 𝒜_k` (odd, `1 ≤ α ≤ 2k + 1`,
`1 ≤ β ≤ 2k − 1`) by `α = 2i + 1`, `i < k + 1`, and `β = 2t + 1`, `t < k`. Then

  `W_k[(α,β),(α′,β′)] = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′))`   (`n73f_W`)

is `(4/√(pp′))·C ⊗ C′` with the cosine matrices `MockTheta.V209.C2 (k + 1)` (modulus `p`) and
`MockTheta.V209.C2 k` (modulus `p′`), whose squares are `(p/4)·1` and `(p′/4)·1`
(`MockTheta.V209.C2_sq`). Hence `W_k² = 1` (`n73f_W_sq`), and `W_k` is symmetric.
-/

@[expose] public section

open Real Matrix
open scoped Kronecker

noncomputable section

namespace MockTheta.N73

open MockTheta.V209

variable (k : ℕ)

/-- `W_k[(α,β),(α′,β′)] = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′))`, `α = 2i + 1`, `β = 2t + 1`,
`p = 2k + 3`, `p′ = 2k + 1`. -/
def n73f_W : Matrix (Fin (k + 1) × Fin k) (Fin (k + 1) × Fin k) ℝ := fun x y ↦
  4 / √((2 * k + 3) * (2 * k + 1) : ℝ) *
    cos (π * (2 * (x.1 : ℕ) + 1) * (2 * (y.1 : ℕ) + 1) / (2 * (2 * k + 3))) *
    cos (π * (2 * (x.2 : ℕ) + 1) * (2 * (y.2 : ℕ) + 1) / (2 * (2 * k + 1)))

lemma n73f_W_eq_kron :
    n73f_W k = (4 / √((2 * k + 3) * (2 * k + 1) : ℝ)) • (C2 (k + 1) ⊗ₖ C2 k) := by
  ext x y
  simp only [n73f_W, smul_apply, kroneckerMap_apply, C2, smul_eq_mul]
  push_cast
  rw [mul_assoc]
  congr 3 <;> push_cast <;> ring

lemma n73f_W_symm : (n73f_W k).transpose = n73f_W k := by
  ext x y
  simp only [transpose_apply, n73f_W]
  congr 2 <;> congr 1 <;> ring

/-- **Theorem 108 (c)** of v99: `W_k` is symmetric and `W_k² = 1`.

Scope: every `k ≥ 0`; the index set `𝒜_k` as `Fin (k + 1) × Fin k` via `α = 2i + 1`,
`β = 2t + 1`.

[formalises: v99 Theorem 108 (c)] -/
theorem n73f_theorem108_c :
    (n73f_W k).transpose = n73f_W k ∧ n73f_W k * n73f_W k = 1 := by
  refine ⟨n73f_W_symm k, ?_⟩
  rw [n73f_W_eq_kron, smul_mul_smul_comm, ← mul_kronecker_mul, C2_sq, C2_sq, smul_kronecker,
    kronecker_smul, smul_smul, smul_smul, one_kronecker_one]
  have hs : √((2 * k + 3) * (2 * k + 1) : ℝ) ^ 2 = (2 * k + 3) * (2 * k + 1) :=
    Real.sq_sqrt (by positivity)
  have hs0 : √((2 * k + 3) * (2 * k + 1) : ℝ) ≠ 0 := by positivity
  convert one_smul ℝ (1 : Matrix (Fin (k + 1) × Fin k) (Fin (k + 1) × Fin k) ℝ) using 2
  push_cast
  field_simp
  rw [hs]; ring

end MockTheta.N73

end
