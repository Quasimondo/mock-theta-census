module

public import MockTheta.M5Theorem119
import Mathlib.Tactic

/-!
# Observation M16 (v108): `m(z)W₁ = W₂m(−1/z)` and `m(z + 1) = D₂m(z)D₁⁻¹`

`m(z) = C·ϑ(z)/η(z)` is the `6 × 2` matrix of v108 §0 item 1 (`MockTheta.M5.m5_mat`). The
`S`-relation is Theorem 119 of v108 (`MockTheta.M5.theorem119`). Here the `T`-relation is added:
`ϑ_c(z + 1) = e(c²/280)ϑ_c(z)` for odd `c` (`n26_m16_thetaSgn_add_one`),
`η(z + 1) = e(1/24)η(z)` (`n26_m16_eta_add_one`), and for each of the 18 nonzero entries of `C`
the congruence `c² ≡ 7α′² + 7β² − 5α² (mod 280)` (`n26_m16_key`, by `decide +kernel`), which is
`c²/280 − 1/24 ≡ Q₁(α′, 1) − Q₂(α, β) (mod 1)` with `Q_k(a) = α²/(8p) − β²/(8p′)`, `p = 2k + 3`,
`p′ = 2k + 1`. `D_k = diag(e(−Q_k(a)))` are `n26_m16_D1`, `n26_m16_D2`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N26

open QSeries.Modular MockTheta.M5

/-- `ϑ_c(z + 1) = e(c²/280)·ϑ_c(z)` for odd `c`, `ϑ_c(z) = Σ_s (−1)ˢe(z(70s + c)²/280)`. -/
theorem n26_m16_thetaSgn_add_one {c : ℤ} (hc : Odd c) (z : ℂ) :
    thetaSgn 70 c (z + 1) = cexp (2 * π * I * (c ^ 2 / 280)) * thetaSgn 70 c z := by
  rw [thetaSgn, thetaSgn, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s * (35 * s + c) = 2 * m := by
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' s
    · exact ⟨j * (35 * (2 * j) + (2 * k + 1)), by ring⟩
    · exact ⟨(2 * j + 1) * (35 * j + 18 + k), by ring⟩
  have hm' : (s : ℂ) * (35 * s + c) = 2 * m := by exact_mod_cast hm
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast
  linear_combination (π * I) * hm'

/-- `η(z + 1) = e(1/24)·η(z)`. -/
theorem n26_m16_eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (2 * π * I / 24) * ModularForm.eta z := by
  have h1 : ∀ n : ℕ, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := fun n ↦ by
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n + 1, ?_⟩
    push_cast; ring
  have h2 : Function.Periodic.qParam 24 (z + 1) =
      cexp (2 * π * I / 24) * Function.Periodic.qParam 24 z := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [ModularForm.eta, ModularForm.eta, h2, mul_assoc]
  simp only [h1]

/-- `Q₁(α, 1) = α²/40 − 1/24` for the column `j` of `k = 1` (`p = 5`, `p′ = 3`). -/
def n26_m16_Q1 (j : ℕ) : ℂ := (m5_alc j : ℂ) ^ 2 / 40 - 1 / 24

/-- `Q₂(α, β) = α²/56 − β²/40` for the row `i` of `k = 2` (`p = 7`, `p′ = 5`). -/
def n26_m16_Q2 (i : ℕ) : ℂ := (m5_al i : ℂ) ^ 2 / 56 - (m5_be i : ℂ) ^ 2 / 40

/-- `D₁ = diag(e(−Q₁(a)))`. -/
def n26_m16_D1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j ↦ cexp (-(2 * π * I * n26_m16_Q1 j))

/-- `D₂ = diag(e(−Q₂(a)))`. -/
def n26_m16_D2 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun i ↦ cexp (-(2 * π * I * n26_m16_Q2 i))

/-- For every nonzero entry `C[i, j, c]`: `c² ≡ 7α_j² + 7β_i² − 5α_i² (mod 280)`. -/
theorem n26_m16_key : ∀ i : ℕ, i < 6 → ∀ j : ℕ, j < 2 → ∀ k : ℕ, k < 17 →
    m5_cAt i j (2 * (k : ℤ) + 1) = 0 ∨ (280 : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 -
      (7 * m5_alc j ^ 2 + 7 * m5_be i ^ 2 - 5 * m5_al i ^ 2) := by
  decide +kernel

/-- The entries: `m(z + 1)_{ij} = e(Q₁(j) − Q₂(i))·m(z)_{ij}`. -/
theorem n26_m16_m_add_one {i j : ℕ} (hi : i < 6) (hj : j < 2) (z : ℂ) :
    m5_m i j (z + 1) =
      cexp (-(2 * π * I * n26_m16_Q2 i)) * m5_m i j z * cexp (2 * π * I * n26_m16_Q1 j) := by
  rw [m5_m, m5_m, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [n26_m16_thetaSgn_add_one ⟨k, rfl⟩, n26_m16_eta_add_one]
  rcases n26_m16_key i hi j hj k (Finset.mem_range.1 hk) with h | ⟨n, hn⟩
  · rw [h]; simp
  · have hn' : (2 * (k : ℂ) + 1) ^ 2 - (7 * (m5_alc j : ℂ) ^ 2 + 7 * (m5_be i : ℂ) ^ 2 -
        5 * (m5_al i : ℂ) ^ 2) = 280 * n := by exact_mod_cast hn
    have he : cexp (2 * π * I * (((2 * k + 1 : ℤ) : ℂ) ^ 2 / 280)) =
        cexp (-(2 * π * I * n26_m16_Q2 i)) * cexp (2 * π * I * n26_m16_Q1 j) *
          cexp (2 * π * I / 24) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
      rw [n26_m16_Q1, n26_m16_Q2]
      push_cast
      linear_combination (2 * π * I / 280) * hn'
    rw [he]
    have h24 : cexp (2 * π * I / 24) ≠ 0 := Complex.exp_ne_zero _
    field_simp

/-- The `T`-relation of Observation M16: `m(z + 1) = D₂·m(z)·D₁⁻¹`. -/
theorem n26_m16_T (z : ℂ) : m5_mat (z + 1) = n26_m16_D2 * m5_mat z * n26_m16_D1⁻¹ := by
  have hinv : n26_m16_D1⁻¹ = Matrix.diagonal fun j : Fin 2 ↦ cexp (2 * π * I * n26_m16_Q1 j) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [n26_m16_D1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hinv, n26_m16_D2]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [m5_mat, Matrix.of_apply]
  exact n26_m16_m_add_one i.2 j.2 z

/-- **Observation M16** (v108): `m(z)·W₁ = W₂·m(−1/z)`, and `m(z + 1) = D₂·m(z)·D₁⁻¹`.

Scope: `z ∈ ℂ`, `Im z > 0`. `m(z) = C·ϑ(z)/η(z)` is `MockTheta.M5.m5_mat`, the theta form of the
matrix of v108 §0 item 1 (rows `(5,3), (5,1), (3,3), (3,1), (1,3), (1,1)`, columns
`(3,1), (1,1)`; see `MockTheta.M5.theorem119` for its relation to `𝒜*`, `ℬ*` of Theorems 116,
117 of v106), `W₁`, `W₂` are `m5_W1`, `m5_W2`, and `D_k = diag(e(−Q_k(a)))` with
`Q_k(a) = α²/(8p) − β²/(8p′)`, `p = 2k + 3`, `p′ = 2k + 1` are `n26_m16_D1`, `n26_m16_D2`
(`D₁⁻¹` is the matrix inverse). The first relation is Theorem 119 of v108
(`MockTheta.M5.theorem119`); the second is proved here from `ϑ_c(z + 1) = e(c²/280)ϑ_c(z)`,
`η(z + 1) = e(1/24)η(z)` and a kernel check of the exponents (`n26_m16_T`, which holds for every
`z ∈ ℂ` with the Lean definitions). The numerical statement of the observation (three points, 80
digits) is implied.

[formalises: v108 Observation M16] -/
theorem n26_observationM16 {z : ℂ} (hz : 0 < z.im) :
    m5_mat z * m5_W1 = m5_W2 * m5_mat (-1 / z) ∧
      m5_mat (z + 1) = n26_m16_D2 * m5_mat z * n26_m16_D1⁻¹ :=
  ⟨theorem119 hz, n26_m16_T z⟩

end MockTheta.N26
