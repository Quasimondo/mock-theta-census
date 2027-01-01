module

public import MockTheta.N65BCorC
import Mathlib.Tactic

/-!
# The matrix identity of Theorem 28 (ii) of v36

Notation of v36 §2: `𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]` (`N26.n26_p4_S`),
`D = diag(ζ⁻¹¹, ζ)`, `ζ = e^{2πi/60}` (`n73a_D`), `D₁ = diag(e^{πi/120}, e^{49πi/120})`
(`n73a_D1`).

* `n73a_matrix`: `D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮` (checked exactly in v36, `e2_matrix.py`). The
  proof writes every entry through `ε = e^{πi/10}`: `s₂ = (ε − ε⁹)/2`, `s₁ = (ε³ − ε⁷)/2`,
  `√5 = 2(ε² − ε⁸) − 1`, and the products of the diagonal entries are `e^{−πi/4}` times powers
  of `ε`; the four entries are then polynomial identities modulo `Φ₂₀(ε) = 0`.
* `n73a_S_D1_S_D_S_D1`: the same in the form `𝒮·D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}` (with `𝒮² = 1`).
-/

@[expose] public section

open Complex Matrix
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N65

/-- `D = diag(e^{−2πi·11/60}, e^{2πi/60})` (v36 §2). -/
def n73a_D : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![cexp (-(2 * π * I * 11 / 60)), cexp (2 * π * I / 60)]

/-- `D₁ = diag(e^{πi/120}, e^{49πi/120})` (v36 §2). -/
def n73a_D1 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![cexp (π * I / 120), cexp (49 * π * I / 120)]

/-- `ε = e^{πi/10}`. -/
def n73a_eps : ℂ := cexp (π * I / 10)

theorem n73a_eps_pow (n : ℕ) : n73a_eps ^ n = cexp (n * (π * I / 10)) := by
  rw [n73a_eps, ← Complex.exp_nat_mul]

theorem n73a_eps10 : n73a_eps ^ 10 = -1 := by
  rw [n73a_eps_pow]
  push_cast
  rw [show (10 : ℂ) * (π * I / 10) = π * I by ring, Complex.exp_pi_mul_I]

theorem n73a_eps_phi :
    n73a_eps ^ 8 - n73a_eps ^ 6 + n73a_eps ^ 4 - n73a_eps ^ 2 + 1 = 0 := by
  have h2 : n73a_eps ^ 2 + 1 ≠ 0 := by
    intro h
    have hre : (n73a_eps ^ 2).re = Real.cos (π / 5) := by
      rw [n73a_eps_pow]
      push_cast
      rw [show (2 : ℂ) * (π * I / 10) = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hc : 0 < Real.cos (π / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have : (n73a_eps ^ 2).re = -1 := by
      rw [eq_neg_of_add_eq_zero_left h]; simp
    linarith
  have h := n73a_eps10
  have e : (n73a_eps ^ 2 + 1) * (n73a_eps ^ 8 - n73a_eps ^ 6 + n73a_eps ^ 4 - n73a_eps ^ 2 + 1)
      = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h' | h'
  · exact absurd h' h2
  · exact h'

theorem n73a_eps_inv : cexp (-(π * I / 10)) = -n73a_eps ^ 9 := by
  have h := n73a_eps10
  have h1 : cexp (-(π * I / 10)) * n73a_eps = 1 := by
    rw [n73a_eps, ← Complex.exp_add]; simp
  have hne : n73a_eps ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hne
  rw [h1]
  linear_combination h

/-- `2cos(nπ/10) = εⁿ + ε^{−n}`, in the form used below. -/
theorem n73a_cos (x : ℝ) : ((Real.cos x : ℝ) : ℂ) = (cexp (x * I) + cexp (-(x * I))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  congr 2
  ring_nf

theorem n73a_s2 : ((Real.sin (2 * π / 5) : ℝ) : ℂ) = (n73a_eps - n73a_eps ^ 9) / 2 := by
  rw [← Real.cos_pi_div_two_sub, show π / 2 - 2 * π / 5 = π / 10 by ring, n73a_cos]
  have e : ((π / 10 : ℝ) : ℂ) * I = π * I / 10 := by push_cast; ring
  rw [e, n73a_eps_inv, n73a_eps]; ring

theorem n73a_s1 : ((Real.sin (π / 5) : ℝ) : ℂ) = (n73a_eps ^ 3 - n73a_eps ^ 7) / 2 := by
  rw [← Real.cos_pi_div_two_sub, show π / 2 - π / 5 = 3 * π / 10 by ring, n73a_cos]
  have h := n73a_eps10
  have e1 : cexp (((3 * π / 10 : ℝ) : ℂ) * I) = n73a_eps ^ 3 := by
    rw [n73a_eps_pow]; push_cast; ring_nf
  have e2 : cexp (-(((3 * π / 10 : ℝ) : ℂ) * I)) = -n73a_eps ^ 7 := by
    have : cexp (-(((3 * π / 10 : ℝ) : ℂ) * I)) = cexp (-(π * I / 10)) ^ 3 := by
      rw [← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [this, n73a_eps_inv]
    linear_combination (-(n73a_eps ^ 17) + n73a_eps ^ 7) * h
  rw [e1, e2]; ring

theorem n73a_sqrt5 : ((√5 : ℝ) : ℂ) = 2 * (n73a_eps ^ 2 - n73a_eps ^ 8) - 1 := by
  have hc := Real.cos_pi_div_five
  have h5 : (√5 : ℝ) = 4 * Real.cos (π / 5) - 1 := by rw [hc]; ring
  rw [h5, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, n73a_cos]
  have h := n73a_eps10
  have e1 : cexp (((π / 5 : ℝ) : ℂ) * I) = n73a_eps ^ 2 := by
    rw [n73a_eps_pow]; push_cast; ring_nf
  have e2 : cexp (-(((π / 5 : ℝ) : ℂ) * I)) = -n73a_eps ^ 8 := by
    have : cexp (-(((π / 5 : ℝ) : ℂ) * I)) = cexp (-(π * I / 10)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [this, n73a_eps_inv]
    linear_combination (n73a_eps ^ 8) * h
  rw [e1, e2]; push_cast; ring

theorem n73a_prod (a b c d k p r : ℂ) :
    diagonal ![a, b] * (k • !![p, r; r, -p]) * diagonal ![c, d] * (k • !![p, r; r, -p]) *
      diagonal ![a, b] =
    !![k * k * (p * p * (a * a * c) + r * r * (a * a * d)),
        k * k * (p * r * (a * b * c) - r * p * (a * b * d));
      k * k * (r * p * (a * b * c) - p * r * (a * b * d)),
        k * k * (r * r * (b * b * c) + p * p * (b * b * d))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring

/-- The six products of diagonal entries, as `e^{−πi/4}` times powers of `ε`. -/
theorem n73a_exps :
    cexp (π * I / 120) * cexp (π * I / 120) * cexp (-(2 * π * I * 11 / 60)) =
      cexp (-(π * I / 4)) * -n73a_eps ^ 9 ∧
    cexp (π * I / 120) * cexp (π * I / 120) * cexp (2 * π * I / 60) =
      cexp (-(π * I / 4)) * n73a_eps ^ 3 ∧
    cexp (π * I / 120) * cexp (49 * π * I / 120) * cexp (-(2 * π * I * 11 / 60)) =
      cexp (-(π * I / 4)) * n73a_eps ^ 3 ∧
    cexp (π * I / 120) * cexp (49 * π * I / 120) * cexp (2 * π * I / 60) =
      cexp (-(π * I / 4)) * n73a_eps ^ 7 ∧
    cexp (49 * π * I / 120) * cexp (49 * π * I / 120) * cexp (-(2 * π * I * 11 / 60)) =
      cexp (-(π * I / 4)) * n73a_eps ^ 7 ∧
    cexp (49 * π * I / 120) * cexp (49 * π * I / 120) * cexp (2 * π * I / 60) =
      cexp (-(π * I / 4)) * -n73a_eps := by
  have hm : -n73a_eps = cexp (π * I / 10 + π * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, n73a_eps]; ring
  rw [← n73a_eps_inv, hm]
  simp only [n73a_eps_pow, ← Complex.exp_add]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- **The matrix identity** of v36 §2: `D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮`. -/
theorem n73a_matrix : n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n73a_D1 =
    cexp (-(π * I / 4)) • n26_p4_S := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := n73a_exps
  have hΦ := n73a_eps_phi
  have h5 := n73a_sqrt5
  have hk : ((2 / √5 : ℝ) : ℂ) * ((√5 : ℝ) : ℂ) = 2 := by
    have : (0 : ℝ) < √5 := by positivity
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ this.ne']; push_cast; ring
  have hr5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √5 := by positivity
    exact_mod_cast this.ne'
  unfold n73a_D1 n73a_D n26_p4_S
  rw [n73a_prod, e1, e2, e3, e4, e5, e6]
  set k := ((2 / √5 : ℝ) : ℂ)
  set r5 := ((√5 : ℝ) : ℂ)
  set E := cexp (-(π * I / 4))
  rw [n73a_s1, n73a_s2] at *
  set z := n73a_eps
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', smul_eq_mul]
  · have e : 2 * (((z - z ^ 9) / 2) * ((z - z ^ 9) / 2) * (-z ^ 9) +
        ((z ^ 3 - z ^ 7) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 3) = r5 * ((z - z ^ 9) / 2) := by
      rw [h5]
      linear_combination (-z ^ 19 / 2 - z ^ 17 / 2 + z ^ 11 + z ^ 9 - z ^ 5 - z ^ 3 / 2 +
        z / 2) * hΦ
    apply mul_left_cancel₀ hr5
    linear_combination (k * E * (((z - z ^ 9) / 2) * ((z - z ^ 9) / 2) * (-z ^ 9) +
        ((z ^ 3 - z ^ 7) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 3)) * hk + k * E * e
  · have e : 2 * (((z - z ^ 9) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 3 -
        ((z ^ 3 - z ^ 7) / 2) * ((z - z ^ 9) / 2) * z ^ 7) = r5 * ((z ^ 3 - z ^ 7) / 2) := by
      rw [h5]
      linear_combination (-z ^ 15 / 2 - z ^ 13 / 2 + z ^ 11 + z ^ 9 - z ^ 7 - z ^ 5 / 2 +
        z ^ 3 / 2) * hΦ
    apply mul_left_cancel₀ hr5
    linear_combination (k * E * (((z - z ^ 9) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 3 -
        ((z ^ 3 - z ^ 7) / 2) * ((z - z ^ 9) / 2) * z ^ 7)) * hk + k * E * e
  · have e : 2 * (((z ^ 3 - z ^ 7) / 2) * ((z - z ^ 9) / 2) * z ^ 3 -
        ((z - z ^ 9) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 7) = r5 * ((z ^ 3 - z ^ 7) / 2) := by
      rw [h5]
      linear_combination (-z ^ 15 / 2 - z ^ 13 / 2 + z ^ 11 + z ^ 9 - z ^ 7 - z ^ 5 / 2 +
        z ^ 3 / 2) * hΦ
    apply mul_left_cancel₀ hr5
    linear_combination (k * E * (((z ^ 3 - z ^ 7) / 2) * ((z - z ^ 9) / 2) * z ^ 3 -
        ((z - z ^ 9) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 7)) * hk + k * E * e
  · have e : 2 * (((z ^ 3 - z ^ 7) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 7 +
        ((z - z ^ 9) / 2) * ((z - z ^ 9) / 2) * (-z)) = r5 * (-((z - z ^ 9) / 2)) := by
      rw [h5]
      linear_combination (z ^ 13 / 2 - z ^ 9 / 2 + z ^ 5 / 2 - z / 2) * hΦ
    apply mul_left_cancel₀ hr5
    linear_combination (k * E * (((z ^ 3 - z ^ 7) / 2) * ((z ^ 3 - z ^ 7) / 2) * z ^ 7 +
        ((z - z ^ 9) / 2) * ((z - z ^ 9) / 2) * (-z))) * hk + k * E * e

/-- `𝒮·D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}` (the form of (FA) of v51 without the characters). -/
theorem n73a_S_D1_S_D_S_D1 :
    n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n73a_D1 =
      cexp (-(π * I / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hS : n26_p4_S * n26_p4_S = 1 := by
    ext i j
    have := congrFun (n65b_S_mulVec_S (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single, Pi.single_apply] at this
    simpa [Matrix.one_apply, eq_comm] using this
  have h := n73a_matrix
  calc n26_p4_S * n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n73a_D1
      = n26_p4_S * (n73a_D1 * n26_p4_S * n73a_D * n26_p4_S * n73a_D1) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, hS]

end MockTheta.N73

end
