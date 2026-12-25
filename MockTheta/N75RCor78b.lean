module

public import MockTheta.N75RCor78
public import MockTheta.N48T228
import Mathlib.Tactic

/-!
# v216 Corollary 78: `d₀` is the leading coefficient of Theorem 228

The constants `𝔠_k` of Lemma P264 (a) in the formalisation of Theorem 228 (`N48.n48_cc264`,
written with `e^{q₀(w₀)}`) are the constants `𝔠(ω², ω^k)` of the recipe (`n75_c1_frc`, principal
powers), and `b_{k,0} = 1 = c_0`, so the `d₀` of Theorem 228 (`N44.n44_d3 … 0`) is the `d₀` of
Corollary 78 (`n75_r_d0_T228`); its square and its decimal value follow (`n75_r_T228_d0`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V216 MockTheta.N44 MockTheta.N48

lemma n75_r_om_eq : V216.om = n75_c1_om := rfl

lemma n75_r_gam0 (r : ℕ) : n48_gam 3 r 0 = 1 / 2 - (r : ℂ) / 3 := by
  simp [n48_gam]; ring

lemma n75_r_sqrt_M : ((√(1 / (1 + Real.goldenRatio / 2)) : ℝ) : ℂ) = n75_c1_M := by
  have hp : 0 < 1 + Real.goldenRatio / 2 := by linarith [Real.goldenRatio_pos]
  rw [n75_c1_M, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hp.le, Real.sqrt_eq_rpow, one_div,
    Real.inv_rpow hp.le, ← Real.rpow_neg hp.le]

/-- `𝔠_k` of Theorem 228 is the recipe constant `𝔠(ω², ω^k)`. -/
lemma n75_r_cc_eq (k : Fin 3) :
    n48_cc264 k = n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 k) n75_c1_u78 := by
  have hk : (k : ℕ) < 3 := k.isLt
  rw [n48_cc264, n48_dK_eq, n75_c1_frc, n75_c1_Phi78 k hk, neg_neg, n75_r_sqrt_M]
  have hM : n75_c1_M = (1 + n75_c1_A ^ 3 / 2) ^ (-(1 / 2) : ℂ) := by
    rw [n75_c1_M, n75_c1_A_cube]; push_cast; ring_nf
  rw [hM]
  congr 2
  · rw [n48_du0, n75_c1_u78]; congr 1; push_cast
    ring
  · simp only [n48_qc, n75_r_gam0, n48_Lc, sum_range_succ, sum_range_zero, zero_add,
      prod_range_succ, prod_range_zero, one_mul, n75_r_om_eq]
    have hY : ∀ r : ℕ, r < 3 → 1 - n75_c1_w78 k * (n75_c1_om ^ 2) ^ r ≠ 0 := by
      intro r _
      rw [n75_c1_w78_mul]
      exact n75_c1_Y_ne _ (Nat.mod_lt _ (by norm_num))
    have e : ∀ r : ℕ, (n75_c1_om ^ (k : ℕ) * ((Real.goldenRatio ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) *
        (n75_c1_om ^ 2) ^ r = n75_c1_w78 k * (n75_c1_om ^ 2) ^ r := fun r ↦ rfl
    rw [e 0, e 1, e 2, cpow_def_of_ne_zero (hY 0 (by norm_num)),
      cpow_def_of_ne_zero (hY 1 (by norm_num)), cpow_def_of_ne_zero (hY 2 (by norm_num)),
      ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring

/-- The `d₀` of Theorem 228 (`n44_d3 n48_cc264 n48_b264 0`) is the `d₀` of Corollary 78. -/
theorem n75_r_d0_T228 : n44_d3 n48_cc264 n48_b264 0 = n75_c1_d78 0 := by
  rw [n44_d3, n75_c1_d78, Fin.sum_univ_three, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero, zero_add]
  simp only [n48_b264_zero, n75_c1_rec_zero, mul_one, n75_r_cc_eq]
  simp [a3, n75_c1_a78, n75_r_om_eq]

/-- Corollary 78 for the leading coefficient of Theorem 228 (`N48.n48_T228`):
`d₀² = 3/2 − √5/10 + i(√3/2 + √15/10)`, `Re d₀ > 0`, `d₀ = 1.2379918 + 0.5061922i`. -/
theorem n75_r_T228_d0 :
    n44_d3 n48_cc264 n48_b264 0 ^ 2 = 3 / 2 - ((Real.sqrt 5 : ℝ) : ℂ) / 10 +
      I * (((Real.sqrt 3 : ℝ) : ℂ) / 2 + ((Real.sqrt 15 : ℝ) : ℂ) / 10) ∧
    0 < (n44_d3 n48_cc264 n48_b264 0).re ∧
    |(n44_d3 n48_cc264 n48_b264 0).re - 1.2379918| < 5e-8 ∧
    |(n44_d3 n48_cc264 n48_b264 0).im - 0.5061922| < 5e-8 := by
  rw [n75_r_d0_T228]
  exact ⟨n75_c1_cor78.1, n75_r_d0_re_pos, n75_r_d0_dec⟩

end MockTheta.N75
