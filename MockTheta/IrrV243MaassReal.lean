module

public import MockTheta.IrrMaassReal
public import MockTheta.IrrPadeA
import Mathlib.Tactic

/-!
# v243 Theorem 261 (e): the real side at depth `k`

For `0 < x ≤ 1/2`, `Q = x²`, `a = −xˢ` (`s ∈ {3, 4}`) and `1 ≤ k`, with `z_k = x Q^k ≤ 1/8`:

* `x^{E}/64 ≤ |W_k R_M(z_k)| ≤ 64 x^{E}`, `E = E_s(M, k) = 2M² + 4Mk + 4M + sk + 1`: the terms of
  `R_M(z_k)` decrease at least by the factor `1/6` (the paper's ratio `25/84`), so
  `T_0 ≤ R_M ≤ (6/5) T_0`, and `|W_k| = x^{(s−2)k} (−x^{5−s}; x²)_k` with the product in `[1, 3]`;
* `|B_{M,k}| ≤ 768 (M + 1)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V243

open MockTheta.V239

/-- `E_s(M, k) = 2M² + 4Mk + 4M + sk + 1`. -/
def mk243_E (s M k : ℕ) : ℕ := 2 * M ^ 2 + 4 * M * k + 4 * M + s * k + 1

/-- `x^{E_s(M,k)}/64 ≤ |W_k R_M(z_k)| ≤ 64 x^{E_s(M,k)}` for `k ≥ 1`.
[formalises: v243 Theorem 261 (e, remainder)] -/
theorem mk243_WA_RA_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {s M k : ℕ}
    (hs : s = 3 ∨ s = 4) (hk : 1 ≤ k) :
    x ^ mk243_E s M k / 64 ≤
        |WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k)| ∧
      |WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k)| ≤
        64 * x ^ mk243_E s M k := by
  have hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m :=
    fun Q b' _ _ hm ↦ rA_eq Q b' hm
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQ1 : x ^ 2 ≤ 1 / 2 := by linarith
  have hb : -(x ^ (s - 2)) ≤ 0 := neg_nonpos.2 (pow_nonneg hx0.le _)
  rw [← re_Qb_eq x (by omega : 2 ≤ s)]
  set z := x * (x ^ 2) ^ k
  have hz0 : 0 ≤ z := by positivity
  have hz : z ≤ 1 / 8 := by
    have : (x ^ 2) ^ k ≤ x ^ 2 := pow_le_of_le_one hQ0 (by linarith) (by omega)
    calc z ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
      _ ≤ 1 / 2 * (1 / 4) := by gcongr
      _ ≤ 1 / 8 := by norm_num
  obtain ⟨hR1, hR2⟩ := re_RA_bounds hQ0 hQ hb hr M hz0 hz
  -- `W_k`
  have hW := re_WA_eq (x ^ 2) x (x ^ (5 - s)) (x ^ (s - 2)) (fun i ↦ by
    rcases hs with rfl | rfl <;> norm_num <;> ring) k
  set P := apoch (-(x ^ (5 - s))) (x ^ 2) 0 k
  have hP1 : 1 ≤ P := re_apoch_ge_one (neg_nonpos.2 (pow_nonneg hx0.le _)) hQ0 0 k
  have hP3 : P ≤ 3 := re_apoch_le_three (pow_nonneg hx0.le _) hQ0 hQ
    (by rw [pow_zero, mul_one]; exact re_pow_small hx0 hx (by omega)) k
  -- `T_0`
  set F := apoch (-(x ^ (s - 2))) (x ^ 2) 0 M * qc (x ^ 2) (M + 1) * qc (x ^ 2) M /
    apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1)
  set core := (x ^ 2) ^ (M * (M + 1)) * z ^ (2 * M + 1)
  have hT : re_TA (x ^ 2) (-(x ^ (s - 2))) M z 0 = F * core := by
    simp only [re_TA, F, core, add_zero, zero_add, qc]; ring
  have hcore : 0 ≤ core := by positivity
  have hA1 := re_apoch_ge_one hb hQ0 0 M
  have hA3 : apoch (-(x ^ (s - 2))) (x ^ 2) 0 M ≤ 3 := re_apoch_le_three (pow_nonneg hx0.le _) hQ0
    hQ (by rw [pow_zero, mul_one]; exact re_pow_small hx0 hx (by omega)) M
  have hD1 := re_apoch_ge_one (re_Qb_nonpos hQ0 hb) hQ0 M (M + 1)
  have hD3 : apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1) ≤ 3 := by
    rw [mul_neg]
    refine re_apoch_le_three (by positivity) hQ0 hQ ?_ (M + 1)
    have h1 : (x ^ 2) ^ M ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    have h2 : x ^ 2 * x ^ (s - 2) ≤ 1 / 2 := by
      have := re_pow_small hx0 hx (n := s - 2) (by omega)
      nlinarith [pow_nonneg hx0.le (s - 2)]
    nlinarith [pow_nonneg hQ0 M, mul_nonneg hQ0 (pow_nonneg hx0.le (s - 2))]
  have hq1 := qc_ge hQ0 hQ1 (M + 1)
  have hq2 := qc_ge hQ0 hQ1 M
  have hq1' := poch_le_one' hQ0 hQ1 1 (M + 1)
  have hq2' := poch_le_one' hQ0 hQ1 1 M
  have hDpos : 0 < apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1) := by linarith
  have hF1 : 1 / 48 ≤ F := by
    simp only [F]
    rw [le_div_iff₀ hDpos]
    have : 1 / 16 ≤ qc (x ^ 2) (M + 1) * qc (x ^ 2) M := by nlinarith
    nlinarith
  have hF3 : F ≤ 3 := by
    simp only [F]
    rw [div_le_iff₀ hDpos]
    have : qc (x ^ 2) (M + 1) * qc (x ^ 2) M ≤ 1 := by
      unfold qc at *; nlinarith
    have : 0 ≤ qc (x ^ 2) (M + 1) * qc (x ^ 2) M := mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- the exponent
  have hexp : x ^ ((s - 2) * k) * core = x ^ mk243_E s M k := by
    simp only [core, z]
    rcases hs with rfl | rfl <;> simp only [mk243_E] <;> ring
  have hWabs : |WA (x ^ 2) x (-(x ^ (s - 2))) k| = x ^ ((s - 2) * k) * P := by
    rw [hW, abs_mul, abs_pow, abs_neg, abs_of_nonneg (pow_nonneg hx0.le _),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ P), ← pow_mul]
  have hRpos : 0 ≤ RA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z := by
    rw [hT] at hR1; nlinarith
  set R := RA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z
  set A := x ^ ((s - 2) * k)
  rw [abs_mul, hWabs, abs_of_nonneg hRpos]
  rw [hT] at hR1 hR2
  have hxe : 0 ≤ A := pow_nonneg hx0.le _
  have hFc1 : core / 48 ≤ F * core := by nlinarith
  have hFc3 : F * core ≤ 3 * core := mul_le_mul_of_nonneg_right hF3 hcore
  have hPR1 : core / 48 ≤ P * R := by nlinarith
  have hPR3 : P * R ≤ 54 / 5 * core := by nlinarith
  have hl := mul_le_mul_of_nonneg_left hPR1 hxe
  have hu := mul_le_mul_of_nonneg_left hPR3 hxe
  have hE : 0 ≤ A * core := by rw [hexp]; exact pow_nonneg hx0.le _
  rw [← hexp]
  constructor
  · calc A * core / 64 ≤ A * (core / 48) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_left hE (by norm_num) (by norm_num)
      _ ≤ A * P * R := by rw [mul_assoc]; exact hl
  · calc A * P * R = A * (P * R) := by ring
      _ ≤ A * (54 / 5 * core) := hu
      _ = 54 / 5 * (A * core) := by ring
      _ ≤ 64 * (A * core) := by linarith

/-- `|B_{M,k}| ≤ 768 (M + 1)` at `Q = x²`, `a = −xˢ`.
[formalises: v243 Theorem 261 (e, denominator size)] -/
theorem mk243_abs_BA_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {s : ℕ} (M k : ℕ) :
    |BA (x ^ 2) x (-(x ^ (s - 2))) M k| ≤ 768 * (M + 1) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQa : |x ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg hQ0]; linarith
  obtain ⟨hV0, hV1⟩ := re_VA_bounds hx0 hx (-(x ^ (s - 2))) k
  set z := x * (x ^ 2) ^ k
  have hz : |z| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : (x ^ 2) ^ k ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith
  have hc : x ^ 2 * x ^ (s - 2) ≤ 1 / 2 := by
    have : x ^ (s - 2) ≤ 1 := pow_le_one₀ hx0.le (by linarith)
    nlinarith [pow_nonneg hx0.le (s - 2)]
  have he : ∀ j ∈ range (M + 1),
      |eA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M j * z ^ j| ≤ 768 := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_pow, eA, abs_mul]
    have h1 := abs_eP_le hQa hj'
    have h2 := re_apoch_ge_one (re_Qb_nonpos hQ0 (neg_nonpos.2 (pow_nonneg hx0.le (s - 2)))) hQ0 0
      (2 * M - j)
    have h3 : apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 (2 * M - j) ≤ 3 := by
      rw [mul_neg]
      exact re_apoch_le_three (by positivity) hQ0 hQ (by rw [pow_zero, mul_one]; exact hc) _
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 _)]
    calc |eP (x ^ 2) M j| * apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 (2 * M - j) * |z| ^ j
        ≤ 256 * 3 * 1 := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg z) hz
      _ = 768 := by norm_num
  have hQA : |QA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z| ≤ 768 * (M + 1) := by
    unfold QA
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [BA, abs_mul, abs_of_nonneg hV0]
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  nlinarith [abs_nonneg (QA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z)]

end MockTheta.V243
