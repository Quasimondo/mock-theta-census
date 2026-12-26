module

public import MockTheta.N77H8M71
import Mathlib.Tactic

/-!
# `V_3°`, `V_5°` at `e(−1/N)`, `N` odd, and `4Ψ°V_e°` for `e = 3, 5`

With `c_n(k) = (−1)^n q^{n² + kn}/(1 + q^n)` (`e = 2k − 1`), `c_n(k) + c_n(k + 1) =
(−1)^n q^{n² + kn}`, so `V_k° + V_{k+1}° = 2 + G_k`, `G_k = Σ_{n=1}^{N}(−1)^nζ^{n² + kn}`
(`n77_c9_V_add`). At `ζ = e(−1/N)`, `N` odd: `|G_1| ≤ 40N^{1/2} + 3` (the terms are
`e(1/(4N))(−1)^n e(−(n + ½)²/N)`, symmetric under `n ↦ N − 1 − n`, and the half sums are
`O(N^{1/2})` by `n77_ll_S_le`), and `|G_2| ≤ 3` (the terms with `n ≤ N − 2` cancel under
`n ↦ N − 2 − n`). With `V_{±1}° = ∓N/2 + O(N^{1/2})` (`n77_h8_Vo_size`, `n77_h8_Vo1_size`):
`V_3° = −N/2 + O(N^{1/2})`, `V_5° = N/2 + O(N^{1/2})`, and
`4Ψ°V_e° = −(−1)^{(e+1)/2}·2NΨ°(1 + O(N^{−1/2}))` for `e = 3, 5` (`n77_c9_prod_rel35`).
-/

@[expose] public section

open Finset Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75

lemma n77_c9_zeta_prim {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (n77_ll_zeta N) N := by
  rw [n77_ll_zeta, Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp N hN.ne').inv

lemma n77_c9_one_add_zpow_ne {N : ℕ} (hN : Odd N) (n : ℤ) : 1 + n77_ll_zeta N ^ n ≠ 0 := by
  have hp := n77_c9_zeta_prim hN.pos
  intro h
  have h1 : n77_ll_zeta N ^ n = -1 := by linear_combination h
  have h2 : n77_ll_zeta N ^ (2 * n) = 1 := by rw [mul_comm, zpow_mul, h1]; norm_num
  rw [hp.zpow_eq_one_iff_dvd] at h2
  have h3 : (N : ℤ) ∣ n := by
    have hc : IsCoprime (N : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Int.gcd (N : ℤ) 2 = Nat.gcd N 2 := rfl
      rw [this, Nat.Coprime.gcd_eq_one]
      exact hN.coprime_two_right
    exact hc.dvd_of_dvd_mul_left h2
  have h4 : n77_ll_zeta N ^ n = 1 := (hp.zpow_eq_one_iff_dvd n).2 h3
  rw [h4] at h1; norm_num at h1

/-- `V_k° + V_{k+1}° = 2 + Σ_{r<N}(−1)^{r+1}ζ^{(r+1)² + k(r+1)}`. -/
lemma n77_c9_V_add {N : ℕ} (hN : Odd N) (k : ℤ) :
    rk_Vo (n77_ll_zeta N) N k + rk_Vo (n77_ll_zeta N) N (k + 1) =
      2 + ∑ r ∈ range N, (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
        n77_ll_zeta N ^ (((r + 1 : ℕ) : ℤ) ^ 2 + k * ((r + 1 : ℕ) : ℤ)) := by
  have hz0 : n77_ll_zeta N ≠ 0 := Complex.exp_ne_zero _
  rw [rk_Vo, rk_Vo, show (1 : ℂ) + ∑ r ∈ range N, rk_cz (n77_ll_zeta N) k (r + 1) +
    (1 + ∑ r ∈ range N, rk_cz (n77_ll_zeta N) (k + 1) (r + 1)) =
    2 + ∑ r ∈ range N, (rk_cz (n77_ll_zeta N) k (r + 1) + rk_cz (n77_ll_zeta N) (k + 1) (r + 1))
    by rw [sum_add_distrib]; ring]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  have hne := n77_c9_one_add_zpow_ne hN ((r : ℤ) + 1)
  rw [rk_cz, rk_cz, show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring]
  rw [show ((r : ℤ) + 1) ^ 2 + (k + 1) * ((r : ℤ) + 1) =
    (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1)) + ((r : ℤ) + 1) by ring,
    zpow_add₀ hz0 (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1)) ((r : ℤ) + 1)]
  generalize n77_ll_zeta N ^ (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1)) = a
  generalize n77_ll_zeta N ^ ((r : ℤ) + 1) = x at hne ⊢
  field_simp

/-- The term `(−1)^n ζ^{n² + kn}` in natural powers, as one exponential. -/
lemma n77_c9_term_exp (N n : ℕ) (k : ℕ) :
    (-1 : ℂ) ^ ((n : ℕ) : ℤ) * n77_ll_zeta N ^ (((n : ℕ) : ℤ) ^ 2 + (k : ℤ) * ((n : ℕ) : ℤ)) =
      cexp (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + k * n) / N) := by
  rw [show ((n : ℤ)) ^ 2 + (k : ℤ) * (n : ℤ) = ((n ^ 2 + k * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_natCast, n77_ll_pow_neg_one, n77_ll_zeta, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n77_c9_norm_term (N n k : ℕ) :
    ‖cexp (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + k * n) / N)‖ = 1 := by
  rw [show π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + k * n) / N =
    ((π * n - 2 * π * ((n : ℝ) ^ 2 + k * n) / N : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Periodicity: two exponents differing by `2πi·m` give the same value. -/
lemma n77_c9_exp_eq {a b : ℂ} (m : ℤ) (h : a = b + m * (2 * π * I)) : cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `|G_2| ≤ 3`. -/
lemma n77_c9_G2 (M : ℕ) :
    ‖∑ r ∈ range (2 * M + 1), (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
        n77_ll_zeta (2 * M + 1) ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 2 * ((r + 1 : ℕ) : ℤ))‖ ≤ 3 := by
  set N := 2 * M + 1 with hN
  have hN0 : (N : ℂ) ≠ 0 := by rw [hN]; norm_cast
  set g : ℕ → ℂ := fun n ↦ cexp (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + (2 : ℕ) * n) / N)
  have hg : ∀ r : ℕ, (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
      n77_ll_zeta N ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 2 * ((r + 1 : ℕ) : ℤ)) = g (r + 1) := by
    intro r; have := n77_c9_term_exp N (r + 1) 2; push_cast at this ⊢; rw [this]
    simp only [g]; push_cast; ring_nf
  simp_rw [hg]
  -- cancellation in `n ≤ N − 2`
  have hcan : ∑ n ∈ range (2 * M), g n = 0 := by
    have hrefl : ∀ n < 2 * M, g (2 * M - 1 - n) = -g n := by
      intro n hn
      simp only [g]
      rw [show -cexp (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + (2 : ℕ) * n) / N) =
        cexp (π * I + (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + (2 : ℕ) * n) / N)) by
        rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring]
      refine n77_c9_exp_eq (-((M : ℤ) - n)) ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hN]
      have h0 : (2 * (M : ℂ) + 1) ≠ 0 := by norm_cast
      push_cast
      field_simp
      ring
    have h := sum_range_reflect g (2 * M)
    have h2 : ∑ n ∈ range (2 * M), g (2 * M - 1 - n) = -∑ n ∈ range (2 * M), g n := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun n hn ↦ hrefl n (mem_range.1 hn)
    rw [h2] at h
    linear_combination -h / 2
  have hsplit : ∑ r ∈ range N, g (r + 1) =
      ∑ n ∈ range (2 * M), g n + g (2 * M) + g (2 * M + 1) - g 0 := by
    have := sum_range_succ' g N
    rw [hN, sum_range_succ, sum_range_succ] at this
    rw [hN]; linear_combination -this
  rw [hsplit, hcan, zero_add]
  have n1 : ∀ n, ‖g n‖ = 1 := fun n ↦ n77_c9_norm_term N n 2
  calc ‖g (2 * M) + g (2 * M + 1) - g 0‖ ≤ ‖g (2 * M)‖ + ‖g (2 * M + 1)‖ + ‖g 0‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ = 3 := by rw [n1, n1, n1]; norm_num

/-- `|G_1| ≤ 40N^{1/2} + 3` for `N = 2M + 1 ≥ 3`. -/
lemma n77_c9_G1 (M : ℕ) (hM : 1 ≤ M) :
    ‖∑ r ∈ range (2 * M + 1), (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
        n77_ll_zeta (2 * M + 1) ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 1 * ((r + 1 : ℕ) : ℤ))‖ ≤
      40 * Real.sqrt (2 * M + 1 : ℕ) + 3 := by
  set N := 2 * M + 1 with hN
  have hN0 : (N : ℂ) ≠ 0 := by rw [hN]; norm_cast
  set f : ℕ → ℂ := fun n ↦ cexp (π * I * n - 2 * π * I * ((n : ℂ) ^ 2 + (1 : ℕ) * n) / N)
  have hf : ∀ r : ℕ, (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
      n77_ll_zeta N ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 1 * ((r + 1 : ℕ) : ℤ)) = f (r + 1) := by
    intro r; have := n77_c9_term_exp N (r + 1) 1; push_cast at this ⊢; rw [this]
    simp only [f]; push_cast; ring_nf
  simp_rw [hf]
  -- `f n = e(1/(4N))·a_n`
  set c := cexp (2 * π * I / (4 * N))
  have hfa : ∀ n, f n = c * n77_ll_ga M n := by
    intro n
    simp only [f, c, n77_ll_ga, n77_ll_pow_neg_one, n77_ll_u]
    rw [← hN, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  have hc : ‖c‖ = 1 := by
    simp only [c]
    rw [show 2 * π * I / (4 * N) = ((2 * π / (4 * N) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- symmetry `f (N − 1 − n) = f n`
  have hrefl : ∀ n < M, f (2 * M - n) = f n := by
    intro n hn
    simp only [f]
    refine n77_c9_exp_eq (-((M : ℤ) - n)) ?_
    rw [Nat.cast_sub (by omega), hN]
    have h0 : (2 * (M : ℂ) + 1) ≠ 0 := by norm_cast
    push_cast
    field_simp
    ring
  have hsum : ∑ n ∈ range N, f n = 2 * ∑ n ∈ range M, f n + f M := by
    rw [hN, show 2 * M + 1 = M + 1 + M by ring, sum_range_add, sum_range_succ]
    have : ∑ n ∈ range M, f (M + 1 + n) = ∑ n ∈ range M, f n := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun n hn ↦ ?_
      have hn' := mem_range.1 hn
      rw [show M + 1 + (M - 1 - n) = 2 * M - n by omega, hrefl n hn']
    rw [this]; ring
  have hsplit : ∑ r ∈ range N, f (r + 1) = ∑ n ∈ range N, f n + f N - f 0 := by
    have := sum_range_succ' f N
    rw [sum_range_succ] at this
    linear_combination -this
  have hS := n77_ll_S_le M M hM le_rfl
  have hfm : ‖∑ n ∈ range M, f n‖ ≤ 20 * Real.sqrt (2 * M + 1 : ℕ) := by
    simp_rw [hfa]; rw [← mul_sum, norm_mul, hc, one_mul]; exact hS
  have n1 : ∀ n, ‖f n‖ = 1 := fun n ↦ n77_c9_norm_term N n 1
  rw [hsplit, hsum]
  calc ‖2 * ∑ n ∈ range M, f n + f M + f N - f 0‖ ≤
        2 * ‖∑ n ∈ range M, f n‖ + ‖f M‖ + ‖f N‖ + ‖f 0‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_two]
    _ ≤ 2 * (20 * Real.sqrt (2 * M + 1 : ℕ)) + 1 + 1 + 1 := by
        rw [n1, n1, n1]; gcongr
    _ = 40 * Real.sqrt (2 * M + 1 : ℕ) + 3 := by ring

/-- `V_3°(e(−1/N)) = −N/2 + O(N^{1/2})` and `V_5°(e(−1/N)) = N/2 + O(N^{1/2})`, `N = 2M + 1 ≥ 257`
(`e = 2k − 1`, `k = 2, 3`). -/
theorem n77_c9_Vo35_size (M : ℕ) (hM : 128 ≤ M) :
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 2 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      110 * Real.sqrt (2 * M + 1 : ℕ) ∧
    ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 3 - ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
      115 * Real.sqrt (2 * M + 1 : ℕ) := by
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * M + 1 : ℕ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; push_cast
    linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  have h12 := n77_c9_V_add hodd 1
  have h23 := n77_c9_V_add hodd 2
  have hG1 := n77_c9_G1 M (by omega)
  have hG2 := n77_c9_G2 M
  have hV1 := n77_h8_Vo1_size M hM
  norm_num at h12 h23
  set V1 := rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1
  set V2 := rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 2
  set V3 := rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 3
  set G1 := ∑ r ∈ range (2 * M + 1), (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
    n77_ll_zeta (2 * M + 1) ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 1 * ((r + 1 : ℕ) : ℤ))
  set G2 := ∑ r ∈ range (2 * M + 1), (-1 : ℂ) ^ ((r + 1 : ℕ) : ℤ) *
    n77_ll_zeta (2 * M + 1) ^ (((r + 1 : ℕ) : ℤ) ^ 2 + 2 * ((r + 1 : ℕ) : ℤ))
  have e12 : V1 + V2 = 2 + G1 := by rw [h12]; simp [G1]
  have e23 : V2 + V3 = 2 + G2 := by rw [h23]; norm_num [G2]
  set H : ℂ := ((2 * M + 1 : ℕ) : ℂ) / 2
  have hb2 : ‖V2 + H‖ ≤ 110 * Real.sqrt (2 * M + 1 : ℕ) := by
    have e : V2 + H = 2 + G1 - (V1 - H) := by linear_combination e12
    rw [e]
    calc ‖2 + G1 - (V1 - H)‖ ≤ ‖(2 : ℂ)‖ + ‖G1‖ + ‖V1 - H‖ := by
          refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ 2 + (40 * Real.sqrt (2 * M + 1 : ℕ) + 3) + 65 * Real.sqrt (2 * M + 1 : ℕ) := by
          rw [Complex.norm_two]; gcongr
      _ ≤ 110 * Real.sqrt (2 * M + 1 : ℕ) := by linarith
  refine ⟨hb2, ?_⟩
  have e : V3 - H = 2 + G2 - (V2 + H) := by linear_combination e23
  rw [e]
  calc ‖2 + G2 - (V2 + H)‖ ≤ ‖(2 : ℂ)‖ + ‖G2‖ + ‖V2 + H‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ 2 + 3 + 110 * Real.sqrt (2 * M + 1 : ℕ) := by rw [Complex.norm_two]; gcongr
    _ ≤ 115 * Real.sqrt (2 * M + 1 : ℕ) := by linarith

/-- **v187 Observation M72 at odd `N`, `e = 3, 5`**: `|4Ψ°V_3° + 2NΨ°| ≤ (220/N^{1/2})·|2NΨ°|` and
`|4Ψ°V_5° − 2NΨ°| ≤ (230/N^{1/2})·|2NΨ°|` at `e(−1/N)`, `N = 2M + 1 ≥ 257`. -/
theorem n77_c9_prod_rel35 (M : ℕ) (hM : 128 ≤ M) :
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 2 +
        2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
      220 / √((2 * M + 1 : ℕ) : ℝ) *
        ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 3 -
        2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
      230 / √((2 * M + 1 : ℕ) : ℝ) *
        ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ := by
  set N := 2 * M + 1 with hNdef
  set P := n75_Psi (n77_ll_zeta N)
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; positivity
  have hs0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  have hnorm : ‖2 * (N : ℂ) * P‖ = 2 * N * ‖P‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]; norm_num
  obtain ⟨h0, h1⟩ := n77_c9_Vo35_size M hM
  rw [← hNdef] at h0 h1
  have hP := norm_nonneg P
  constructor
  · rw [show 4 * P * rk_Vo (n77_ll_zeta N) N 2 + 2 * (N : ℂ) * P =
      4 * P * (rk_Vo (n77_ll_zeta N) N 2 + (N : ℂ) / 2) by ring, norm_mul, norm_mul, hnorm,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have e : 220 / √(N : ℝ) * (2 * N * ‖P‖) = 4 * ‖P‖ * (110 * √(N : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
      linear_combination (-440 * ‖P‖) * hss
    rw [e]
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  · rw [show 4 * P * rk_Vo (n77_ll_zeta N) N 3 - 2 * (N : ℂ) * P =
      4 * P * (rk_Vo (n77_ll_zeta N) N 3 - (N : ℂ) / 2) by ring, norm_mul, norm_mul, hnorm,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have e : 230 / √(N : ℝ) * (2 * N * ‖P‖) = 4 * ‖P‖ * (115 * √(N : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
      linear_combination (-460 * ‖P‖) * hss
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end MockTheta.N77
