module

public import MockTheta.N77R10Exp
public import QSeries.Analytic.AbelExpBound
import Mathlib.Tactic

/-!
# v281 Theorem 318 (2a): `β₋ = O(1)` at every even cusp

At `p = e(h/k)e^{−t}` with `k = 2m` even and `gcd(h, k) = 1` (so `h` odd), each false theta series
`Σ_j (−1)ʲp^{21j² + bj + c}` of `β₋` (`b` odd) has the coefficient `χ(j) = (−1)ʲζ^{21j²+bj+c}`,
`ζ = e(h/k)`, which is antiperiodic: `χ(j + m) = −χ(j)` (since `ζ^m = −1` and
`21(j + m)² + b(j + m) + c = (21j² + bj + c) + m(42j + 21m + b)`). Hence its partial sums are
bounded by `2m` (`QSeries.Analytic.norm_sum_range_le_of_antiperiodic`), and Abel summation against
`e^{−(21j²+bj+c)t}` (`QSeries.Analytic.norm_tsum_mul_cexp_le`) gives `‖·‖ ≤ 2m‖t‖/Re t`. So
`‖β₋‖ ≤ 4k/κ` in the sector `κ‖t‖ ≤ Re t` (`n77_r10_betaMinus_bdd`). (The pairing is by shifts of
`k/2`, not by consecutive terms modulo `2k` as in the text.)
-/

open Complex Finset QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

/-- `ζ^m = −1` for `ζ = e(h/(2m))`, `h` odd. -/
lemma n77_r10_zeta_half {h : ℤ} (hodd : h % 2 = 1) {m : ℕ} (hm : 0 < m) :
    qOf ((h : ℂ) / ((2 * m : ℕ) : ℂ)) ^ m = -1 := by
  rw [qOf_div_pow]
  obtain ⟨c, hc⟩ : ∃ c, h = 2 * c + 1 := ⟨h / 2, by omega⟩
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (((h * m : ℤ) : ℂ) / ((2 * m : ℕ) : ℂ)) = (c : ℂ) + 1 / 2 by
    rw [hc]; push_cast; field_simp, qOf_add, qOf_int, one_mul, qOf,
    show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]

/-- `(−1)^{j + m}(−1)^{42j + 21m + b} = −(−1)^j` for odd `b`. -/
lemma n77_r10_sign {b : ℕ} (hb : b % 2 = 1) (j m : ℕ) :
    (-1 : ℂ) ^ (j + m) * (-1) ^ (42 * j + 21 * m + b) = -(-1) ^ j := by
  rw [← pow_add]
  obtain ⟨b', hb'⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
  rw [show j + m + (42 * j + 21 * m + b) = j + 1 + 2 * (21 * j + 11 * m + b') by omega,
    pow_add, pow_add, pow_mul]
  simp

/-- One false theta series at the even cusp: summable, with `‖Σ‖ ≤ 2m‖t‖/Re t`. -/
theorem n77_r10_false_bdd {h : ℤ} (hodd : h % 2 = 1) {m : ℕ} (hm : 0 < m) {b c : ℕ}
    (hb : b % 2 = 1) {t : ℂ} (ht : 0 < t.re) :
    Summable (fun j : ℕ ↦ (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + b * j + c)) ∧
    ‖∑' j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + b * j + c)‖ ≤
      2 * m * (‖t‖ / t.re) := by
  set ζ := qOf ((h : ℂ) / ((2 * m : ℕ) : ℂ)) with hζ
  have hζn : ‖ζ‖ = 1 := by
    rw [hζ, show ((h : ℂ) / ((2 * m : ℕ) : ℂ)) = ((h / (2 * m : ℕ) : ℝ) : ℂ) by push_cast; ring,
      norm_qOf_ofReal]
  set f : ℕ → ℝ := fun j ↦ ((21 * j ^ 2 + b * j + c : ℕ) : ℝ) with hf
  set χ : ℕ → ℂ := fun j ↦ (-1) ^ j * ζ ^ (21 * j ^ 2 + b * j + c) with hχ
  have hterm : ∀ j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + b * j + c) =
      χ j * cexp (-(f j * t)) := fun j ↦ by
    rw [cuspQ_pow, ← hζ]; simp only [hχ, hf]; push_cast; ring
  simp only [hterm]
  have hχ1 : ∀ j, ‖χ j‖ ≤ 1 := fun j ↦ by simp [hχ, hζn]
  have hanti : ∀ j, χ (j + m) = -χ j := fun j ↦ by
    simp only [hχ]
    rw [show 21 * (j + m) ^ 2 + b * (j + m) + c =
      (21 * j ^ 2 + b * j + c) + m * (42 * j + 21 * m + b) by ring, pow_add ζ, pow_mul ζ,
      n77_r10_zeta_half hodd hm]
    linear_combination (ζ ^ (21 * j ^ 2 + b * j + c)) * n77_r10_sign hb j m
  have hmono : Monotone f := fun i j hij ↦ by
    simp only [hf]; exact_mod_cast (by gcongr : 21 * i ^ 2 + b * i + c ≤ 21 * j ^ 2 + b * j + c)
  have hsum : Summable fun j ↦ χ j * cexp (-(f j * t)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos (-t.re)).le
      (by rw [Real.exp_lt_one_iff]; linarith)) fun j ↦ ?_
    rw [norm_mul, Complex.norm_exp, ← Real.exp_nat_mul]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (hχ1 j)).trans (Real.exp_le_exp.2 ?_)
    have : (j : ℝ) ≤ f j := by
      have hj : j ≤ 21 * j ^ 2 + b * j + c := by nlinarith [Nat.le_self_pow two_ne_zero j]
      simp only [hf]; exact_mod_cast hj
    simp only [neg_re, Complex.re_ofReal_mul]
    nlinarith
  refine ⟨hsum, ?_⟩
  exact norm_tsum_mul_cexp_le (norm_sum_range_le_of_antiperiodic hanti hχ1) hmono
    (by simp [hf]) ht hsum

/-- **`β₋ = O(1)` at every even cusp** (v281 Theorem 318 (2a)): for `k ≥ 2` even,
`gcd(h, k) = 1`, `Re t > 0` and `κ‖t‖ ≤ Re t`: `‖β₋(e(h/k)e^{−t})‖ ≤ 4k/κ`. -/
theorem n77_r10_betaMinus_bdd (h : ℤ) {k : ℕ} (hk : 2 ∣ k) (hk0 : 0 < k)
    (hcop : Int.gcd h k = 1) {κ : ℝ} (hκ : 0 < κ) {t : ℂ} (ht : 0 < t.re)
    (hs : κ * ‖t‖ ≤ t.re) : ‖n74_n_β (-1) (cuspQ h k t)‖ ≤ 4 * k / κ := by
  have hodd := n77_r10_odd hcop hk
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  have hm : 0 < m := by omega
  have hH := (n77_r9_M21_analytic (n77_r10_norm_lt (h := h) (k := 2 * m) ht)).2.2.1
  obtain ⟨s1, b1⟩ := n77_r10_false_bdd hodd hm (b := 11) (c := 1) (by norm_num) ht
  obtain ⟨s2, b2⟩ := n77_r10_false_bdd hodd hm (b := 17) (c := 3) (by norm_num) ht
  obtain ⟨s3, b3⟩ := n77_r10_false_bdd hodd hm (b := 25) (c := 7) (by norm_num) ht
  obtain ⟨s4, b4⟩ := n77_r10_false_bdd hodd hm (b := 31) (c := 11) (by norm_num) ht
  have hS := ((s1.add s2).add s3).add s4
  have e : n74_n_β (-1) (cuspQ h (2 * m) t) =
      ∑' j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + 11 * j + 1) +
      ∑' j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + 17 * j + 3) +
      ∑' j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + 25 * j + 7) +
      ∑' j : ℕ, (-1 : ℂ) ^ j * cuspQ h (2 * m) t ^ (21 * j ^ 2 + 31 * j + 11) := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4]
    refine hH.unique ?_
    convert hS.hasSum using 1
    funext j; ring
  rw [e]
  have hρ : ‖t‖ / t.re ≤ 1 / κ := by
    rw [div_le_div_iff₀ ht hκ]; linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  calc _ ≤ 2 * m * (‖t‖ / t.re) + 2 * m * (‖t‖ / t.re) + 2 * m * (‖t‖ / t.re) +
        2 * m * (‖t‖ / t.re) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · simpa using b1
        · simpa using b2
        · simpa using b3
        · simpa using b4
    _ ≤ 4 * (2 * m) * (1 / κ) := by nlinarith [mul_le_mul_of_nonneg_left hρ hm0]
    _ = 4 * ((2 * m : ℕ) : ℝ) / κ := by push_cast; ring

end MockTheta.N77
