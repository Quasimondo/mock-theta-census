module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# `1/(q; q)_n`-series near `q = 1` and near a primitive cube root of unity

For `0 ≤ Q < 1`:

* `pow_choose_two_mul_le_qPochhammer`: `Q^{J(J−1)/2}·J!·(1 − Q)^J ≤ (Q; Q)_J`;
* `pow_sq_div_qPochhammer_le`: `Q^{J²}/(Q; Q)_J ≤ (Q/(1 − Q))^J/J!`;
* `tsum_pow_sq_div_qPochhammer_le`: hence `Σ_J Q^{J²}/(Q; Q)_J ≤ exp(Q/(1 − Q))`.

For a root `w` of `w² + w + 1 = 0` and real `a`: `‖1 − wa‖² = 1 + a + a²`
(`norm_sq_one_sub_mul_cubeRoot`); so for `q = ζr`, `ζ² + ζ + 1 = 0`, `0 ≤ r ≤ 1`, the factors
`1 − q^k` with `3 ∤ k` have modulus `≥ 1`, and a block of three factors has modulus
`≥ (1 + c + c²)(1 − c) = 1 − c³`, `c = r^{3j}`: `(r⁹; r⁹)_{⌊n/3⌋} ≤ ‖(q; q)_n‖`
(`qPochhammer_le_norm_cubeRoot`).

* `norm_tsum_div_qPochhammer_le`: if `(Q; Q)_{⌊n/m⌋} ≤ ‖(q; q)_n‖` for all `n`, with `‖q‖ = r < 1`
  and `Q = r^{m²}`, then every series `Σ_n d_n q^{e_n}/(q; q)_n` with `‖d_n‖ ≤ 1` and
  `e_n ≥ n²` converges absolutely and has modulus `≤ m·exp(Q/(1 − Q))`.

Source: the bound for `R₁` in the proof of the odd-root rule, addendum v3 §1 (d) of the mock
theta census, for the orders `m = 1` and `m = 3` (with exact block products instead of the
estimate `(1 − ct)^{mJ}`, and `Σ_J Q^{J²}/(Q; Q)_J ≤ exp(Q/(1 − Q))` instead of Euler's
`(−Q^{1/2}; Q)_∞`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory Nat

noncomputable section

namespace QSeries.Analytic

/-! ## Real bounds -/

lemma qPochhammer_self_pos {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) (n : ℕ) : 0 < (Q; Q)_n := by
  unfold qPochhammer
  refine prod_pos fun i _ ↦ ?_
  have : Q * Q ^ i < 1 := by
    rw [← pow_succ']; exact pow_lt_one₀ h0 h1 (by omega)
  linarith

lemma succ_mul_pow_le_one_sub {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) (J : ℕ) :
    (J + 1) * ((1 - Q) * Q ^ J) ≤ 1 - Q ^ (J + 1) := by
  have hg := geom_sum_mul_neg Q (J + 1)
  have hs : ∑ i ∈ range (J + 1), Q ^ J ≤ ∑ i ∈ range (J + 1), Q ^ i :=
    sum_le_sum fun i hi ↦ pow_le_pow_of_le_one h0 h1 (by simp at hi; omega)
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  push_cast at hs
  rw [← hg]
  nlinarith

/-- `Q^{J(J−1)/2}·J!·(1 − Q)^J ≤ (Q; Q)_J` for `0 ≤ Q < 1`. -/
theorem pow_choose_two_mul_le_qPochhammer {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) (J : ℕ) :
    Q ^ J.choose 2 * (J ! * (1 - Q) ^ J) ≤ (Q; Q)_J := by
  induction J with
  | zero => simp [qPochhammer]
  | succ J ih =>
    rw [qPochhammer_succ', Nat.choose_succ_succ, Nat.choose_one_right, Nat.factorial_succ]
    have h2 := succ_mul_pow_le_one_sub h0 h1.le J
    have e : Q ^ (J + J.choose 2) * (((J + 1) * J ! : ℕ) * (1 - Q) ^ (J + 1)) =
        (Q ^ J.choose 2 * (J ! * (1 - Q) ^ J)) * ((J + 1) * ((1 - Q) * Q ^ J)) := by
      push_cast; ring
    rw [e, show Q * Q ^ J = Q ^ (J + 1) by ring]
    exact mul_le_mul ih h2 (by have := pow_le_one₀ h0 h1.le (n := J); positivity)
      (qPochhammer_self_pos h0 h1 J).le

lemma choose_two_add_le_sq (J : ℕ) : J.choose 2 + J ≤ J ^ 2 := by
  have h := Nat.choose_two_right J
  have h2 : J.choose 2 * 2 ≤ J * (J - 1) := by rw [h]; exact Nat.div_mul_le_self _ _
  rcases J with _ | J
  · simp
  · simp only [Nat.add_sub_cancel] at h2
    nlinarith

/-- `Q^{J²}/(Q; Q)_J ≤ (Q/(1 − Q))^J/J!` for `0 ≤ Q < 1`. -/
theorem pow_sq_div_qPochhammer_le {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) (J : ℕ) :
    Q ^ (J ^ 2) / (Q; Q)_J ≤ (Q / (1 - Q)) ^ J / J ! := by
  have hP := qPochhammer_self_pos h0 h1 J
  have hQ1 : 0 < 1 - Q := by linarith
  have hf : (0 : ℝ) < J ! := by exact_mod_cast Nat.factorial_pos J
  rw [div_pow, div_div, div_le_div_iff₀ hP (by positivity)]
  have h2 := pow_choose_two_mul_le_qPochhammer h0 h1 J
  have h3 : Q ^ (J ^ 2) ≤ Q ^ J.choose 2 * Q ^ J := by
    rw [← pow_add]; exact pow_le_pow_of_le_one h0 h1.le (choose_two_add_le_sq J)
  calc Q ^ (J ^ 2) * ((1 - Q) ^ J * J !) ≤ Q ^ J.choose 2 * Q ^ J * ((1 - Q) ^ J * J !) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = Q ^ J * (Q ^ J.choose 2 * (J ! * (1 - Q) ^ J)) := by ring
    _ ≤ Q ^ J * (Q; Q)_J := mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 J)

/-- `Σ_{J<N} Q^{J²}/(Q; Q)_J ≤ exp(Q/(1 − Q))`. -/
theorem sum_pow_sq_div_qPochhammer_le {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) (N : ℕ) :
    ∑ J ∈ range N, Q ^ (J ^ 2) / (Q; Q)_J ≤ Real.exp (Q / (1 - Q)) := by
  have hx : 0 ≤ Q / (1 - Q) := div_nonneg h0 (by linarith)
  exact (sum_le_sum fun J _ ↦ pow_sq_div_qPochhammer_le h0 h1 J).trans
    (Real.sum_le_exp_of_nonneg hx N)

/-- `Σ_{n<mK} g(⌊n/m⌋) = m·Σ_{J<K} g(J)`. -/
lemma sum_range_mul_div {m : ℕ} (hm : 0 < m) (g : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range (m * K), g (n / m) = m * ∑ J ∈ range K, g J := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show m * (K + 1) = m * K + m by ring, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have : ∀ i ∈ range m, g ((m * K + i) / m) = g K := fun i hi ↦ by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (mem_range.1 hi), add_zero]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

/-- **Series with `1/(q; q)_n`**: if `‖q‖ = r < 1`, `Q = r^{m²}` and `(Q; Q)_{⌊n/m⌋} ≤ ‖(q; q)_n‖`
for all `n`, then `Σ_n d_n q^{e_n}/(q; q)_n` (`‖d_n‖ ≤ 1`, `e_n ≥ n²`) converges absolutely and
`‖Σ_n d_n q^{e_n}/(q; q)_n‖ ≤ m·exp(Q/(1 − Q))`. -/
theorem norm_tsum_div_qPochhammer_le {m : ℕ} (hm : 0 < m) {q : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hq : ‖q‖ = r)
    (hP : ∀ n, (r ^ (m ^ 2); r ^ (m ^ 2))_(n / m) ≤ ‖(q; q)_n‖) {d : ℕ → ℂ}
    (hd : ∀ n, ‖d n‖ ≤ 1) {e : ℕ → ℕ} (he : ∀ n, n ^ 2 ≤ e n) :
    Summable (fun n ↦ ‖d n * q ^ e n / (q; q)_n‖) ∧
      ‖∑' n, d n * q ^ e n / (q; q)_n‖ ≤ m * Real.exp (r ^ (m ^ 2) / (1 - r ^ (m ^ 2))) := by
  set Q := r ^ (m ^ 2) with hQdef
  have hQ0 : 0 ≤ Q := pow_nonneg hr0 _
  have hQ1 : Q < 1 := pow_lt_one₀ hr0 hr1 (by positivity)
  set g : ℕ → ℝ := fun J ↦ Q ^ (J ^ 2) / (Q; Q)_J with hg
  have hg0 : ∀ J, 0 ≤ g J := fun J ↦ div_nonneg (pow_nonneg hQ0 _)
    (qPochhammer_self_pos hQ0 hQ1 J).le
  have hterm : ∀ n, ‖d n * q ^ e n / (q; q)_n‖ ≤ g (n / m) := fun n ↦ by
    have hPn := qPochhammer_self_pos hQ0 hQ1 (n / m)
    have hPn' := hPn.trans_le (hP n)
    rw [norm_div, norm_mul, norm_pow, hq]
    have h1 : r ^ e n ≤ Q ^ ((n / m) ^ 2) := by
      rw [hQdef, ← pow_mul]
      refine pow_le_pow_of_le_one hr0 hr1.le ((?_ : m ^ 2 * (n / m) ^ 2 ≤ n ^ 2).trans (he n))
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.mul_div_le n m) 2
    calc ‖d n‖ * r ^ e n / ‖(q; q)_n‖ ≤ 1 * Q ^ ((n / m) ^ 2) / ‖(q; q)_n‖ :=
          div_le_div_of_nonneg_right (mul_le_mul (hd n) h1 (pow_nonneg hr0 _) zero_le_one)
            hPn'.le
      _ ≤ Q ^ ((n / m) ^ 2) / (Q; Q)_(n / m) := by
          rw [one_mul]; exact div_le_div_of_nonneg_left (pow_nonneg hQ0 _) hPn (hP n)
  have hsum : ∀ N, ∑ n ∈ range N, g (n / m) ≤ m * Real.exp (Q / (1 - Q)) := fun N ↦ by
    calc ∑ n ∈ range N, g (n / m) ≤ ∑ n ∈ range (m * N), g (n / m) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_mul_of_pos_left N hm))
            fun i _ _ ↦ hg0 _
      _ = m * ∑ J ∈ range N, g J := sum_range_mul_div hm g N
      _ ≤ m * Real.exp (Q / (1 - Q)) := mul_le_mul_of_nonneg_left
          (sum_pow_sq_div_qPochhammer_le hQ0 hQ1 N) (by positivity)
  have hs : Summable fun n ↦ g (n / m) :=
    summable_of_sum_range_le (fun n ↦ hg0 _) hsum
  have hS : Summable fun n ↦ ‖d n * q ^ e n / (q; q)_n‖ :=
    hs.of_nonneg_of_le (fun n ↦ norm_nonneg _) hterm
  refine ⟨hS, (norm_tsum_le_tsum_norm hS).trans ?_⟩
  exact (hS.tsum_le_tsum hterm hs).trans (Real.tsum_le_of_sum_range_le (fun n ↦ hg0 _) hsum)

/-! ## Cube roots of unity -/

lemma cubeRoot_re_im {w : ℂ} (hw : w ^ 2 + w + 1 = 0) : w.re = -(1 / 2) ∧ w.im ^ 2 = 3 / 4 := by
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [sq, add_re, mul_re, one_re, zero_re, add_im, mul_im, one_im, zero_im] at hre him
  have h2 : w.im * (2 * w.re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h | h
  · rw [h] at hre; nlinarith [sq_nonneg (w.re + 1 / 2)]
  · have : w.re = -(1 / 2) := by linarith
    refine ⟨this, ?_⟩
    rw [this] at hre; nlinarith

/-- `‖1 − wa‖² = 1 + a + a²` for `w² + w + 1 = 0`, `a ∈ ℝ`. -/
lemma norm_sq_one_sub_mul_cubeRoot {w : ℂ} (hw : w ^ 2 + w + 1 = 0) (a : ℝ) :
    ‖1 - w * a‖ ^ 2 = 1 + a + a ^ 2 := by
  obtain ⟨hr, hi⟩ := cubeRoot_re_im hw
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_im, one_im,
    mul_im, zero_add, zero_sub, hr]
  nlinarith [hi]

lemma one_le_norm_one_sub_mul_cubeRoot {w : ℂ} (hw : w ^ 2 + w + 1 = 0) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ ‖1 - w * a‖ := by
  have h := norm_sq_one_sub_mul_cubeRoot hw a
  nlinarith [norm_nonneg (1 - w * a)]

lemma cubeRoot_pow_three {w : ℂ} (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

lemma cubeRoot_sq {w : ℂ} (hw : w ^ 2 + w + 1 = 0) : (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by
  linear_combination (w ^ 2 - w + 1) * hw

section Cube

variable {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
include hζ hr0

omit hr0 in
/-- `(ζr)^{3j+i} = ζ^i r^{3j+i}`. -/
lemma cubeRoot_mul_pow (j i : ℕ) : (ζ * r) ^ (3 * j + i) = ζ ^ i * ((r ^ (3 * j + i) : ℝ) : ℂ) := by
  rw [mul_pow, pow_add ζ, pow_mul, cubeRoot_pow_three hζ, one_pow, one_mul]
  push_cast; ring

include hr1 in
/-- For `i ∈ {1, 2}`: `1 + c + c² ≤ ‖1 − (ζr)^{3j+i}‖²`, `c = r^{3j+3}`, and
`‖1 − (ζr)^{3j+i}‖ ≥ 1`. -/
lemma cubeRoot_factor (j i : ℕ) (hi : i = 1 ∨ i = 2) :
    1 + r ^ (3 * j + 3) + (r ^ (3 * j + 3)) ^ 2 ≤ ‖1 - (ζ * r) ^ (3 * j + i)‖ ^ 2 ∧
      1 ≤ ‖1 - (ζ * r) ^ (3 * j + i)‖ := by
  have hw : (ζ ^ i) ^ 2 + ζ ^ i + 1 = 0 := by
    rcases hi with rfl | rfl
    · simpa using hζ
    · exact cubeRoot_sq hζ
  have ha : 0 ≤ r ^ (3 * j + i) := pow_nonneg hr0 _
  rw [cubeRoot_mul_pow hζ]
  refine ⟨?_, one_le_norm_one_sub_mul_cubeRoot hw ha⟩
  rw [norm_sq_one_sub_mul_cubeRoot hw]
  have hc : r ^ (3 * j + 3) ≤ r ^ (3 * j + i) :=
    pow_le_pow_of_le_one hr0 hr1 (by rcases hi with rfl | rfl <;> omega)
  have hc0 : 0 ≤ r ^ (3 * j + 3) := pow_nonneg hr0 _
  nlinarith

omit hζ hr0 in
lemma qPochhammer_succ_self (q : ℂ) (n : ℕ) : (q; q)_(n + 1) = (q; q)_n * (1 - q ^ (n + 1)) := by
  rw [qPochhammer_succ', pow_succ']

include hr1 in
lemma qPochhammer_le_norm_cubeRoot_mul (J : ℕ) :
    (r ^ 9; r ^ 9)_J ≤ ‖(ζ * r; ζ * r)_(3 * J)‖ := by
  induction J with
  | zero => simp [qPochhammer]
  | succ J ih =>
    rw [show 3 * (J + 1) = 3 * J + 2 + 1 by ring, qPochhammer_succ_self,
      qPochhammer_succ_self, qPochhammer_succ_self, norm_mul, norm_mul, norm_mul,
      qPochhammer_succ']
    obtain ⟨h1, h1'⟩ := cubeRoot_factor hζ hr0 hr1 J 1 (Or.inl rfl)
    obtain ⟨h2, h2'⟩ := cubeRoot_factor hζ hr0 hr1 J 2 (Or.inr rfl)
    set c := r ^ (3 * J + 3) with hc
    have hc0 : 0 ≤ c := pow_nonneg hr0 _
    have hc1 : c ≤ 1 := pow_le_one₀ hr0 hr1
    have h3 : ‖1 - (ζ * r) ^ (3 * J + 2 + 1)‖ = 1 - c := by
      rw [show 3 * J + 2 + 1 = 3 * (J + 1) + 0 by ring, cubeRoot_mul_pow hζ, pow_zero,
        one_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
      · rw [hc]; ring_nf
      · have : r ^ (3 * (J + 1) + 0) ≤ 1 := pow_le_one₀ hr0 hr1
        linarith
    set x := ‖1 - (ζ * r) ^ (3 * J + 1)‖
    set y := ‖1 - (ζ * r) ^ (3 * J + 2)‖
    have hxy : 1 + c + c ^ 2 ≤ x * y := by
      have hs : 0 ≤ 1 + c + c ^ 2 := by positivity
      have : (1 + c + c ^ 2) ^ 2 ≤ (x * y) ^ 2 := by
        calc (1 + c + c ^ 2) ^ 2 = (1 + c + c ^ 2) * (1 + c + c ^ 2) := sq _
          _ ≤ x ^ 2 * y ^ 2 := mul_le_mul h1 h2 hs (by positivity)
          _ = (x * y) ^ 2 := (mul_pow x y 2).symm
      exact (pow_le_pow_iff_left₀ hs (by positivity) two_ne_zero).1 this
    have hQ : 1 - r ^ 9 * (r ^ 9) ^ J = (1 + c + c ^ 2) * (1 - c) := by
      rw [hc]; ring
    rw [hQ, h3]
    have hP0 : 0 ≤ (r ^ 9; r ^ 9)_J := by
      unfold qPochhammer
      refine prod_nonneg fun i _ ↦ ?_
      have h9 : r ^ 9 ≤ 1 := pow_le_one₀ hr0 hr1
      have : r ^ 9 * (r ^ 9) ^ i ≤ 1 := by
        rw [← pow_succ']; exact pow_le_one₀ (by positivity) h9
      linarith
    calc (r ^ 9; r ^ 9)_J * ((1 + c + c ^ 2) * (1 - c))
        ≤ ‖(ζ * r; ζ * r)_(3 * J)‖ * ((x * y) * (1 - c)) :=
          mul_le_mul ih (mul_le_mul_of_nonneg_right hxy (by linarith)) (by positivity)
            (norm_nonneg _)
      _ = _ := by ring

include hr1 in
/-- **`(q; q)_n` near a primitive cube root of unity**: for `ζ² + ζ + 1 = 0` and `0 ≤ r ≤ 1`,
`(r⁹; r⁹)_{⌊n/3⌋} ≤ ‖(ζr; ζr)_n‖`. -/
theorem qPochhammer_le_norm_cubeRoot (n : ℕ) :
    (r ^ 9; r ^ 9)_(n / 3) ≤ ‖(ζ * r; ζ * r)_n‖ := by
  have hn : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have h := qPochhammer_le_norm_cubeRoot_mul hζ hr0 hr1 (n / 3)
  set J := n / 3
  have hlt := Nat.mod_lt n (show 3 > 0 by norm_num)
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h0 | h0
  · rw [hn, h0, add_zero]; exact h
  · rw [hn, h0, qPochhammer_succ_self, norm_mul]
    exact h.trans (le_mul_of_one_le_right (norm_nonneg _)
      (cubeRoot_factor hζ hr0 hr1 J 1 (Or.inl rfl)).2)
  · rw [hn, h0, show 3 * J + 2 = 3 * J + 1 + 1 by ring, qPochhammer_succ_self,
      qPochhammer_succ_self, norm_mul, norm_mul]
    refine h.trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    exact one_le_mul_of_one_le_of_one_le (cubeRoot_factor hζ hr0 hr1 J 1 (Or.inl rfl)).2
      (by simpa using (cubeRoot_factor hζ hr0 hr1 J 2 (Or.inr rfl)).2)

end Cube

end QSeries.Analytic
