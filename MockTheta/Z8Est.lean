module

public import MockTheta.Z8Sum
import Mathlib.Tactic

/-!
# v231 Theorem 241 at `z = 1`: the error terms

With `T = m²t ≤ 1/400` and the bound `|F(w)| ≤ K e^{(π²/60 − (T Re w − X*)² /2 + 2(T Im w)²)/T}`
(`z8_bound_F`): the block `j = 0` is `O(1)` (`z8_norm_F0`), the tail `j ≥ J`, `JT ≥ 2`, is
`O(1)` (`z8_tail`), the midpoint errors sum to `O(T^{1/2}e^{π²/(60T)})` (`z8_mid_sum`), and the
integral over `|Tx − X*| ≥ 1/5`, `x ≤ 3/T`, is `O(T e^{π²/(60T)})` (`z8_side`).
-/

@[expose] public section

open Complex Finset Metric Set
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 QSeries.Analytic

/-- The hypothesis shape of `z8_bound_F`. -/
def z8_HB (m : ℕ) (ζ : ℂ) (K t₁ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ w : ℂ, 0 ≤ w.re → (m : ℝ) ^ 2 * t * |w.im| ≤ 1 →
    ‖z8_F m ζ t w‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * w.re - z8_Xs) ^ 2 / 2 +
      2 * ((m : ℝ) ^ 2 * t * w.im) ^ 2) / ((m : ℝ) ^ 2 * t))

lemma z8_bound_real {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hb : z8_HB m ζ K t₁) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ t₁) {x : ℝ} (hx : 0 ≤ x) :
    ‖z8_F m ζ t x‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * x - z8_Xs) ^ 2 / 2) /
      ((m : ℝ) ^ 2 * t)) := by
  have := hb t ht ht1 (x : ℂ) (by simpa using hx) (by simp)
  simpa using this

lemma z8_bound_nat {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hb : z8_HB m ζ K t₁) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ t₁) (n : ℕ) :
    ‖z8_F m ζ t n‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * n - z8_Xs) ^ 2 / 2) /
      ((m : ℝ) ^ 2 * t)) := by
  have := z8_bound_real hb ht ht1 (Nat.cast_nonneg n)
  simpa using this

lemma z8_exp_split (a b T : ℝ) :
    Real.exp ((a - b) / T) = Real.exp (a / T) * Real.exp (-(b / T)) := by
  rw [← Real.exp_add]; congr 1; ring

/-- `F` is continuous on `x ≥ 0`. -/
lemma z8_contAt_F {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousAt (fun x : ℝ ↦ z8_F m ζ t x) x := by
  have hmem : (x : ℂ) ∈ z8_Om m := by
    change -(1 / (2 * (m : ℝ))) < (x : ℂ).re
    rw [ofReal_re]
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ))
    ((z8_differentiableOn_F hm hζ ht).differentiableAt
      ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt Complex.continuous_ofReal.continuousAt

lemma z8_ii {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ z8_F m ζ t x) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have : 0 ≤ x := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  exact (z8_contAt_F hm hζ ht this).continuousWithinAt

lemma z8_norm_pochN {q : ℂ} (hq : ‖q‖ ≤ 1) (n : ℕ) : ‖pochN q n‖ ≤ 2 ^ n := by
  induction n with
  | zero => simp [pochN]
  | succ n ih =>
    have : ‖1 + q ^ (n + 1)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have := pow_le_one₀ (norm_nonneg q) hq (n := n + 1)
      linarith
    rw [pochN, prod_range_succ, ← pochN, norm_mul]
    calc ‖pochN q n‖ * ‖1 + q ^ (n + 1)‖ ≤ 2 ^ n * 2 := by gcongr
      _ = 2 ^ (n + 1) := (pow_succ _ _).symm

/-- The block `j = 0`. -/
lemma z8_norm_F0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t) :
    ‖z8_F m ζ t ((0 : ℕ) : ℂ)‖ ≤ m * 2 ^ m := by
  have hq := (z8_norm_q hodd.pos hζ ht).le
  rw [z8_F]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r ∈ range m, ‖z8_f m ζ t r ((0 : ℕ) : ℂ)‖ ≤ 2 ^ m := fun r hr ↦ by
    have hr' := mem_range.1 hr
    rw [z8_f_nat hodd hζ ht hr' 0, zero_mul, zero_add, norm_mul, norm_pow]
    calc ‖ζ * cexp (-(t : ℂ))‖ ^ (r * (r + 1) / 2) * ‖pochN (ζ * cexp (-(t : ℂ))) r‖ ≤
          1 * 2 ^ r := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hq
          · exact z8_norm_pochN hq r
      _ ≤ 2 ^ m := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hr'.le
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- The tail `j ≥ J` with `JT ≥ 2`. -/
theorem z8_tail {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hK : 0 < K) (hb : z8_HB m ζ K t₁) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t₁) (hT0 : 0 < (m : ℝ) ^ 2 * t) {J : ℕ}
    (hJ : 2 ≤ (m : ℝ) ^ 2 * t * J) :
    ‖∑' j : ℕ, z8_F m ζ t ((j + J : ℕ) : ℂ)‖ ≤ K / (1 - Real.exp (-(1 / 4))) := by
  have hr0 : 0 ≤ Real.exp (-(1 / 4)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left K
  rw [← div_eq_mul_inv] at hg
  refine tsum_of_norm_bounded hg fun j ↦ ?_
  refine (z8_bound_nat hb ht ht1 (j + J)).trans ?_
  gcongr K * ?_
  rw [← Real.exp_nat_mul]
  gcongr
  set T := (m : ℝ) ^ 2 * t
  have hXs := z8_Xs_bounds
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set u := T * ((j + J : ℕ) : ℝ) with hu
  have hTj : 0 ≤ T * j := by positivity
  have hu2 : 2 + T * j ≤ u := by rw [hu]; push_cast; nlinarith
  rw [div_le_iff₀ hT0]
  have h1 : (u - 1 / 2) ^ 2 ≤ (u - z8_Xs) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have h2 : π ^ 2 < 10 := by nlinarith
  nlinarith

/-- The midpoint errors over `1 ≤ j ≤ N`, `N ≤ 3/T`. -/
theorem z8_mid_sum {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {K t₁ : ℝ}
    (hK : 0 < K) (hb : z8_HB m ζ K t₁) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁)
    (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {N : ℕ} (hN : (N : ℝ) ≤ 3 / ((m : ℝ) ^ 2 * t)) :
    ∑ i ∈ range N, ‖(∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2, z8_F m ζ t x) -
      z8_F m ζ t ((i + 1 : ℕ) : ℂ)‖ ≤
      (24576 * (K * Real.exp 1) + 2 * (K * Real.exp 7) * (1 + Real.exp 1)) *
        √((m : ℝ) ^ 2 * t) * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) := by
  have hm := hodd.pos
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT0 : 0 < T := by positivity
  set s := √T with hsd
  have hs0 : 0 < s := Real.sqrt_pos.2 hT0
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0.le
  have hs1 : s ≤ 1 / 20 := by
    rw [hsd, show (1 / 20 : ℝ) = √(1 / 400) by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  set E := Real.exp (π ^ 2 / 60 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set A := 4 * (K * Real.exp 1) * Real.exp ((π ^ 2 / 60 - 1 / 32) / T) with hA
  set B : ℕ → ℝ := fun j ↦ T * (K * Real.exp 7) * E *
    Real.exp (-(s * |(j : ℝ) - z8_Xs / T|)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ by simp only [hB]; positivity
  have hb' := hb
  have hterm : ∀ i ∈ range N, ‖(∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2,
      z8_F m ζ t x) - z8_F m ζ t ((i + 1 : ℕ) : ℂ)‖ ≤ A + B (i + 1) := fun i _ ↦ by
    have e1 : ((i : ℕ) : ℝ) + 1 / 2 = ((i + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; ring
    rw [e1]
    by_cases h : T * ((i + 1 : ℕ) : ℝ) ≤ 1 / 8
    · exact (z8_mid_A hodd hζ hK hb' ht ht1 hT (Nat.le_add_left 1 i) h).trans
        (le_add_of_nonneg_right (hB0 _))
    · exact (z8_mid_B hodd hζ hK hb' ht ht1 hT (le_of_lt (not_le.1 h))).trans
        (le_add_of_nonneg_left hA0)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  -- the `A` part
  have hAb : (N : ℝ) * A ≤ 24576 * (K * Real.exp 1) * s * E := by
    have h1 : Real.exp ((π ^ 2 / 60 - 1 / 32) / T) ≤ E * (2 * T ^ 2 / (1 / 32) ^ 2) := by
      rw [z8_exp_split]; gcongr; exact exp_neg_div_le (by norm_num) hT0
    have hTs : T ≤ s := by nlinarith
    calc (N : ℝ) * A ≤ 3 / T * (4 * (K * Real.exp 1) * (E * (2 * T ^ 2 / (1 / 32) ^ 2))) :=
          mul_le_mul hN (by rw [hA]; gcongr) hA0 (by positivity)
      _ = 24576 * (K * Real.exp 1) * T * E := by field_simp; ring
      _ ≤ _ := by gcongr
  -- the `B` part
  have hBb : ∑ i ∈ range N, B (i + 1) ≤ 2 * (K * Real.exp 7) * (1 + Real.exp 1) * s * E := by
    have h1 : ∑ i ∈ range N, B (i + 1) ≤ ∑ j ∈ range (N + 1), B j := by
      rw [sum_range_succ']; linarith [hB0 0]
    have h2 : ∑ j ∈ range (N + 1), B j = T * (K * Real.exp 7) * E *
        ∑ j ∈ range (N + 1), Real.exp (-(s * |(j : ℝ) - z8_Xs / T|)) := by
      rw [mul_sum]
    have h3 := sum_exp_neg_abs_le hs0
      (div_nonneg (show (0 : ℝ) ≤ z8_Xs by linarith [z8_Xs_bounds.1]) hT0.le) (N + 1)
    have h4 : (1 + Real.exp s) / (1 - Real.exp (-s)) ≤ (1 + Real.exp 1) * (1 + 1 / s) := by
      have h4a : 1 + Real.exp s ≤ 1 + Real.exp 1 := by gcongr; linarith
      have h4c : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have hpos : 0 ≤ 1 / (1 - Real.exp (-s)) := one_div_nonneg.2 (by linarith)
      rw [div_eq_mul_one_div]
      exact mul_le_mul h4a (one_div_one_sub_exp_neg_le hs0) hpos (by positivity)
    have h5 : T * (1 + 1 / s) ≤ 2 * s := by
      rw [← hs2]; field_simp; nlinarith
    calc ∑ i ∈ range N, B (i + 1) ≤ T * (K * Real.exp 7) * E *
          ((1 + Real.exp 1) * (1 + 1 / s)) := by
          refine h1.trans ?_; rw [h2]; gcongr; exact h3.trans h4
      _ = (K * Real.exp 7) * E * (1 + Real.exp 1) * (T * (1 + 1 / s)) := by ring
      _ ≤ (K * Real.exp 7) * E * (1 + Real.exp 1) * (2 * s) := by gcongr
      _ = _ := by ring
  nlinarith [hAb, hBb]

/-- The integral over a range where `|Tx − X*| ≥ 1/5`. -/
theorem z8_side {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hK : 0 < K) (hb : z8_HB m ζ K t₁) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t₁) (hT0 : 0 < (m : ℝ) ^ 2 * t) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hgap : ∀ x ∈ Icc a c, 1 / 5 ≤ |(m : ℝ) ^ 2 * t * x - z8_Xs|) :
    ‖∫ x in a..c, z8_F m ζ t x‖ ≤
      (c - a) * (K * Real.exp ((π ^ 2 / 60 - 1 / 50) / ((m : ℝ) ^ 2 * t))) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c)
    (C := K * Real.exp ((π ^ 2 / 60 - 1 / 50) / ((m : ℝ) ^ 2 * t)))
    (f := fun x : ℝ ↦ z8_F m ζ t x) fun x hx ↦ by
      rw [uIoc_of_le hac] at hx
      have hx' : x ∈ Icc a c := Ioc_subset_Icc_self hx
      refine (z8_bound_real hb ht ht1 (ha.trans hx'.1)).trans ?_
      gcongr K * Real.exp (?_ / _)
      · have := hgap x hx'
        have : (1 / 5 : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2 * t * x - z8_Xs) ^ 2 := by
          have h := pow_le_pow_left₀ (by norm_num) this 2
          rwa [sq_abs] at h
        linarith
  rw [abs_of_nonneg (by linarith)] at this
  linarith

end MockTheta.Z8
