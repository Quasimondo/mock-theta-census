module

public import QSeries.Analytic.QPochhammerHolo
public import MockTheta.N55DEven
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v166 Lemma P160 (a): `G(z) = 1 + z·Σ_{i≥0} (−q)^i (z; q)_i`, and `|G(z)| ≤ 9/t` at `q = −e^{−t}`

`G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q; q)_m` (v166). For every complex `q` with `|q| < 1` and every
complex `z`: `G(z) = G̃(z) = 1 + z·Σ_i (−q)^i (z; q)_i`. Both sides satisfy
`F(z) + (1 − z)F(zq) = 2`; the difference `D` has `D(z) = (−1)^n (z; q)_n D(zq^n)` and
`|D(w)| ≤ K|w|` near `0`, so `D = 0`. At `q = −e^{−t}`, `0 < t ≤ 1`, pairs of factors of
`(z; q)_i` for real `|z| ≤ 1` are `(1 − w)(1 + we^{−t}) ∈ [0, 1 + t]`, which gives `|G(z)| ≤ 9/t`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N55

/-- `G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q; q)_m`. -/
def n55d_G (q z : ℂ) : ℂ := ∑' m : ℕ, z ^ m * q ^ m.choose 2 / qPochhammer (-q) q m

/-- The terms of `G`. -/
def n55d_Gterm (q z : ℂ) (m : ℕ) : ℂ := z ^ m * q ^ m.choose 2 / qPochhammer (-q) q m

/-- `H(z) = Σ_{i≥0} (−q)^i (z; q)_i`, so that `G̃(z) = 1 + z·H(z)`. -/
def n55d_H (q z : ℂ) : ℂ := ∑' i : ℕ, (-q) ^ i * qPochhammer z q i

variable {q : ℂ}

lemma n55d_norm_one_add_pow_ge (hq : ‖q‖ < 1) (k : ℕ) : 1 - ‖q‖ ≤ ‖1 + q ^ (k + 1)‖ := by
  have h1 : ‖q ^ (k + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
  have := norm_sub_norm_le (1 : ℂ) (-(q ^ (k + 1)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith

lemma n55d_negPoch_ne (hq : ‖q‖ < 1) (m : ℕ) : qPochhammer (-q) q m ≠ 0 := by
  rw [n55d_negPoch_eq, prod_ne_zero_iff]
  intro k _ h
  have := n55d_norm_one_add_pow_ge hq k
  rw [h, norm_zero] at this
  linarith

lemma n55d_Gterm_succ (hq : ‖q‖ < 1) (z : ℂ) (m : ℕ) :
    n55d_Gterm q z (m + 1) = n55d_Gterm q z m * (z * q ^ m / (1 + q ^ (m + 1))) := by
  have h1 : (1 : ℂ) + q ^ (m + 1) ≠ 0 := by
    intro h; have := n55d_norm_one_add_pow_ge hq m; rw [h, norm_zero] at this; linarith
  have h2 := n55d_negPoch_ne hq m
  have hp : qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
    rw [qPochhammer_succ', pow_succ]; ring
  rw [n55d_Gterm, n55d_Gterm, hp, show (m + 1).choose 2 = m.choose 2 + m by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]]
  field_simp
  ring

lemma n55d_summable_norm_Gterm (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun m ↦ ‖n55d_Gterm q z m‖ := by
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have ht : Tendsto (fun m : ℕ ↦ ‖z‖ * ‖q‖ ^ m / (1 - ‖q‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul
      ‖z‖).div_const (1 - ‖q‖)
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
  rw [norm_norm, norm_norm, n55d_Gterm_succ hq, norm_mul]
  have hr : ‖z * q ^ m / (1 + q ^ (m + 1))‖ ≤ ‖z‖ * ‖q‖ ^ m / (1 - ‖q‖) := by
    rw [norm_div, norm_mul, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) h1q (n55d_norm_one_add_pow_ge hq m)
  calc ‖n55d_Gterm q z m‖ * ‖z * q ^ m / (1 + q ^ (m + 1))‖
      ≤ ‖n55d_Gterm q z m‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left (hr.trans hm) (norm_nonneg _)
    _ = _ := by ring

lemma n55d_summable_Gterm (hq : ‖q‖ < 1) (z : ℂ) : Summable (n55d_Gterm q z) :=
  (n55d_summable_norm_Gterm hq z).of_norm

lemma n55d_G_eq_tsum (z : ℂ) : n55d_G q z = ∑' m, n55d_Gterm q z m := rfl

/-- `G(z) + (1 − z)G(zq) = 2` (Lemma P159 (i) of v166). -/
lemma n55d_G_feq (hq : ‖q‖ < 1) (z : ℂ) : n55d_G q z + (1 - z) * n55d_G q (z * q) = 2 := by
  have s1 := n55d_summable_Gterm hq z
  have s2 := n55d_summable_Gterm hq (z * q)
  have key : n55d_G q z + n55d_G q (z * q) = 2 + z * n55d_G q (z * q) := by
    rw [n55d_G_eq_tsum, n55d_G_eq_tsum, ← s1.tsum_add s2, (s1.add s2).tsum_eq_zero_add,
      ← tsum_mul_left]
    congr 1
    · simp [n55d_Gterm, qPochhammer_zero]; norm_num
    · refine tsum_congr fun m ↦ ?_
      have h2 := n55d_negPoch_ne hq m
      have hp : qPochhammer (-q) q (m + 1) = qPochhammer (-q) q m * (1 + q ^ (m + 1)) := by
        rw [qPochhammer_succ', pow_succ]; ring
      have h1 : (1 : ℂ) + q ^ (m + 1) ≠ 0 := by
        intro h; have := n55d_norm_one_add_pow_ge hq m; rw [h, norm_zero] at this; linarith
      simp only [n55d_Gterm]
      rw [hp, Nat.choose_succ_succ', Nat.choose_one_right, pow_add, mul_pow, mul_pow]
      field_simp
      ring
  linear_combination key

lemma n55d_summable_H (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun i : ℕ ↦ (-q) ^ i * qPochhammer z q i := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ Real.exp (‖z‖ / (1 - ‖q‖)) * ‖q‖ ^ i)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _) fun i ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_qPochhammer_le z hq i) (by positivity)

lemma n55d_norm_H_le (hq : ‖q‖ < 1) (z : ℂ) :
    ‖n55d_H q z‖ ≤ Real.exp (‖z‖ / (1 - ‖q‖)) / (1 - ‖q‖) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  refine (norm_tsum_le_tsum_norm (n55d_summable_H hq z).norm).trans ?_
  calc ∑' i : ℕ, ‖(-q) ^ i * qPochhammer z q i‖
      ≤ ∑' i : ℕ, Real.exp (‖z‖ / (1 - ‖q‖)) * ‖q‖ ^ i := by
        refine (n55d_summable_H hq z).norm.tsum_le_tsum (fun i ↦ ?_) (hg.mul_left _)
        rw [norm_mul, norm_pow, norm_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_qPochhammer_le z hq i) (by positivity)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]; field_simp

/-- `H(z) = 1 − q(1 − z)H(zq)`. -/
lemma n55d_H_feq (hq : ‖q‖ < 1) (z : ℂ) : n55d_H q z = 1 - q * (1 - z) * n55d_H q (z * q) := by
  rw [n55d_H, (n55d_summable_H hq z).tsum_eq_zero_add, n55d_H, ← tsum_mul_left]
  simp only [pow_zero, qPochhammer_zero, mul_one]
  rw [sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [qPochhammer_succ, pow_succ]; ring

/-- `G̃(z) + (1 − z)G̃(zq) = 2` for `G̃ = 1 + z·H`. -/
lemma n55d_Gt_feq (hq : ‖q‖ < 1) (z : ℂ) :
    (1 + z * n55d_H q z) + (1 - z) * (1 + z * q * n55d_H q (z * q)) = 2 := by
  rw [n55d_H_feq hq z]; ring

/-- **G = G̃.** -/
theorem n55d_G_eq (hq : ‖q‖ < 1) (z : ℂ) : n55d_G q z = 1 + z * n55d_H q z := by
  set D : ℂ → ℂ := fun w ↦ n55d_G q w - (1 + w * n55d_H q w) with hD
  have hDfeq : ∀ w, D w = -((1 - w) * D (w * q)) := fun w ↦ by
    have h1 := n55d_G_feq hq w
    have h2 := n55d_Gt_feq hq w
    simp only [hD]
    linear_combination h1 - h2
  have hiter : ∀ n : ℕ, ∀ w, D w = (-1) ^ n * qPochhammer w q n * D (w * q ^ n) := by
    intro n
    induction n with
    | zero => intro w; simp [qPochhammer_zero]
    | succ n ih =>
      intro w
      rw [hDfeq w, ih (w * q), qPochhammer_succ, pow_succ, pow_succ', mul_assoc w q]
      ring
  -- `|D(w)| ≤ K|w|` for `|w| ≤ 1`
  set S := ∑' m : ℕ, ‖n55d_Gterm q 1 (m + 1)‖ with hS
  set K := S + Real.exp (1 / (1 - ‖q‖)) / (1 - ‖q‖) with hK
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have hDsmall : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖D w‖ ≤ K * ‖w‖ := by
    intro w hw
    have hsG : Summable fun m ↦ ‖n55d_Gterm q 1 (m + 1)‖ :=
      (n55d_summable_norm_Gterm hq 1).comp_injective (add_left_injective 1)
    have hG1 : ‖n55d_G q w - 1‖ ≤ S * ‖w‖ := by
      rw [n55d_G_eq_tsum, (n55d_summable_Gterm hq w).tsum_eq_zero_add]
      simp only [n55d_Gterm, pow_zero, Nat.choose_zero_succ, qPochhammer_zero, div_one,
        mul_one, add_sub_cancel_left]
      have hterm : ∀ m : ℕ, ‖w ^ (m + 1) * q ^ (m + 1).choose 2 / qPochhammer (-q) q (m + 1)‖
          ≤ ‖w‖ * ‖n55d_Gterm q 1 (m + 1)‖ := fun m ↦ by
        rw [n55d_Gterm, one_pow, one_mul, norm_div, norm_mul, norm_pow, norm_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_of_le_one (norm_nonneg _) hw (by omega)
      have hsum : Summable fun m : ℕ ↦
          ‖w ^ (m + 1) * q ^ (m + 1).choose 2 / qPochhammer (-q) q (m + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsG.mul_left _)
      refine (norm_tsum_le_tsum_norm hsum).trans ?_
      refine (hsum.tsum_le_tsum hterm (hsG.mul_left _)).trans ?_
      rw [tsum_mul_left, mul_comm]
    have hH : ‖w * n55d_H q w‖ ≤ Real.exp (1 / (1 - ‖q‖)) / (1 - ‖q‖) * ‖w‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((n55d_norm_H_le hq w).trans ?_) (norm_nonneg _)
      gcongr
    have e : D w = (n55d_G q w - 1) - w * n55d_H q w := by simp only [hD]; ring
    rw [e, hK, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hG1 hH)
  have hK0 : 0 ≤ K := by
    rw [hK]; have : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
    positivity
  set E := Real.exp (‖z‖ / (1 - ‖q‖)) with hE
  have hlim : Tendsto (fun n : ℕ ↦ E * K * ‖z‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (E * K * ‖z‖)
  have h2 : Tendsto (fun n : ℕ ↦ ‖z‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z‖
  have hev : ∀ᶠ n : ℕ in atTop, ‖D z‖ ≤ E * K * ‖z‖ * ‖q‖ ^ n := by
    filter_upwards [h2.eventually (eventually_le_nhds one_pos)] with n hn
    rw [hiter n z, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hw : ‖z * q ^ n‖ ≤ 1 := by rw [norm_mul, norm_pow]; exact hn
    calc ‖qPochhammer z q n‖ * ‖D (z * q ^ n)‖ ≤ E * (K * ‖z * q ^ n‖) :=
          mul_le_mul (norm_qPochhammer_le z hq n) (hDsmall _ hw) (norm_nonneg _) (by positivity)
      _ = E * K * ‖z‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]; ring
  have h0 : ‖D z‖ ≤ 0 := ge_of_tendsto hlim hev
  have h00 := norm_le_zero_iff.1 h0
  simp only [hD] at h00
  linear_combination h00

/-! ## The bound at `q = −e^{−t}` -/

lemma n55d_pair_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {w : ℝ} (hw : |w| ≤ 1) :
    0 ≤ (1 - w) * (1 + w * Real.exp (-t)) ∧ (1 - w) * (1 + w * Real.exp (-t)) ≤ 1 + t := by
  set x := Real.exp (-t) with hx
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 < x := Real.exp_pos _
  have hx5 : 1 / 5 ≤ x := by
    have h1 : Real.exp (-1) ≤ x := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_three (by norm_num)
    rw [Real.exp_neg] at h1
    have : 1 / 5 ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) h2.le
    linarith
  have ha : 1 - x ≤ t := by linarith [Real.add_one_le_exp (-t)]
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  constructor
  · have : 0 ≤ 1 + w * x := by nlinarith
    nlinarith
  · set a := 1 - x
    have h1 : 4 * x * (-(w * a) - w ^ 2 * x) ≤ a ^ 2 := by nlinarith [sq_nonneg (2 * w * x + a)]
    have ha0 : 0 ≤ a := by simp only [a]; linarith
    have h2 : a ^ 2 ≤ 4 * x * t := by nlinarith
    have h3 : -(w * a) - w ^ 2 * x ≤ t := by
      by_contra h
      push Not at h
      nlinarith
    have e : (1 - w) * (1 + w * x) = 1 - w * a - w ^ 2 * x := by simp only [a]; ring
    rw [e]; linarith

/-- `|(z; q)_{2p}| ≤ (1 + t)^p` and `|(z; q)_{2p+1}| ≤ 2(1 + t)^p` at `q = −e^{−t}`, `|z| ≤ 1`. -/
lemma n55d_poch_neg_exp_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {z : ℝ} (hz : |z| ≤ 1) (p : ℕ) :
    ‖qPochhammer (z : ℂ) (-(Real.exp (-t) : ℂ)) (2 * p)‖ ≤ (1 + t) ^ p ∧
    ‖qPochhammer (z : ℂ) (-(Real.exp (-t) : ℂ)) (2 * p + 1)‖ ≤ 2 * (1 + t) ^ p := by
  set x := Real.exp (-t) with hx
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hfac : ∀ k : ℕ, ‖(1 : ℂ) - z * (-(x : ℂ)) ^ k‖ ≤ 2 := fun k ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hx0]
    nlinarith [pow_le_one₀ hx0 hx1 (n := k), pow_nonneg hx0 k, abs_nonneg z]
  have heven : ∀ p : ℕ, ‖qPochhammer (z : ℂ) (-(x : ℂ)) (2 * p)‖ ≤ (1 + t) ^ p := by
    intro p
    induction p with
    | zero => simp [qPochhammer_zero]
    | succ p ih =>
      set w := z * x ^ (2 * p) with hw
      have hwabs : |w| ≤ 1 := by
        rw [hw, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
        nlinarith [pow_le_one₀ hx0 hx1 (n := 2 * p), pow_nonneg hx0 (2 * p), abs_nonneg z]
      have e : ((1 : ℂ) - z * (-(x : ℂ)) ^ (2 * p)) * (1 - z * (-(x : ℂ)) ^ (2 * p + 1)) =
          (((1 - w) * (1 + w * x) : ℝ) : ℂ) := by
        rw [pow_succ, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul, hw]; push_cast; ring
      rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ',
        mul_assoc, norm_mul, e, pow_succ (1 + t), Complex.norm_real,
        Real.norm_of_nonneg (n55d_pair_le ht ht1 hwabs).1]
      exact mul_le_mul ih (n55d_pair_le ht ht1 hwabs).2 (n55d_pair_le ht ht1 hwabs).1
        (by positivity)
  refine ⟨heven p, ?_⟩
  rw [qPochhammer_succ', norm_mul, mul_comm]
  exact mul_le_mul (hfac _) (heven p) (norm_nonneg _) (by norm_num)

lemma n55d_term_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {z : ℝ} (hz : |z| ≤ 1) (i : ℕ) :
    ‖(-(-(Real.exp (-t) : ℂ))) ^ i * qPochhammer (z : ℂ) (-(Real.exp (-t) : ℂ)) i‖ ≤
      2 * Real.exp (-(t / 2)) ^ i := by
  have hP : ‖qPochhammer (z : ℂ) (-(Real.exp (-t) : ℂ)) i‖ ≤ 2 * (1 + t) ^ (i / 2) := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
    · obtain ⟨h0, -⟩ := n55d_poch_neg_exp_le ht ht1 hz k
      rw [hk, show 2 * k / 2 = k by omega]
      linarith [pow_pos (show (0 : ℝ) < 1 + t by linarith) k]
    · obtain ⟨-, h1⟩ := n55d_poch_neg_exp_le ht ht1 hz k
      rw [hk, show (2 * k + 1) / 2 = k by omega]; exact h1
  rw [norm_mul, neg_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1t : (1 + t) ^ (i / 2) ≤ Real.exp (t * (i / 2 : ℕ)) := by
    calc (1 + t) ^ (i / 2) ≤ Real.exp t ^ (i / 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
      _ = Real.exp (t * (i / 2 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hidiv : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self i 2
  calc Real.exp (-t) ^ i * ‖qPochhammer (z : ℂ) (-(Real.exp (-t) : ℂ)) i‖
      ≤ Real.exp (-t) ^ i * (2 * Real.exp (t * (i / 2 : ℕ))) := by
        gcongr; exact hP.trans (by gcongr)
    _ = 2 * Real.exp (-(t * i) + t * (i / 2 : ℕ)) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 * Real.exp (-(t / 2) * i) := by gcongr; nlinarith
    _ = 2 * Real.exp (-(t / 2)) ^ i := by rw [← Real.exp_nat_mul]; ring_nf

/-- `|G(z)| ≤ 9/t` at `q = −e^{−t}`, `0 < t ≤ 1`, for real `|z| ≤ 1`. -/
theorem n55d_norm_G_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {z : ℝ} (hz : |z| ≤ 1) :
    ‖n55d_G (-(Real.exp (-t) : ℂ)) z‖ ≤ 9 / t := by
  set q : ℂ := -(Real.exp (-t) : ℂ) with hq
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith)
  set y := Real.exp (-(t / 2)) with hy
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo := summable_geometric_of_lt_one hy0 hy1
  have hH : ‖n55d_H q z‖ ≤ 2 / (1 - y) := by
    refine (norm_tsum_le_tsum_norm (n55d_summable_H hq1 z).norm).trans ?_
    calc ∑' i : ℕ, ‖(-q) ^ i * qPochhammer (z : ℂ) q i‖ ≤ ∑' i : ℕ, 2 * y ^ i :=
          (n55d_summable_H hq1 z).norm.tsum_le_tsum (fun i ↦ n55d_term_le ht ht1 hz i)
            (hgeo.mul_left 2)
      _ = 2 / (1 - y) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hy0 hy1, div_eq_mul_inv]
  have hy2 : (t / 2) / (1 + t / 2) ≤ 1 - y := by
    have h := Real.add_one_le_exp (t / 2)
    have hpos : 0 < Real.exp (t / 2) := Real.exp_pos _
    have : y = (Real.exp (t / 2))⁻¹ := by rw [hy, Real.exp_neg]
    rw [this, div_le_iff₀ (by linarith)]
    have : (Real.exp (t / 2))⁻¹ * Real.exp (t / 2) = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith [inv_pos.2 hpos]
  have h1y : 0 < 1 - y := by linarith
  have h2 : 2 / (1 - y) ≤ 6 / t := by
    rw [div_le_div_iff₀ h1y ht]
    have : t ≤ (1 - y) * (2 + t) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + t / 2)).1 hy2; nlinarith
    nlinarith
  rw [n55d_G_eq hq1]
  have hzn : ‖(z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz
  calc ‖1 + (z : ℂ) * n55d_H q z‖ ≤ 1 + 1 * (2 / (1 - y)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
    _ ≤ 1 / t + 6 / t := by
        have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        linarith
    _ ≤ 9 / t := by rw [← add_div]; gcongr; norm_num

/-- **v166 Lemma P160 (a)**: at `q = −e^{−t}`, `0 < t ≤ 1`: `G(z) = 1 + z·Σ_{i≥0} (−q)^i(z; q)_i`
for all complex `z`, and `|G(z)| ≤ 9/t` for real `z` with `|z| ≤ 1`, where
`G(z) = Σ_{m≥0} z^m q^{m(m−1)/2}/(−q)_m`.

Scope: the identity is proved for every complex `q` with `|q| < 1` (as the text remarks in v168),
stated here at `q = −e^{−t}`; the bound as in the text.
[formalises: v166 Lemma P160 (a)] -/
theorem n55d_lemmaP160_a {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∀ z : ℂ, n55d_G (-(Real.exp (-t) : ℂ)) z =
      1 + z * ∑' i : ℕ, (-(-(Real.exp (-t) : ℂ))) ^ i * qPochhammer z (-(Real.exp (-t) : ℂ)) i) ∧
    (∀ z : ℝ, |z| ≤ 1 → ‖n55d_G (-(Real.exp (-t) : ℂ)) z‖ ≤ 9 / t) := by
  have hq1 : ‖(-(Real.exp (-t) : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith)
  exact ⟨fun z ↦ n55d_G_eq hq1 z, fun z hz ↦ n55d_norm_G_le ht ht1 hz⟩

end MockTheta.N55
