module

public import MockTheta.Z8Est
import Mathlib.Tactic

/-!
# v241 Theorem 259 (a): the error estimates of Theorem 241 (a) for a general family

The estimates of `MockTheta/Z8Sum.lean`, `MockTheta/Z8Est.lean` (the proof of Theorem 241 (a) of
v231 at `z = 1`) use of `F` only that it is holomorphic on `Re x > −1/(2m)` and the bound
`|F(w)| ≤ K e^{(π²/60 − (T Re w − X*)²/2 + 2(T Im w)²)/T}`. They are restated here for any
family `G t` with these two properties (`n76_p0_HB`), to be applied to the blocks of
`F(q; q)`: the midpoint errors (`n76_p0_mid_sum`), the tail (`n76_p0_tail`) and the integral away
from the saddle (`n76_p0_side`).
-/

@[expose] public section

open Complex Finset Metric Set
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.Z8 QSeries.Analytic

/-- The bound of `z8_HB` for a family `G t`. -/
def n76_p0_HB (m : ℕ) (G : ℝ → ℂ → ℂ) (K t₁ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ w : ℂ, 0 ≤ w.re → (m : ℝ) ^ 2 * t * |w.im| ≤ 1 →
    ‖G t w‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * w.re - z8_Xs) ^ 2 / 2 +
      2 * ((m : ℝ) ^ 2 * t * w.im) ^ 2) / ((m : ℝ) ^ 2 * t))

/-- Region `jT ≥ 1/8`: the midpoint error on `[j − ½, j + ½]`, radius `T^{−1/2}`. -/
theorem n76_p0_mid_B {m : ℕ} (hm : 0 < m) {G : ℝ → ℂ → ℂ}
    (hd : ∀ t, 0 < t → DifferentiableOn ℂ (G t) (z8_Om m)) {K t₁ : ℝ}
    (hK : 0 < K)
    (hb : n76_p0_HB m G K t₁)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁) (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {j : ℕ}
    (hj : 1 / 8 ≤ (m : ℝ) ^ 2 * t * j) :
    ‖(∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), G t x) - G t j‖ ≤
      (m : ℝ) ^ 2 * t * (K * Real.exp 7) * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) *
        Real.exp (-(√((m : ℝ) ^ 2 * t) * |(j : ℝ) - z8_Xs / ((m : ℝ) ^ 2 * t)|)) := by
  set T := (m : ℝ) ^ 2 * t with hTdef
  have hT0 : 0 < T := by positivity
  set s := √T with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hT0
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0.le
  have hs1 : s ≤ 1 / 20 := by
    rw [hsdef, show (1 / 20 : ℝ) = √(1 / 400) by
      rw [show (1 / 400 : ℝ) = (1 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  set M := K * Real.exp 7 * Real.exp (π ^ 2 / 60 / T) * Real.exp (-(s * |(j : ℝ) - z8_Xs / T|))
  have hjr : 1 / s + 1 / 2 ≤ j := by
    have h1 : 1 / (8 * T) ≤ j := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / s + 1 / 2 ≤ 1 / (8 * T) := by
      rw [← hs2, div_add_div _ _ hs0.ne' (by norm_num), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
  have key := norm_integral_sub_le_midpoint (z8_isOpen_Om m)
    (hd t ht) (c := j) (r := 1 / s) (M := M)
    (by positivity) ?_ ?_
  · refine key.trans_eq ?_
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, hs2]
    simp only [M]; ring
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at this
    change -(1 / (2 * (m : ℝ))) < w.re
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - j)).trans hw
    have him := (Complex.abs_im_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re] at hre
    rw [sub_im, natCast_im, sub_zero] at him
    have hwre : 0 ≤ w.re := by rw [abs_le] at hre; linarith
    have hTim : T * |w.im| ≤ s + s ^ 2 / 2 := by
      calc T * |w.im| ≤ T * (1 / s + 1 / 2) := by gcongr
        _ = s + s ^ 2 / 2 := by rw [← hs2]; field_simp
    have hTim1 : T * |w.im| ≤ 1 := by nlinarith
    refine (hb t ht ht1 w hwre hTim1).trans ?_
    simp only [M]
    rw [← hTdef, mul_assoc K, mul_assoc K]
    gcongr K * ?_
    rw [← Real.exp_add, ← Real.exp_add]
    gcongr
    -- the exponent
    have e1 : 2 * (T * w.im) ^ 2 / T ≤ 3 := by
      have : (T * w.im) ^ 2 ≤ (s + s ^ 2 / 2) ^ 2 := by
        rw [← sq_abs, abs_mul, abs_of_pos hT0]
        exact pow_le_pow_left₀ (by positivity) hTim 2
      have h' : (s + s ^ 2 / 2) ^ 2 ≤ 3 / 2 * T := by rw [← hs2]; nlinarith
      rw [div_le_iff₀ hT0]
      linarith
    have e2 : |T * j - z8_Xs| / s - 4 ≤ (T * w.re - z8_Xs) ^ 2 / (2 * s ^ 2) := by
      refine z8_aux_sq hs0 ?_
      have : |T * w.re - T * j| ≤ s + s ^ 2 / 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos hT0]
        calc T * |w.re - j| ≤ T * (1 / s + 1 / 2) := by gcongr
          _ = s + s ^ 2 / 2 := by rw [← hs2]; field_simp
      calc |T * w.re - z8_Xs - (T * j - z8_Xs)| = |T * w.re - T * j| := by ring_nf
        _ ≤ 2 * s := by nlinarith
    have e3 : |T * j - z8_Xs| / s = s * |(j : ℝ) - z8_Xs / T| := by
      rw [show T * j - z8_Xs = T * ((j : ℝ) - z8_Xs / T) by field_simp, abs_mul,
        abs_of_pos hT0, ← hs2]
      field_simp
    rw [e3, hs2] at e2
    have e4 : (π ^ 2 / 60 - (T * w.re - z8_Xs) ^ 2 / 2 + 2 * (T * w.im) ^ 2) / T =
        π ^ 2 / 60 / T - (T * w.re - z8_Xs) ^ 2 / (2 * T) + 2 * (T * w.im) ^ 2 / T := by
      field_simp
    rw [e4]
    linarith

/-- Region `jT ≤ 1/8`, `j ≥ 1`: the midpoint error, radius `½`. -/
theorem n76_p0_mid_A {m : ℕ} (hm : 0 < m) {G : ℝ → ℂ → ℂ}
    (hd : ∀ t, 0 < t → DifferentiableOn ℂ (G t) (z8_Om m)) {K t₁ : ℝ}
    (hK : 0 < K)
    (hb : n76_p0_HB m G K t₁)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁) (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : (m : ℝ) ^ 2 * t * j ≤ 1 / 8) :
    ‖(∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), G t x) - G t j‖ ≤
      4 * (K * Real.exp 1) * Real.exp ((π ^ 2 / 60 - 1 / 32) / ((m : ℝ) ^ 2 * t)) := by
  set T := (m : ℝ) ^ 2 * t with hTdef
  have hT0 : 0 < T := by positivity
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have key := norm_integral_sub_le_midpoint (z8_isOpen_Om m)
    (hd t ht) (c := j) (r := 1 / 2)
    (M := K * Real.exp 1 * Real.exp ((π ^ 2 / 60 - 1 / 32) / T)) (by norm_num) ?_ ?_
  · refine key.trans_eq ?_; ring
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := (Complex.abs_re_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at this
    change -(1 / (2 * (m : ℝ))) < w.re
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  · intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := (Complex.abs_re_le_norm (w - j)).trans hw
    have him := (Complex.abs_im_le_norm (w - j)).trans hw
    rw [sub_re, natCast_re, abs_le] at hre
    rw [sub_im, natCast_im, sub_zero] at him
    have hwre : 0 ≤ w.re := by linarith
    have hTim : T * |w.im| ≤ T := by nlinarith
    refine (hb t ht ht1 w hwre (by linarith)).trans ?_
    rw [mul_assoc K]
    gcongr K * ?_
    rw [← Real.exp_add]
    gcongr
    have hX := z8_Xs_bounds
    have h1 : T * w.re ≤ 1 / 8 + T := by nlinarith
    have h2 : 0 ≤ T * w.re := by positivity
    have h3 : 1 / 16 ≤ (T * w.re - z8_Xs) ^ 2 := by nlinarith
    have h4 : (T * w.im) ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hT0]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    rw [← hTdef, div_le_iff₀ hT0, add_mul, div_mul_cancel₀ _ hT0.ne']
    nlinarith

lemma n76_p0_bound_real {m : ℕ} {G : ℝ → ℂ → ℂ} {K t₁ : ℝ} (hb : n76_p0_HB m G K t₁) {t : ℝ}
    (ht : 0 < t)
    (ht1 : t ≤ t₁) {x : ℝ} (hx : 0 ≤ x) :
    ‖G t x‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * x - z8_Xs) ^ 2 / 2) /
      ((m : ℝ) ^ 2 * t)) := by
  have := hb t ht ht1 (x : ℂ) (by simpa using hx) (by simp)
  simpa using this

lemma n76_p0_bound_nat {m : ℕ} {G : ℝ → ℂ → ℂ} {K t₁ : ℝ} (hb : n76_p0_HB m G K t₁) {t : ℝ}
    (ht : 0 < t)
    (ht1 : t ≤ t₁) (n : ℕ) :
    ‖G t n‖ ≤ K * Real.exp ((π ^ 2 / 60 - ((m : ℝ) ^ 2 * t * n - z8_Xs) ^ 2 / 2) /
      ((m : ℝ) ^ 2 * t)) := by
  have := n76_p0_bound_real hb ht ht1 (Nat.cast_nonneg n)
  simpa using this

/-- `F` is continuous on `x ≥ 0`. -/
lemma n76_p0_contAt {m : ℕ} {G : ℝ → ℂ → ℂ}
    (hd : ∀ t, 0 < t → DifferentiableOn ℂ (G t) (z8_Om m)) (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    {x : ℝ}
    (hx : 0 ≤ x) : ContinuousAt (fun x : ℝ ↦ G t x) x := by
  have hmem : (x : ℂ) ∈ z8_Om m := by
    change -(1 / (2 * (m : ℝ))) < (x : ℂ).re
    rw [ofReal_re]
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact ContinuousAt.comp (f := fun x : ℝ ↦ (x : ℂ))
    ((hd t ht).differentiableAt
      ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt Complex.continuous_ofReal.continuousAt

lemma n76_p0_ii {m : ℕ} {G : ℝ → ℂ → ℂ}
    (hd : ∀ t, 0 < t → DifferentiableOn ℂ (G t) (z8_Om m)) (hm : 0 < m) {t : ℝ} (ht : 0 < t)
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ G t x) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have : 0 ≤ x := by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  exact (n76_p0_contAt hd hm ht this).continuousWithinAt

/-- The tail `j ≥ J` with `JT ≥ 2`. -/
theorem n76_p0_tail {m : ℕ} {G : ℝ → ℂ → ℂ} {K t₁ : ℝ} (hK : 0 < K)
    (hb : n76_p0_HB m G K t₁) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t₁) (hT0 : 0 < (m : ℝ) ^ 2 * t) {J : ℕ}
    (hJ : 2 ≤ (m : ℝ) ^ 2 * t * J) :
    ‖∑' j : ℕ, G t ((j + J : ℕ) : ℂ)‖ ≤ K / (1 - Real.exp (-(1 / 4))) := by
  have hr0 : 0 ≤ Real.exp (-(1 / 4)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left K
  rw [← div_eq_mul_inv] at hg
  refine tsum_of_norm_bounded hg fun j ↦ ?_
  refine (n76_p0_bound_nat hb ht ht1 (j + J)).trans ?_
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
theorem n76_p0_mid_sum {m : ℕ} (hm : 0 < m) {G : ℝ → ℂ → ℂ}
    (hd : ∀ t, 0 < t → DifferentiableOn ℂ (G t) (z8_Om m)) {K t₁ : ℝ}
    (hK : 0 < K) (hb : n76_p0_HB m G K t₁) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁)
    (hT : (m : ℝ) ^ 2 * t ≤ 1 / 400) {N : ℕ} (hN : (N : ℝ) ≤ 3 / ((m : ℝ) ^ 2 * t)) :
    ∑ i ∈ range N, ‖(∫ x in ((i : ℕ) : ℝ) + 1 / 2..((i + 1 : ℕ) : ℝ) + 1 / 2, G t x) -
      G t ((i + 1 : ℕ) : ℂ)‖ ≤
      (24576 * (K * Real.exp 1) + 2 * (K * Real.exp 7) * (1 + Real.exp 1)) *
        √((m : ℝ) ^ 2 * t) * Real.exp (π ^ 2 / 60 / ((m : ℝ) ^ 2 * t)) := by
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
      G t x) - G t ((i + 1 : ℕ) : ℂ)‖ ≤ A + B (i + 1) := fun i _ ↦ by
    have e1 : ((i : ℕ) : ℝ) + 1 / 2 = ((i + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; ring
    rw [e1]
    by_cases h : T * ((i + 1 : ℕ) : ℝ) ≤ 1 / 8
    · exact (n76_p0_mid_A hm hd hK hb' ht ht1 hT (Nat.le_add_left 1 i) h).trans
        (le_add_of_nonneg_right (hB0 _))
    · exact (n76_p0_mid_B hm hd hK hb' ht ht1 hT (le_of_lt (not_le.1 h))).trans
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
theorem n76_p0_side {m : ℕ} {G : ℝ → ℂ → ℂ} {K t₁ : ℝ} (hK : 0 < K)
    (hb : n76_p0_HB m G K t₁) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ t₁) (hT0 : 0 < (m : ℝ) ^ 2 * t) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hgap : ∀ x ∈ Icc a c, 1 / 5 ≤ |(m : ℝ) ^ 2 * t * x - z8_Xs|) :
    ‖∫ x in a..c, G t x‖ ≤
      (c - a) * (K * Real.exp ((π ^ 2 / 60 - 1 / 50) / ((m : ℝ) ^ 2 * t))) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c)
    (C := K * Real.exp ((π ^ 2 / 60 - 1 / 50) / ((m : ℝ) ^ 2 * t)))
    (f := fun x : ℝ ↦ G t x) fun x hx ↦ by
      rw [uIoc_of_le hac] at hx
      have hx' : x ∈ Icc a c := Ioc_subset_Icc_self hx
      refine (n76_p0_bound_real hb ht ht1 (ha.trans hx'.1)).trans ?_
      gcongr K * Real.exp (?_ / _)
      · have := hgap x hx'
        have : (1 / 5 : ℝ) ^ 2 ≤ ((m : ℝ) ^ 2 * t * x - z8_Xs) ^ 2 := by
          have h := pow_le_pow_left₀ (by norm_num) this 2
          rwa [sq_abs] at h
        linarith
  rw [abs_of_nonneg (by linarith)] at this
  linarith

end MockTheta.N76
