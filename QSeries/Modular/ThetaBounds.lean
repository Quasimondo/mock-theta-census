module

public import QSeries.Modular.ThetaProduct
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Growth of theta functions with real characteristics at `i∞`

For real `c, d` and `Im w ≥ 1`:

* `norm_qPochhammerInf_ge`: `‖(z; q)_∞‖ ≥ exp(−2‖z‖/(1 − ‖q‖))` for `‖z‖ ≤ 1/2`, `‖q‖ < 1`;
* `norm_thetaChar_eq`: `‖Θ_{(c, d)}(w)‖ = ‖j(e((c + 1)w + d), e(w))‖ e^{−π Im w (c + 1/2)²}`;
* `norm_thetaChar_add_int`: integer shifts of real characteristics do not change `‖Θ‖`;
* `exists_norm_thetaChar_le`: `‖Θ_{(c, d)}(w)‖ ≤ U`;
* `exists_norm_thetaChar_ge`: if `c, d` are not both integers,
  `‖Θ_{(c, d)}(w)‖ ≥ L e^{−π Im w / 4}` with `L > 0`;
* `exists_norm_thetaD_le`: `‖thetaD(w)‖ ≤ U`.
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic
open scoped Real

noncomputable section

namespace QSeries.Modular

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg]
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 0 < 1 + 2 * x := by linarith
  calc (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ h2 h1
    _ ≤ 1 - x := by rw [inv_le_iff_one_le_mul₀ h2]; nlinarith

/-- `‖(z; q)_∞‖ ≥ exp(−2‖z‖/(1 − ‖q‖))` for `‖z‖ ≤ 1/2`. -/
theorem norm_qPochhammerInf_ge {z q : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ ≤ 1 / 2) :
    Real.exp (-(2 * ‖z‖ / (1 - ‖q‖))) ≤ ‖qPochhammerInf z q‖ := by
  refine ge_of_tendsto (tendsto_qPochhammer_qPochhammerInf z hq).norm
    (Eventually.of_forall fun N ↦ ?_)
  have h0 := norm_nonneg q
  have hpow : ∀ k : ℕ, ‖q‖ ^ k ≤ 1 := fun k ↦ pow_le_one₀ h0 hq.le
  rw [qPochhammer, norm_prod]
  calc Real.exp (-(2 * ‖z‖ / (1 - ‖q‖)))
      ≤ Real.exp (∑ k ∈ range N, -(2 * (‖z‖ * ‖q‖ ^ k))) := by
        gcongr
        rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.mul_sum, ← Finset.mul_sum,
          mul_div_assoc]
        rw [div_eq_mul_inv]
        gcongr
        rw [Finset.range_eq_Ico]
        simpa using geom_sum_Ico_le_of_lt_one h0 hq (m := 0) (n := N)
    _ = ∏ k ∈ range N, Real.exp (-(2 * (‖z‖ * ‖q‖ ^ k))) := Real.exp_sum _ _
    _ ≤ ∏ k ∈ range N, ‖1 - z * q ^ k‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_
        have hk : ‖z * q ^ k‖ = ‖z‖ * ‖q‖ ^ k := by rw [norm_mul, norm_pow]
        have hle : ‖z‖ * ‖q‖ ^ k ≤ 1 / 2 := by
          calc ‖z‖ * ‖q‖ ^ k ≤ ‖z‖ * 1 := by gcongr; exact hpow k
            _ ≤ 1 / 2 := by linarith
        calc Real.exp (-(2 * (‖z‖ * ‖q‖ ^ k))) ≤ 1 - ‖z‖ * ‖q‖ ^ k :=
              exp_neg_two_mul_le_one_sub (by positivity) hle
          _ = ‖(1 : ℂ)‖ - ‖z * q ^ k‖ := by rw [norm_one, hk]
          _ ≤ ‖1 - z * q ^ k‖ := norm_sub_norm_le _ _

lemma norm_cexp_pi_I_real (x : ℝ) : ‖cexp (π * I * x)‖ = 1 := by
  rw [show (π : ℂ) * I * x = ((π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `‖Θ_{(c, d)}(w)‖ = ‖j(e((c + 1)w + d), e(w))‖ e^{−π Im w (c + 1/2)²}` for real `c, d`. -/
theorem norm_thetaChar_eq (c d : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖thetaChar c d w‖ =
      ‖jtp (qOf ((c + 1 : ℝ) * w + d)) (qOf w)‖ * Real.exp (-(π * w.im * (c + 1 / 2) ^ 2)) := by
  have h := jtp_eq_thetaChar ((c + 1 : ℝ) : ℂ) d hw
  rw [show ((c + 1 : ℝ) : ℂ) - 1 = c by push_cast; ring] at h
  rw [h, norm_mul, Complex.norm_exp, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  have hre : (-(π * I * w / 4 + π * I * ((c : ℂ) * w + d + 1 / 2)) -
      π * I * ((c : ℂ) * d + (c : ℂ) ^ 2 * w)).re = π * w.im * (c + 1 / 2) ^ 2 := by
    simp only [sub_re, neg_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, div_re,
      mul_im, add_im, div_im, pow_two, one_re, one_im, re_ofNat, im_ofNat]
    ring_nf
    simp
    ring
  rw [hre, show π * w.im * (c + 1 / 2) ^ 2 + -(π * w.im * (c + 1 / 2) ^ 2) = 0 by ring,
    Real.exp_zero, mul_one]

/-- Integer shifts of real characteristics do not change `‖Θ‖`. -/
theorem norm_thetaChar_add_int (c d : ℝ) (l m : ℤ) (w : ℂ) :
    ‖thetaChar ((c : ℂ) + l) ((d : ℂ) + m) w‖ = ‖thetaChar c d w‖ := by
  rw [thetaChar_add_int, norm_mul]
  have := norm_cexp_pi_I_real (m * c - l * d - l * m + l + m)
  push_cast at this
  rw [this, one_mul]

lemma norm_qOf_real_mul_add (a d : ℝ) (w : ℂ) :
    ‖qOf ((a : ℂ) * w + d)‖ = Real.exp (-2 * π * (a * w.im)) := by
  rw [norm_qOf]; simp

lemma norm_qOf_le_half {w : ℂ} (hw : 1 ≤ w.im) : ‖qOf w‖ ≤ 1 / 2 := by
  rw [norm_qOf]
  have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hπ := Real.pi_gt_three
  calc Real.exp (-2 * π * w.im) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ 1 / 2 := by rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith

lemma norm_qPochhammerInf_le_exp_two {z q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1) :
    ‖qPochhammerInf z q‖ ≤ Real.exp 2 := by
  refine (norm_qPochhammerInf_le z (by linarith)).trans (Real.exp_le_exp.2 ?_)
  rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg q]

lemma exp_neg_two_le_norm_qPochhammerInf {z q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    Real.exp (-2) ≤ ‖qPochhammerInf z q‖ := by
  refine (Real.exp_le_exp.2 ?_).trans (norm_qPochhammerInf_ge (by linarith) hz)
  rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg q]

/-- Bounds for `j(e(aw + d), e(w))` with `0 ≤ a < 1` (and `d ∉ ℤ` if `a = 0`), `Im w ≥ 1`. -/
theorem exists_norm_jtp_bounds (a d : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hd : a = 0 → ∀ m : ℤ, d ≠ m) : ∃ L > 0, ∀ w : ℂ, 1 ≤ w.im →
      L ≤ ‖jtp (qOf (a * w + d)) (qOf w)‖ ∧ ‖jtp (qOf (a * w + d)) (qOf w)‖ ≤ Real.exp 6 := by
  have hπ := Real.pi_pos
  -- a lower bound for `‖1 − t‖`
  obtain ⟨m1, hm1, hm1'⟩ : ∃ m1 > 0, ∀ w : ℂ, 1 ≤ w.im → m1 ≤ ‖1 - qOf (a * w + d)‖ := by
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · subst h0
      refine ⟨‖1 - qOf d‖, norm_pos_iff.2 fun h1 ↦ ?_, fun w _ ↦ by simp⟩
      obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one (sub_eq_zero.1 h1).symm
      exact hd rfl n (by exact_mod_cast hn)
    · refine ⟨1 - Real.exp (-2 * π * a),
        sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith)), fun w hw ↦ ?_⟩
      calc 1 - Real.exp (-2 * π * a) ≤ ‖(1 : ℂ)‖ - ‖qOf (a * w + d)‖ := by
            rw [norm_one, norm_qOf_real_mul_add]
            refine sub_le_sub_left (Real.exp_le_exp.2 ?_) 1
            nlinarith [mul_nonneg hπ.le (sub_nonneg.2 (le_mul_of_one_le_right h0.le hw))]
        _ ≤ _ := norm_sub_norm_le _ _
  set m2 := 1 - Real.exp (-2 * π * (1 - a))
  have hm2 : 0 < m2 := by
    simp only [m2]; rw [sub_pos, Real.exp_lt_one_iff]; nlinarith
  refine ⟨Real.exp (-2) ^ 3 * m1 * m2, by positivity, fun w hw ↦ ?_⟩
  have hq := norm_qOf_le_half hw
  have hy : 0 < w.im := by linarith
  set q := qOf w
  set t := qOf (a * w + d)
  have ht : ‖t‖ = Real.exp (-2 * π * (a * w.im)) := norm_qOf_real_mul_add a d w
  have ht1 : ‖t‖ ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]; nlinarith [mul_nonneg hπ.le (mul_nonneg ha0 hy.le)]
  have ht0 : t ≠ 0 := qOf_ne_zero _
  have hqt : ‖q / t‖ = Real.exp (-2 * π * ((1 - a) * w.im)) := by
    rw [norm_div, ht, norm_qOf, ← Real.exp_sub]; ring_nf
  have hqt1 : ‖q / t‖ ≤ 1 := by
    rw [hqt, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hπ.le (mul_nonneg (sub_nonneg.2 ha1.le) hy.le)]
  have hq1 : ‖q‖ ≤ 1 := by linarith
  have hql : ‖q‖ < 1 := by linarith
  have hnorm : ‖jtp t q‖ = ‖qPochhammerInf q q‖ * ‖qPochhammerInf t q‖ *
      ‖qPochhammerInf (q / t) q‖ := by rw [jtp, norm_mul, norm_mul]
  constructor
  · rw [hnorm, qPochhammerInf_eq_one_sub_mul t hql, qPochhammerInf_eq_one_sub_mul (q / t) hql,
      norm_mul, norm_mul]
    have e1 := exp_neg_two_le_norm_qPochhammerInf (z := q) hq hq
    have e2 := exp_neg_two_le_norm_qPochhammerInf (z := t * q) hq
      (by rw [norm_mul]; nlinarith [norm_nonneg t, norm_nonneg q])
    have e3 := exp_neg_two_le_norm_qPochhammerInf (z := q / t * q) hq
      (by rw [norm_mul]; nlinarith [norm_nonneg (q / t), norm_nonneg q])
    have e4 : m2 ≤ ‖1 - q / t‖ := by
      calc m2 ≤ ‖(1 : ℂ)‖ - ‖q / t‖ := by
            rw [norm_one, hqt]; simp only [m2]
            refine sub_le_sub_left (Real.exp_le_exp.2 ?_) 1
            nlinarith [mul_nonneg hπ.le (mul_nonneg (sub_nonneg.2 ha1.le) (sub_nonneg.2 hw))]
        _ ≤ _ := norm_sub_norm_le _ _
    have e5 := hm1' w hw
    have p1 := Real.exp_pos (-2)
    calc Real.exp (-2) ^ 3 * m1 * m2
        = Real.exp (-2) * (m1 * Real.exp (-2)) * (m2 * Real.exp (-2)) := by ring
      _ ≤ _ := by gcongr
  · rw [hnorm, show Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num]
    gcongr
    exacts [norm_qPochhammerInf_le_exp_two hq hq1, norm_qPochhammerInf_le_exp_two hq ht1,
      norm_qPochhammerInf_le_exp_two hq hqt1]

/-- **Upper bound**: `‖Θ_{(c, d)}(w)‖ ≤ e⁶` for real `c, d` and `Im w ≥ 1`. -/
theorem norm_thetaChar_le (c d : ℝ) {w : ℂ} (hw : 1 ≤ w.im) :
    ‖thetaChar c d w‖ ≤ Real.exp 6 := by
  set l : ℤ := -⌊c⌋ - 1
  have hc0 : 0 ≤ c + l + 1 := by simp only [l]; push_cast; linarith [Int.floor_le c]
  have hc1 : c + l + 1 < 1 := by simp only [l]; push_cast; linarith [Int.lt_floor_add_one c]
  have hn := norm_thetaChar_add_int c d l 0 w
  rw [Int.cast_zero, add_zero] at hn
  rw [← hn, show (c : ℂ) + l = ((c + l : ℝ) : ℂ) by push_cast; ring,
    norm_thetaChar_eq _ _ (by linarith)]
  by_cases h : c + l + 1 = 0 ∧ ∃ m : ℤ, d = m
  · obtain ⟨h0, m, hm⟩ := h
    have hj : jtp (qOf (((c + l : ℝ) + 1 : ℝ) * w + d)) (qOf w) = 0 := by
      rw [jtp, show qOf (((c + l : ℝ) + 1 : ℝ) * w + d) = 1 by
        rw [h0, hm, ofReal_zero, zero_mul, zero_add, qOf, ofReal_intCast,
          show 2 * π * I * (m : ℂ) = m * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I],
        qPochhammerInf_eq_one_sub_mul (1 : ℂ) (norm_qOf_lt_one (by linarith))]
      ring
    rw [hj, norm_zero, zero_mul]; positivity
  · obtain ⟨L, -, hL⟩ := exists_norm_jtp_bounds (c + l + 1) d hc0 hc1
      (fun h0 m hm ↦ h ⟨h0, m, hm⟩)
    calc _ ≤ Real.exp 6 * 1 := by
          gcongr
          · exact (hL w hw).2
          · rw [Real.exp_le_one_iff]
            nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ w.im by linarith))
              (sq_nonneg (c + l + 1 / 2))]
      _ = _ := mul_one _

/-- **Lower bound**: if `c, d` are not both integers, `‖Θ_{(c, d)}(w)‖ ≥ L e^{−π Im w / 4}` for
`Im w ≥ 1`, with `L > 0`. -/
theorem exists_norm_thetaChar_ge (c d : ℝ) (h : ∀ n m : ℤ, ¬ (c = n ∧ d = m)) :
    ∃ L > 0, ∀ w : ℂ, 1 ≤ w.im → L * Real.exp (-(π * w.im / 4)) ≤ ‖thetaChar c d w‖ := by
  set l : ℤ := -⌊c⌋ - 1
  have hc0 : 0 ≤ c + l + 1 := by simp only [l]; push_cast; linarith [Int.floor_le c]
  have hc1 : c + l + 1 < 1 := by simp only [l]; push_cast; linarith [Int.lt_floor_add_one c]
  obtain ⟨L, hL0, hL⟩ := exists_norm_jtp_bounds (c + l + 1) d hc0 hc1 fun h0 m hm ↦
    h (-l - 1) m ⟨by push_cast; linarith, hm⟩
  refine ⟨L, hL0, fun w hw ↦ ?_⟩
  have hn := norm_thetaChar_add_int c d l 0 w
  rw [Int.cast_zero, add_zero] at hn
  rw [← hn, show (c : ℂ) + l = ((c + l : ℝ) : ℂ) by push_cast; ring,
    norm_thetaChar_eq _ _ (by linarith)]
  have h1 : (c + l + 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  have hπ := Real.pi_pos
  calc L * Real.exp (-(π * w.im / 4))
      _ ≤ ‖jtp (qOf (((c + l : ℝ) + 1 : ℝ) * w + d)) (qOf w)‖ *
          Real.exp (-(π * w.im * ((c + l : ℝ) + 1 / 2) ^ 2)) := by
        gcongr
        · exact (hL w hw).1
        · nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hπ.le
            (show (0 : ℝ) ≤ w.im by linarith))]
      _ = _ := rfl

/-- `‖thetaD(w)‖ ≤ 2π e⁶` for `Im w ≥ 1`. -/
theorem norm_thetaD_le {w : ℂ} (hw : 1 ≤ w.im) : ‖thetaD w‖ ≤ 2 * π * Real.exp 6 := by
  have hq := norm_qOf_le_half hw
  have hP := norm_qPochhammerInf_le_exp_two (z := qOf w) hq (by linarith)
  have hE : ‖cexp (π * I * w / 4)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (π * I * w / 4).re = -(π * w.im / 4) := by simp [mul_re, mul_im]; ring
    rw [this]; have := Real.pi_pos; nlinarith
  rw [thetaD, norm_mul, norm_mul, norm_pow, show ‖(-2 * π : ℂ)‖ = 2 * π by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
      Real.pi_pos.le]]
  calc 2 * π * ‖cexp (π * I * w / 4)‖ * ‖qPochhammerInf (qOf w) (qOf w)‖ ^ 3
      ≤ 2 * π * 1 * Real.exp 2 ^ 3 := by gcongr
    _ = 2 * π * Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num

/-- `Θ_{(n, m)}(σ) = 0` for integers `n, m` (`ϑ` vanishes on the lattice). -/
theorem thetaChar_intCast_eq_zero (n m : ℤ) {σ : ℂ} (hσ : 0 < σ.im) :
    thetaChar n m σ = 0 := by
  have h := jtp_eq_thetaChar 1 0 hσ
  have hj : jtp (qOf (1 * σ + 0)) (qOf σ) = 0 := by
    rw [add_zero, one_mul, jtp, div_self (qOf_ne_zero σ),
      qPochhammerInf_eq_one_sub_mul (1 : ℂ) (norm_qOf_lt_one hσ)]
    ring
  rw [hj, sub_self] at h
  have h0 : thetaChar ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ) σ = 0 := by
    have := (mul_eq_zero.1 h.symm).resolve_left (Complex.exp_ne_zero _)
    simpa using this
  have hn := norm_thetaChar_add_int 0 0 n m σ
  rw [h0, norm_zero] at hn
  simpa using hn

end QSeries.Modular
