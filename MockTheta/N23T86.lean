module

public import MockTheta.N23Defs
import Mathlib.Tactic

/-!
# Theorem 86 (b), (c) (v85) over `ℂ`

Notation of `MockTheta.N23Defs`: `Q = s⁴`, `0 < |s| < 1`, `Hi`, `t_n`, `Tt` as functions of a
complex `ζ`; `ζ′ = ζQ^{−1/2} = ζ/s²`, `c = ζQ^{−3/4} = ζ/s³`.

* `n23_differentiable_Hi`, `n23_differentiable_Tt`: `Hi` and `Tt` are entire; `n23_Hi_zero`;
  `n23_hasSum_Hi`, `n23_hasSum_Tt`, `n23_hasSum_tail`, `n23_hasSum_eu` (Euler's identity);
* `n23_Hi_three`: `Hi(ζ) − Hi(ζ/Q) = ζQ^{−1/4}·Hi(ζ′)`;
* `n23_theorem86_b`: Theorem 86 (b), `Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2` and
  `Tt(ζ) − c·Tt(ζ′) = (Q; Q)∞ − Hi(ζ′)`;
* `n23_theorem86_c`: Theorem 86 (c), with `n23_ThatOf`, `n23_GhatOf` for a function `Θr`.

The first identity of (b) is not proved by the Cauchy product of the text (Theorem 32 (c)):
`W(ζ) = Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ)` satisfies `W(ζ′) = W(ζ)` by `n23_Hi_three`, hence
`W(ζ) = W(ζs^{2n}) → W(0) = 2`.
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N20

variable {s : ℂ}

/-! ### Bounds -/

/-- `|Q| < 1` for `Q = s⁴`. -/
theorem n23_norm_Q_lt (hs : ‖s‖ < 1) : ‖s ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)

/-- `4·j(j+1)/2 = 2j(j+1)`. -/
theorem n23_four_choose (j : ℕ) : 4 * (j + 1).choose 2 = 2 * j * (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_two_succ' (j + 1), mul_add, ih]
    ring

/-- `Σ_n ρ^{n²}Rⁿ < ∞` for `0 < ρ < 1`. -/
theorem n23_summable_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (R : ℝ) :
    Summable fun n : ℕ ↦ ρ ^ (n ^ 2) * R ^ n := by
  have h := summable_pow_choose_two_mul_pow (ρ := ρ ^ 2) (by positivity)
    (pow_lt_one₀ hρ0.le hρ (by norm_num)) (R * ρ)
  refine h.congr fun n ↦ ?_
  have e : n ^ 2 = 2 * n.choose 2 + n := by
    have := n20c_choose_add n
    rw [choose_two_succ'] at this
    omega
  rw [e, pow_add, pow_mul, mul_pow]
  ring

/-- A bound for the terms of `Hi(ζ)`, `|ζ| ≤ R`. -/
theorem n23_norm_Hi_term_le (hs : ‖s‖ < 1) {R : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ R) (n : ℕ) :
    ‖(-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n‖ ≤
      ‖s‖ ^ (n ^ 2) * R ^ n / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ := by
  have hQ := n23_norm_Q_lt hs
  have h1 := qPochhammerInf_norm_pos hQ
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hQ n
  have h3 : 0 ≤ R := (norm_nonneg ζ).trans hζ
  have h4 : ‖s‖ ^ (2 * n) ≤ 1 := pow_le_one₀ (norm_nonneg s) hs.le
  have e : ‖(-ζ) ^ n * s ^ (n ^ 2 + 2 * n)‖ = ‖ζ‖ ^ n * (‖s‖ ^ n ^ 2 * ‖s‖ ^ (2 * n)) := by
    rw [norm_mul, norm_pow, norm_pow, norm_neg, pow_add]
  rw [norm_div, e]
  calc ‖ζ‖ ^ n * (‖s‖ ^ n ^ 2 * ‖s‖ ^ (2 * n)) / ‖qPochhammer (s ^ 4) (s ^ 4) n‖
      ≤ R ^ n * (‖s‖ ^ n ^ 2 * 1) / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ := by gcongr
    _ = _ := by ring

/-! ### `Hi` -/

/-- The series of `Hi(ζ)` converges. -/
theorem n23_summable_Hi (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    Summable fun n : ℕ ↦ (-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n :=
  Summable.of_norm_bounded ((n23_summable_sq (norm_pos_iff.mpr hs0) hs ‖ζ‖).div_const _)
    fun n ↦ n23_norm_Hi_term_le hs le_rfl n

theorem n23_hasSum_Hi (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ (-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n)
      (n23_Hi s ζ) :=
  (n23_summable_Hi hs0 hs ζ).hasSum

/-- `Hi` is entire. -/
theorem n23_differentiable_Hi (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : Differentiable ℂ (n23_Hi s) := by
  intro ζ₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖ζ₀‖ + 1)) := Metric.isOpen_ball
  have hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) (‖ζ₀‖ + 1) := by simp
  have hd : DifferentiableOn ℂ (n23_Hi s) (Metric.ball 0 (‖ζ₀‖ + 1)) := by
    change DifferentiableOn ℂ
      (fun ζ ↦ ∑' n : ℕ, (-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((n23_summable_sq (norm_pos_iff.mpr hs0) hs (‖ζ₀‖ + 1)).div_const _) (fun n ↦ ?_) hU
      fun n ζ hζ ↦ n23_norm_Hi_term_le hs (mem_ball_zero_iff.mp hζ).le n
    exact (((differentiable_id.neg.pow n).mul_const _).div_const _).differentiableOn
  exact (hd ζ₀ hζ₀).differentiableAt (hU.mem_nhds hζ₀)

/-- `Hi(0) = 1`. -/
theorem n23_Hi_zero (s : ℂ) : n23_Hi s 0 = 1 := by
  rw [n23_Hi, tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp [qPochhammer]

/-! ### Euler's series and its tails -/

/-- The terms of Euler's series with `eulerCoeff`. -/
theorem n23_eu_eq (s : ℂ) (j : ℕ) : n23_eu s j = eulerCoeff (s ^ 4) j * (s ^ 4) ^ j := by
  rw [n23_eu, eulerCoeff, choose_two_succ', pow_add]
  ring

/-- Euler's identity `Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}/(Q; Q)_j = (Q; Q)∞`. -/
theorem n23_hasSum_eu (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    HasSum (n23_eu s) (qPochhammerInf (s ^ 4) (s ^ 4)) :=
  (hasSum_qPochhammerInf_euler (pow_ne_zero 4 hs0) (n23_norm_Q_lt hs) (s ^ 4)).congr_fun
    fun j ↦ n23_eu_eq s j

theorem n23_summable_norm_eu (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : Summable fun j ↦ ‖n23_eu s j‖ := by
  simpa only [n23_eu_eq] using
    summable_norm_eulerCoeff_mul_pow (pow_ne_zero 4 hs0) (n23_norm_Q_lt hs) (s ^ 4)

/-- The series of the tail `t_n` converges to `n23_tail s n`. -/
theorem n23_hasSum_tail (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ n23_eu s (k + (n + 1))) (n23_tail s n) :=
  (((summable_nat_add_iff (n + 1)).mpr (n23_summable_norm_eu hs0 hs)).of_norm).hasSum

/-- `t₀ = (Q; Q)∞ − 1`. -/
theorem n23_tail_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n23_tail s 0 = qPochhammerInf (s ^ 4) (s ^ 4) - 1 := by
  have h := n23_hasSum_eu hs0 hs
  rw [← hasSum_nat_add_iff' 1] at h
  have h0 : n23_eu s 0 = 1 := by simp [n23_eu, qPochhammer]
  rw [sum_range_one, h0] at h
  exact (n23_hasSum_tail hs0 hs 0).unique h

/-- `t_{n+1} = t_n − (−1)^{n+1}Q^{(n+1)(n+2)/2}/(Q; Q)_{n+1}`. -/
theorem n23_tail_succ (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (n : ℕ) :
    n23_tail s (n + 1) = n23_tail s n - n23_eu s (n + 1) := by
  have h := n23_hasSum_tail hs0 hs n
  rw [← hasSum_nat_add_iff' 1] at h
  rw [sum_range_one, zero_add] at h
  refine (n23_hasSum_tail hs0 hs (n + 1)).unique (h.congr_fun fun k ↦ ?_)
  rw [show k + (n + 1 + 1) = k + 1 + (n + 1) by ring]

/-- A bound for the terms of Euler's series. -/
theorem n23_norm_eu_le (hs : ‖s‖ < 1) (j : ℕ) :
    ‖n23_eu s j‖ ≤ ‖s‖ ^ (2 * j * (j + 1)) / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖ := by
  have hQ := n23_norm_Q_lt hs
  have h1 := qPochhammerInf_norm_pos hQ
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hQ j
  have e : ‖(-1) ^ j * (s ^ 4) ^ (j + 1).choose 2‖ = ‖s‖ ^ (2 * j * (j + 1)) := by
    rw [← pow_mul, n23_four_choose, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow]
  rw [n23_eu, norm_div, e]
  gcongr

/-- A bound for the terms of the double series of `Tt(ζ)`. -/
theorem n23_norm_Tt_term_le (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) (n k : ℕ) :
    ‖ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_eu s (k + (n + 1))‖ ≤
      ‖s‖ ^ (n ^ 2) * ‖ζ‖ ^ n * (‖s ^ 4‖ ^ k / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖) := by
  have hρ := norm_pos_iff.mpr hs0
  have hQ := n23_norm_Q_lt hs
  have h1 := qPochhammerInf_norm_pos hQ
  have h2 := n23_norm_eu_le hs (k + (n + 1))
  have e1 : ‖s‖ ^ (2 * (k + (n + 1)) * (k + (n + 1) + 1)) ≤
      ‖s‖ ^ (n * (n + 2)) * ‖s‖ ^ (n ^ 2) * ‖s ^ 4‖ ^ k := by
    rw [norm_pow, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_of_le_one hρ.le hs.le (by nlinarith)
  have e0 : ‖ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_eu s (k + (n + 1))‖ =
      ‖ζ‖ ^ n * (‖s‖ ^ (n * (n + 2)))⁻¹ * ‖n23_eu s (k + (n + 1))‖ := by
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
  rw [e0]
  calc ‖ζ‖ ^ n * (‖s‖ ^ (n * (n + 2)))⁻¹ * ‖n23_eu s (k + (n + 1))‖
      ≤ ‖ζ‖ ^ n * (‖s‖ ^ (n * (n + 2)))⁻¹ * (‖s‖ ^ (n * (n + 2)) * ‖s‖ ^ (n ^ 2) *
          ‖s ^ 4‖ ^ k / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by
        have : ‖s‖ ^ (n * (n + 2)) ≠ 0 := by positivity
        field_simp

/-- A bound for the terms of `Tt(ζ)`. -/
theorem n23_norm_Tt_coeff_le (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) (n : ℕ) :
    ‖ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n‖ ≤
      ‖s‖ ^ (n ^ 2) * ‖ζ‖ ^ n *
        ((1 - ‖s ^ 4‖)⁻¹ / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖) := by
  have hQ := n23_norm_Q_lt hs
  have hg := (((hasSum_geometric_of_lt_one (norm_nonneg (s ^ 4)) hQ).div_const
    (qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖)).mul_left (‖s‖ ^ (n ^ 2) * ‖ζ‖ ^ n))
  have ht := (n23_hasSum_tail hs0 hs n).mul_left (ζ ^ n * (s ^ (n * (n + 2)))⁻¹)
  exact ht.norm_le_of_bounded hg fun k ↦ n23_norm_Tt_term_le hs0 hs ζ n k

/-! ### `Tt` -/

/-- The series of `Tt(ζ)` converges. -/
theorem n23_summable_Tt (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    Summable fun n : ℕ ↦ ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n :=
  Summable.of_norm_bounded ((n23_summable_sq (norm_pos_iff.mpr hs0) hs ‖ζ‖).mul_right _)
    fun n ↦ n23_norm_Tt_coeff_le hs0 hs ζ n

theorem n23_hasSum_Tt (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n) (n23_Tt s ζ) :=
  (n23_summable_Tt hs0 hs ζ).hasSum

/-- `Tt` is entire. -/
theorem n23_differentiable_Tt (hs0 : s ≠ 0) (hs : ‖s‖ < 1) : Differentiable ℂ (n23_Tt s) := by
  intro ζ₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖ζ₀‖ + 1)) := Metric.isOpen_ball
  have hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) (‖ζ₀‖ + 1) := by simp
  have hQ := n23_norm_Q_lt hs
  have h1 := qPochhammerInf_norm_pos hQ
  have hd : DifferentiableOn ℂ (n23_Tt s) (Metric.ball 0 (‖ζ₀‖ + 1)) := by
    change DifferentiableOn ℂ
      (fun ζ ↦ ∑' n : ℕ, ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((n23_summable_sq (norm_pos_iff.mpr hs0) hs (‖ζ₀‖ + 1)).mul_right
        ((1 - ‖s ^ 4‖)⁻¹ / qPochhammerInf ‖s ^ 4‖ ‖s ^ 4‖)) (fun n ↦ ?_) hU fun n ζ hζ ↦ ?_
    · exact (((differentiable_id.pow n).mul_const _).mul_const _).differentiableOn
    · have hζ' : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := (mem_ball_zero_iff.mp hζ).le
      have h2 : 0 < (1 - ‖s ^ 4‖)⁻¹ := inv_pos.mpr (by linarith)
      refine (n23_norm_Tt_coeff_le hs0 hs ζ n).trans ?_
      gcongr
  exact (hd ζ₀ hζ₀).differentiableAt (hU.mem_nhds hζ₀)

/-! ### The three-term relation of `Hi` -/

/-- The terms of `Hi(ζ/s²)`. -/
theorem n23_Hi_term_div (hs0 : s ≠ 0) (ζ : ℂ) (n : ℕ) :
    (-(ζ / s ^ 2)) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n =
      (-ζ) ^ n * s ^ (n ^ 2) / qPochhammer (s ^ 4) (s ^ 4) n := by
  congr 1
  rw [← neg_div, div_pow, pow_add, ← pow_mul]
  field_simp

/-- `Hi(ζ′) = Σ_{n≥0} (−ζ)ⁿQ^{n²/4}/(Q; Q)ₙ`, `ζ′ = ζQ^{−1/2}`. -/
theorem n23_hasSum_Hi_div (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    HasSum (fun n : ℕ ↦ (-ζ) ^ n * s ^ (n ^ 2) / qPochhammer (s ^ 4) (s ^ 4) n)
      (n23_Hi s (ζ / s ^ 2)) :=
  (n23_hasSum_Hi hs0 hs (ζ / s ^ 2)).congr_fun fun n ↦ (n23_Hi_term_div hs0 ζ n).symm

/-- `(a; q)_{n+1} = (a; q)_n·(1 − aqⁿ)`. -/
theorem n23_qPochhammer_succ (a q : ℂ) (n : ℕ) :
    qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
  simp only [qPochhammer, prod_range_succ]

/-- The three-term relation, termwise. -/
theorem n23_Hi_three_term (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) (n : ℕ) :
    (-ζ) ^ (n + 1) * s ^ ((n + 1) ^ 2 + 2 * (n + 1)) / qPochhammer (s ^ 4) (s ^ 4) (n + 1) -
      (-(ζ / s ^ 4)) ^ (n + 1) * s ^ ((n + 1) ^ 2 + 2 * (n + 1)) /
        qPochhammer (s ^ 4) (s ^ 4) (n + 1) =
      ζ / s * ((-ζ) ^ n * s ^ (n ^ 2) / qPochhammer (s ^ 4) (s ^ 4) n) := by
  have hQ := n23_norm_Q_lt hs
  have hP := qPochhammer_self_ne_zero hQ n
  have hP1 := qPochhammer_self_ne_zero hQ (n + 1)
  rw [n23_qPochhammer_succ] at hP1 ⊢
  have h1n : 1 - s ^ 4 * (s ^ 4) ^ n ≠ 0 := right_ne_zero_of_mul hP1
  rw [← neg_div, div_pow]
  field_simp
  ring

/-- `Hi(ζ) − Hi(ζ/Q) = ζQ^{−1/4}·Hi(ζQ^{−1/2})` (the relation `H(x) − H(xQ) = xQ^{1/4}H(xQ^{1/2})`
of v42 at `x = −ζQ^{−1/2}`). -/
theorem n23_Hi_three (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    n23_Hi s ζ - n23_Hi s (ζ / s ^ 4) = ζ / s * n23_Hi s (ζ / s ^ 2) := by
  have h1 := (n23_hasSum_Hi hs0 hs ζ).sub (n23_hasSum_Hi hs0 hs (ζ / s ^ 4))
  rw [← hasSum_nat_add_iff' 1] at h1
  have h2 := (n23_hasSum_Hi_div hs0 hs ζ).mul_left (ζ / s)
  have h3 := h1.unique (h2.congr_fun fun n ↦ n23_Hi_three_term hs0 hs ζ n)
  rw [sum_range_one] at h3
  simpa [qPochhammer] using h3

/-! ### Theorem 86 (b) -/

/-- **Theorem 86 (b)** (v85), the first identity: `Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2`. -/
theorem n23_Hi_pair (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    n23_Hi s ζ * n23_Hi s (-(ζ / s ^ 2)) + n23_Hi s (ζ / s ^ 2) * n23_Hi s (-ζ) = 2 := by
  set W : ℂ → ℂ := fun x ↦
    n23_Hi s x * n23_Hi s (-(x / s ^ 2)) + n23_Hi s (x / s ^ 2) * n23_Hi s (-x) with hW
  have hstep : ∀ x : ℂ, W (x / s ^ 2) = W x := fun x ↦ by
    have h1 := n23_Hi_three hs0 hs x
    have h2 := n23_Hi_three hs0 hs (-x)
    have e1 : x / s ^ 2 / s ^ 2 = x / s ^ 4 := by rw [div_div, ← pow_add]
    simp only [neg_div] at h2
    simp only [hW]
    rw [e1]
    linear_combination (-(n23_Hi s (x / s ^ 2))) * h2 - n23_Hi s (-(x / s ^ 2)) * h1
  have hpow : ∀ n : ℕ, W (ζ * (s ^ 2) ^ n) = W ζ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← hstep, ← ih]
      congr 1
      rw [pow_succ]
      field_simp
  have hc : Continuous (n23_Hi s) := (n23_differentiable_Hi hs0 hs).continuous
  have hcont : Continuous W := by
    simp only [hW]
    fun_prop
  have hlim : Tendsto (fun n : ℕ ↦ ζ * (s ^ 2) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := s ^ 2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num))
    simpa using h.const_mul ζ
  have h2 := (hcont.tendsto 0).comp hlim
  have h3 : W 0 = 2 := by
    simp only [hW, zero_div, neg_zero, n23_Hi_zero]
    norm_num
  have h4 : Tendsto (W ∘ fun n : ℕ ↦ ζ * (s ^ 2) ^ n) atTop (𝓝 (W ζ)) := by
    simp only [Function.comp_def, hpow]
    exact tendsto_const_nhds
  have h5 : W ζ = 2 := by
    rw [← h3]
    exact tendsto_nhds_unique h4 h2
  exact h5

/-- `Q^{−m(m+2)/4}` times the term of Euler's series. -/
theorem n23_eu_mul (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) (m : ℕ) :
    ζ ^ m * (s ^ (m * (m + 2)))⁻¹ * n23_eu s m =
      (-ζ) ^ m * s ^ (m ^ 2) / qPochhammer (s ^ 4) (s ^ 4) m := by
  have hP := qPochhammer_self_ne_zero (n23_norm_Q_lt hs) m
  rw [n23_eu, ← pow_mul, n23_four_choose, show 2 * m * (m + 1) = m * (m + 2) + m ^ 2 by ring,
    pow_add, neg_pow ζ]
  field_simp

/-- **Theorem 86 (b)** (v85), the second identity: `Tt(ζ) − c·Tt(ζ′) = (Q; Q)∞ − Hi(ζ′)`. -/
theorem n23_Tt_rel (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    n23_Tt s ζ - ζ / s ^ 3 * n23_Tt s (ζ / s ^ 2) =
      qPochhammerInf (s ^ 4) (s ^ 4) - n23_Hi s (ζ / s ^ 2) := by
  have hT := n23_hasSum_Tt hs0 hs ζ
  rw [← hasSum_nat_add_iff' 1] at hT
  have hT' := (n23_hasSum_Tt hs0 hs (ζ / s ^ 2)).mul_left (ζ / s ^ 3)
  have hH := n23_hasSum_Hi_div hs0 hs ζ
  rw [← hasSum_nat_add_iff' 1] at hH
  have h := (hT.sub hT').unique (hH.neg.congr_fun fun n ↦ by
    rw [n23_tail_succ hs0 hs n, ← n23_eu_mul hs0 hs ζ (n + 1), div_pow, ← pow_mul]
    field_simp
    ring)
  rw [sum_range_one, sum_range_one, n23_tail_zero hs0 hs] at h
  simp only [pow_zero, zero_mul, inv_one, one_mul, mul_one, qPochhammer, range_zero,
    prod_empty, div_one] at h
  linear_combination h

/-- **Theorem 86 (b)** (v85) over `ℂ`: for `0 < |Q| < 1` and every `ζ`,
`Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2` and `Tt(ζ) − c·Tt(ζ′) = (Q; Q)∞ − Hi(ζ′)`,
`ζ′ = ζQ^{−1/2}`, `c = ζQ^{−3/4}`.

Scope: `Q = s⁴` with `s = Q^{1/4}` a complex number, `0 < |s| < 1`, so `ζ′ = ζ/s²`,
`c = ζ/s³`; `Hi`, `Tt` are the entire functions `n23_Hi s`, `n23_Tt s`
(`n23_differentiable_Hi`, `n23_differentiable_Tt`). The third statement of (b), "formally
`Θ(ζ) − c·Θ(ζ′) = 1`", is about the divergent series `Θ(ζ) = Σ ζⁿQ^{−n(n+2)/4}` and is not
part of this theorem; it is in `MockTheta.V85.theorem86_b` (formal power series in `ζ`).

[formalises: v85 Theorem 86 (b)] -/
theorem n23_theorem86_b (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (ζ : ℂ) :
    n23_Hi s ζ * n23_Hi s (-(ζ / s ^ 2)) + n23_Hi s (ζ / s ^ 2) * n23_Hi s (-ζ) = 2 ∧
      n23_Tt s ζ - ζ / s ^ 3 * n23_Tt s (ζ / s ^ 2) =
        qPochhammerInf (s ^ 4) (s ^ 4) - n23_Hi s (ζ / s ^ 2) :=
  ⟨n23_Hi_pair hs0 hs ζ, n23_Tt_rel hs0 hs ζ⟩

/-! ### Theorem 86 (c) -/

/-- `𝒯̂ = (Q; Q)∞·Θr − Tt` for a function `Θr` (v85, Theorem 86 (c)). -/
noncomputable def n23_ThatOf (s : ℂ) (Θr : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  qPochhammerInf (s ^ 4) (s ^ 4) * Θr ζ - n23_Tt s ζ

/-- `Ĝ = ½[Hi(−ζ)·𝒯̂(ζ) + Hi(ζ)·𝒯̂(−ζ)]` for a function `Θr`, as a function of `ζ`
(`z = −ζ²`; v85, Theorem 86 (c)). -/
noncomputable def n23_GhatOf (s : ℂ) (Θr : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  1 / 2 * (n23_Hi s (-ζ) * n23_ThatOf s Θr ζ + n23_Hi s ζ * n23_ThatOf s Θr (-ζ))

/-- `𝒯̂_d` is `𝒯̂` for `Θr = Θ_d`. -/
theorem n23_That_eq (s d ζ : ℂ) : n23_That s d ζ = n23_ThatOf s (n23_Theta s d) ζ := rfl

/-- `Ĝ_d` is `Ĝ` for `Θr = Θ_d`. -/
theorem n23_Ghat_eq (s d ζ : ℂ) : n23_Ghat s d ζ = n23_GhatOf s (n23_Theta s d) ζ := rfl

/-- `Ĝ` is even in `ζ`. -/
theorem n23_GhatOf_neg (s : ℂ) (Θr : ℂ → ℂ) (ζ : ℂ) :
    n23_GhatOf s Θr (-ζ) = n23_GhatOf s Θr ζ := by
  simp only [n23_GhatOf, neg_neg]
  ring

/-- `Ĝ_d` is even in `ζ`. -/
theorem n23_Ghat_neg (s d ζ : ℂ) : n23_Ghat s d (-ζ) = n23_Ghat s d ζ :=
  n23_GhatOf_neg s _ ζ

/-- `𝒯̂(ζ) − c·𝒯̂(ζ′) = Hi(ζ′)` where `Θr(ζ) − c·Θr(ζ′) = 1`. -/
theorem n23_ThatOf_rel (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {Θr : ℂ → ℂ} {x : ℂ}
    (h : Θr x - x / s ^ 3 * Θr (x / s ^ 2) = 1) :
    n23_ThatOf s Θr x - x / s ^ 3 * n23_ThatOf s Θr (x / s ^ 2) = n23_Hi s (x / s ^ 2) := by
  simp only [n23_ThatOf]
  linear_combination qPochhammerInf (s ^ 4) (s ^ 4) * h - n23_Tt_rel hs0 hs x

/-- **Theorem 86 (c)** (v85) over `ℂ`: let `Λ` be closed under `ζ ↦ −ζ` and `ζ ↦ ζQ^{−1/2}`
and `Θr(ζ) − ζQ^{−3/4}·Θr(ζQ^{−1/2}) = 1` on `Λ`. With `𝒯̂ = (Q; Q)∞·Θr − Tt` and
`Ĝ = ½[Hi(−ζ)·𝒯̂(ζ) + Hi(ζ)·𝒯̂(−ζ)]`, `z = −ζ²`:
`Ĝ(z) = 1 + (z/Q)·Ĝ(z/Q) − (z/Q²)·Ĝ(z/Q²)` for `ζ ∈ Λ`.

Scope: `Q = s⁴`, `0 < |s| < 1`; `Ĝ` is the function `n23_GhatOf s Θr` of `ζ`, so `Ĝ(z/Q)`
is its value at `ζ/s²` and `Ĝ(z/Q²)` its value at `ζ/s⁴`. `Θr` is a function on `ℂ` of which
only the values on `Λ` matter, and `Λ` is any subset of `ℂ` with the two closure properties
(the text has `Λ ⊂ ℂ^×`; this is not needed).

[formalises: v85 Theorem 86 (c)] -/
theorem n23_theorem86_c (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (Λ : Set ℂ) (hneg : ∀ ζ ∈ Λ, -ζ ∈ Λ)
    (hsh : ∀ ζ ∈ Λ, ζ / s ^ 2 ∈ Λ) (Θr : ℂ → ℂ)
    (hΘ : ∀ ζ ∈ Λ, Θr ζ - ζ / s ^ 3 * Θr (ζ / s ^ 2) = 1) {ζ : ℂ} (hζ : ζ ∈ Λ) :
    n23_GhatOf s Θr ζ = 1 + -ζ ^ 2 / s ^ 4 * n23_GhatOf s Θr (ζ / s ^ 2) -
      -ζ ^ 2 / (s ^ 4) ^ 2 * n23_GhatOf s Θr (ζ / s ^ 4) := by
  -- `Hi(ζ′)·Ĝ(ζ) + c·Hi(ζ)·Ĝ(ζ′) = 𝒯̂(ζ)`
  have S1 : ∀ x ∈ Λ, n23_Hi s (x / s ^ 2) * n23_GhatOf s Θr x +
      x / s ^ 3 * n23_Hi s x * n23_GhatOf s Θr (x / s ^ 2) = n23_ThatOf s Θr x := by
    intro x hx
    have f1 := n23_Hi_pair hs0 hs x
    have f2 := n23_ThatOf_rel hs0 hs (hΘ x hx)
    have f2m := n23_ThatOf_rel hs0 hs (hΘ (-x) (hneg x hx))
    rw [neg_div, neg_div] at f2m
    simp only [n23_GhatOf]
    linear_combination (-(n23_Hi s x * n23_Hi s (-(x / s ^ 2))) / 2) * f2 +
      (n23_Hi s x * n23_Hi s (x / s ^ 2) / 2) * f2m + (n23_ThatOf s Θr x / 2) * f1
  -- `Hi(ζ′)` times the equation
  have S2 : ∀ x ∈ Λ, n23_Hi s (x / s ^ 2) * (n23_GhatOf s Θr x -
      (1 + -x ^ 2 / s ^ 4 * n23_GhatOf s Θr (x / s ^ 2) -
        -x ^ 2 / (s ^ 4) ^ 2 * n23_GhatOf s Θr (x / s ^ 2 / s ^ 2))) = 0 := by
    intro x hx
    have s1 := S1 x hx
    have s1' := S1 (x / s ^ 2) (hsh x hx)
    have f2 := n23_ThatOf_rel hs0 hs (hΘ x hx)
    have f3 := n23_Hi_three hs0 hs x
    rw [show x / s ^ 4 = x / s ^ 2 / s ^ 2 by rw [div_div, ← pow_add]] at f3
    linear_combination (norm := (field_simp; ring))
      s1 - x / s ^ 3 * s1' + f2 - x / s ^ 3 * n23_GhatOf s Θr (x / s ^ 2) * f3
  have e1 := S2 ζ hζ
  have e2 := S2 (-ζ) (hneg ζ hζ)
  simp only [neg_div, neg_sq, n23_GhatOf_neg] at e2
  have e4 : ζ / s ^ 2 / s ^ 2 = ζ / s ^ 4 := by rw [div_div, ← pow_add]
  rw [e4] at e1 e2
  have f1 := n23_Hi_pair hs0 hs ζ
  linear_combination (1 / 2 * n23_Hi s ζ) * e2 + (1 / 2 * n23_Hi s (-ζ)) * e1 -
    (1 / 2 * (n23_GhatOf s Θr ζ - (1 + -ζ ^ 2 / s ^ 4 * n23_GhatOf s Θr (ζ / s ^ 2) -
      -ζ ^ 2 / (s ^ 4) ^ 2 * n23_GhatOf s Θr (ζ / s ^ 4)))) * f1

end MockTheta.N23
