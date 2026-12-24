module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import Mathlib.Tactic

/-!
# A Gaussian against `cot(v/2)`: the trigonometric and the Poisson part

* `sin_mul_cos_half_eq`: `sin(nv)·cos(v/2) = P_n(v)·sin(v/2)` with the trigonometric polynomial
  `P_n(v) = Σ_{j<n}(cos(jv) + cos((j+1)v))` (`cotPoly`), so `sin(nv)cot(v/2) = P_n(v)`, and
  `∫₀^π P_n = π` for `n ≥ 1` (`integral_cotPoly`);
* `cotQ n v = 2cos(nv) − 2·sgn(n)P_{|n|}(v)`: for `sin(v/2) ≠ 0`,
  `e^{inv}K(v) + e^{−inv}K(−v) = cotQ n v` with `K(v) = 1 + i·cos(v/2)/sin(v/2)`
  (`cexp_mul_cotK_add`), `∫₀^π cotQ n = 2π` for `n ≤ 0` and `−2π` for `n ≥ 1`;
* `hasSum_gaussShift`: Poisson's formula for `H(u) = e^{−βu² + icu}` (`Re β > 0`, `c ∈ ℝ`):
  `Σ_{k∈ℤ} H(v + 2πk) = Σ_{n∈ℤ} a_n e^{inv}`, `a_n = (4πβ)^{−1/2}e^{−(n−c)²/(4β)}`
  (`gaussCoef`), and `Σ_n ‖a_n‖(2 + 4|n|) < ∞` (`summable_gaussCoef_mul`).
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-! ### The Dirichlet-type polynomial -/

/-- `P_n(v) = Σ_{j<n}(cos(jv) + cos((j+1)v))`. -/
def cotPoly (n : ℕ) (v : ℝ) : ℝ := ∑ j ∈ range n, (Real.cos (j * v) + Real.cos ((j + 1) * v))

/-- `sin(nv)·cos(v/2) = P_n(v)·sin(v/2)`. -/
theorem sin_mul_cos_half_eq (n : ℕ) (v : ℝ) :
    Real.sin (n * v) * Real.cos (v / 2) = cotPoly n v * Real.sin (v / 2) := by
  induction n with
  | zero => simp [cotPoly]
  | succ n ih =>
    rw [cotPoly, sum_range_succ, ← cotPoly, add_mul, ← ih]
    push_cast
    set x := (n : ℝ) * v
    set h := v / 2
    have hv : v = 2 * h := by rw [show h = v / 2 from rfl]; ring
    have e1 : ((n : ℝ) + 1) * v = x + 2 * h := by rw [show x = (n : ℝ) * v from rfl, hv]; ring
    rw [e1, Real.sin_add, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination (2 * Real.sin x * Real.cos h) * Real.sin_sq_add_cos_sq h

lemma abs_cotPoly_le (n : ℕ) (v : ℝ) : |cotPoly n v| ≤ 2 * n := by
  rw [cotPoly]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ range n, |Real.cos (j * v) + Real.cos ((j + 1) * v)| ≤ 2 := by
    intro j _
    have h1 := Real.abs_cos_le_one (j * v)
    have h2 := Real.abs_cos_le_one ((j + 1) * v)
    exact (abs_add_le _ _).trans (by linarith)
  refine (sum_le_sum this).trans ?_
  simp; linarith

@[fun_prop]
lemma continuous_cotPoly (n : ℕ) : Continuous (cotPoly n) := by
  unfold cotPoly; fun_prop

lemma integral_cos_nat_mul (m : ℕ) :
    ∫ v in (0 : ℝ)..π, Real.cos (m * v) = if m = 0 then π else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [intervalIntegral.integral_comp_mul_left (fun v ↦ Real.cos v) hm', integral_cos,
      mul_zero, Real.sin_zero, Real.sin_nat_mul_pi]
    simp [hm.ne']

theorem integral_cotPoly (n : ℕ) :
    ∫ v in (0 : ℝ)..π, cotPoly n v = if n = 0 then 0 else π := by
  have hc : ∀ m : ℕ, IntervalIntegrable (fun v : ℝ ↦ Real.cos (m * v)) volume 0 π := fun m ↦
    (by fun_prop : Continuous fun v : ℝ ↦ Real.cos (m * v)).intervalIntegrable _ _
  induction n with
  | zero => simp [cotPoly]
  | succ n ih =>
    have e : ∀ v, cotPoly (n + 1) v = cotPoly n v + (Real.cos (n * v) +
        Real.cos (((n + 1 : ℕ) : ℝ) * v)) := by
      intro v; rw [cotPoly, sum_range_succ, ← cotPoly]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add ((continuous_cotPoly n).intervalIntegrable _ _)
      ((hc n).add (hc (n + 1))), intervalIntegral.integral_add (hc n) (hc (n + 1)), ih,
      integral_cos_nat_mul, integral_cos_nat_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn.ne']

/-! ### The kernel `K(v) = 1 + i cot(v/2)` -/

lemma cast_toNat_of_nonneg {n : ℤ} (hn : 0 ≤ n) : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg hn

lemma cast_toNat_neg {n : ℤ} (hn : n < 0) : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
  have : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by lia)
  exact_mod_cast this

/-- `K(v) = 1 + i·cos(v/2)/sin(v/2)`. -/
def cotK (v : ℝ) : ℂ := 1 + I * ((Real.cos (v / 2) / Real.sin (v / 2) : ℝ) : ℂ)

/-- `sgn(n)·P_{|n|}(v)`, which is `sin(nv)cot(v/2)`. -/
def cotS (n : ℤ) (v : ℝ) : ℝ := if 0 ≤ n then cotPoly n.toNat v else -cotPoly (-n).toNat v

/-- `Q_n(v) = 2cos(nv) − 2 sin(nv)cot(v/2)`, a trigonometric polynomial. -/
def cotQ (n : ℤ) (v : ℝ) : ℝ := 2 * Real.cos (n * v) - 2 * cotS n v

lemma sin_mul_cos_half_eq_int (n : ℤ) (v : ℝ) :
    Real.sin (n * v) * Real.cos (v / 2) = cotS n v * Real.sin (v / 2) := by
  rw [cotS]
  split_ifs with hn
  · have := sin_mul_cos_half_eq n.toNat v
    rwa [cast_toNat_of_nonneg hn] at this
  · have := sin_mul_cos_half_eq (-n).toNat v
    rw [cast_toNat_neg (by lia)] at this
    rw [neg_mul, Real.sin_neg, neg_mul] at this
    linarith

theorem cexp_mul_cotK_add (n : ℤ) {v : ℝ} (hv : Real.sin (v / 2) ≠ 0) :
    cexp (I * n * v) * cotK v + cexp (I * n * -v) * cotK (-v) = (cotQ n v : ℂ) := by
  have h := sin_mul_cos_half_eq_int n v
  have hc : Real.cos (v / 2) / Real.sin (v / 2) * Real.sin (n * v) = cotS n v := by
    rw [div_mul_eq_mul_div, div_eq_iff hv, mul_comm]; exact h
  have hK : Real.cos (-v / 2) / Real.sin (-v / 2) = -(Real.cos (v / 2) / Real.sin (v / 2)) := by
    rw [show -v / 2 = -(v / 2) by ring, Real.cos_neg, Real.sin_neg, div_neg]
  have e1 : cexp (I * n * v) = Real.cos (n * v) + Real.sin (n * v) * I := by
    rw [show I * n * v = ((n * v : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin]
  have e2 : cexp (I * n * -v) = Real.cos (n * v) - Real.sin (n * v) * I := by
    rw [show I * n * -v = ((-(n * v) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring
  rw [cotK, cotK, cotQ, hK, ← hc, e1, e2]
  simp only [ofReal_neg, ofReal_sub, ofReal_mul, ofReal_ofNat]
  generalize ((Real.cos (v / 2) / Real.sin (v / 2) : ℝ) : ℂ) = t
  generalize ((Real.sin (n * v) : ℝ) : ℂ) = b
  linear_combination (2 * t * b) * I_sq

lemma continuous_cotQ (n : ℤ) : Continuous (cotQ n) := by
  unfold cotQ cotS
  split_ifs <;> fun_prop (disch := exact continuous_cotPoly _)

lemma abs_cotQ_le (n : ℤ) (v : ℝ) : |cotQ n v| ≤ 2 + 4 * |(n : ℝ)| := by
  rw [cotQ]
  have h1 := Real.abs_cos_le_one (n * v)
  have h2 : |cotS n v| ≤ 2 * |(n : ℝ)| := by
    rw [cotS]
    split_ifs with hn
    · refine (abs_cotPoly_le _ _).trans ?_
      rw [show ((n.toNat : ℕ) : ℝ) = (n : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn,
        abs_of_nonneg (by exact_mod_cast hn)]
    · rw [abs_neg]
      refine (abs_cotPoly_le _ _).trans ?_
      rw [cast_toNat_neg (by lia), abs_of_neg (by exact_mod_cast (show n < 0 by lia))]
  calc |2 * Real.cos (n * v) - 2 * cotS n v| ≤ |2 * Real.cos (n * v)| + |2 * cotS n v| :=
        abs_sub _ _
    _ ≤ 2 + 4 * |(n : ℝ)| := by rw [abs_mul, abs_mul]; norm_num; linarith

/-- `∫₀^π Q_n = 2π` for `n ≤ 0`, `−2π` for `n ≥ 1`. -/
theorem integral_cotQ (n : ℤ) :
    ∫ v in (0 : ℝ)..π, cotQ n v = if n ≤ 0 then 2 * π else -(2 * π) := by
  have hcos : ∀ m : ℤ, ∫ v in (0 : ℝ)..π, Real.cos (m * v) = if m = 0 then π else 0 := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · have := integral_cos_nat_mul m.toNat
      rw [cast_toNat_of_nonneg hm] at this
      rw [this]; simp only [Int.toNat_eq_zero]; split_ifs <;> first | rfl | lia
    · have := integral_cos_nat_mul (-m).toNat
      rw [cast_toNat_neg hm] at this
      simp_rw [neg_mul, Real.cos_neg] at this
      rw [this]; simp only [Int.toNat_eq_zero]; split_ifs <;> first | rfl | lia
  have hS : ∫ v in (0 : ℝ)..π, cotS n v = if 0 < n then π else if n = 0 then 0 else -π := by
    unfold cotS
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp only [show ¬ (0 ≤ n) by lia, ite_false, intervalIntegral.integral_neg,
        integral_cotPoly, show ¬ (0 < n) by lia, show n ≠ 0 by lia]
      simp only [Int.toNat_eq_zero]; split_ifs <;> first | rfl | lia
    · simp [cotPoly]
    · simp only [show (0 ≤ n) by lia, ite_true, integral_cotPoly, hn]
      simp only [Int.toNat_eq_zero]; split_ifs <;> first | rfl | lia
  unfold cotQ
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hcos, hS]
  · rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [show n ≠ 0 by lia, show ¬ (0 < n) by lia, hn.le]
    · simp
    · simp [show n ≠ 0 by lia, hn, show ¬ (n ≤ 0) by lia]
  · exact ((by fun_prop : Continuous fun v : ℝ ↦ 2 * Real.cos (n * v))).intervalIntegrable _ _
  · refine (Continuous.intervalIntegrable ?_ _ _)
    unfold cotS; split_ifs <;> fun_prop (disch := exact continuous_cotPoly _)

/-! ### Poisson's formula for the shifted Gaussian -/

/-- `H(u) = e^{−βu² + icu}`. -/
def gaussShift (β : ℂ) (c u : ℝ) : ℂ := cexp (-β * (u : ℂ) ^ 2 + I * c * u)

/-- `a_n = (4πβ)^{−1/2}e^{−(n−c)²/(4β)}`. -/
def gaussCoef (β : ℂ) (c : ℝ) (n : ℤ) : ℂ :=
  1 / (4 * π * β) ^ (1 / 2 : ℂ) * cexp (-((n : ℂ) - c) ^ 2 / (4 * β))

lemma gaussShift_shift (β : ℂ) (c v : ℝ) (k : ℤ) :
    gaussShift β c (v + 2 * π * k) = cexp (-β * (v : ℂ) ^ 2 + I * c * v) *
      cexp (-π * (4 * π * β) * (k : ℂ) ^ 2 + 2 * π * (-2 * β * v + I * c) * k) := by
  rw [gaussShift, ← Complex.exp_add]; congr 1; push_cast; ring

lemma summable_cexp_quadratic {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Summable (fun k : ℤ ↦ cexp (-π * a * (k : ℂ) ^ 2 + 2 * π * b * k)) := by
  have h := (summable_jacobiTheta₂_term_iff (-I * b) (I * a)).2 (by simpa using ha)
  refine h.congr fun k ↦ ?_
  rw [jacobiTheta₂_term]; congr 1
  linear_combination (-(π : ℂ) * k * (2 * b - a * k)) * I_sq

theorem hasSum_gaussShift {β : ℂ} (hβ : 0 < β.re) (c v : ℝ) :
    HasSum (fun k : ℤ ↦ gaussShift β c (v + 2 * π * k))
      (∑' n : ℤ, gaussCoef β c n * cexp (I * n * v)) := by
  have ha : 0 < (4 * π * β).re := by
    rw [show (4 * π * β : ℂ) = ((4 * π : ℝ) : ℂ) * β by push_cast; ring, re_ofReal_mul]
    positivity
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  simp_rw [gaussShift_shift]
  have hs := (summable_cexp_quadratic ha (-2 * β * v + I * c)).hasSum.mul_left
    (cexp (-β * (v : ℂ) ^ 2 + I * c * v))
  convert hs using 1
  rw [Complex.tsum_exp_neg_quadratic ha, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; ext n
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hexp : -((n : ℂ) - c) ^ 2 / (4 * β) + I * n * v = -β * (v : ℂ) ^ 2 + I * c * v +
      -π / (4 * π * β) * ((n : ℂ) + I * (-2 * β * v + I * c)) ^ 2 := by
    have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have h4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    field_simp
    ring_nf
    rw [h3, h4, I_sq]; ring
  rw [gaussCoef, mul_assoc, ← Complex.exp_add, hexp, Complex.exp_add]
  ring

/-- `Σ_n ‖a_n‖(2 + 4|n|) < ∞`. -/
theorem summable_gaussCoef_mul {β : ℂ} (hβ : 0 < β.re) (c : ℝ) :
    Summable (fun n : ℤ ↦ ‖gaussCoef β c n‖ * (2 + 4 * |(n : ℝ)|)) := by
  set r : ℝ := (1 / (4 * β)).re with hr
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hrpos : 0 < r := by
    rw [hr, one_div, inv_re]
    refine div_pos (by simpa using hβ) (normSq_pos.2 (mul_ne_zero (by norm_num) hβ0))
  set t : ℝ := r / π
  have ht : 0 < t := div_pos hrpos Real.pi_pos
  have hn : ∀ n : ℤ, ‖cexp (-((n : ℂ) - c) ^ 2 / (4 * β))‖ = Real.exp (-π * (n + -c) ^ 2 * t) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    rw [show -((n : ℂ) - c) ^ 2 / (4 * β) = (((-((n : ℝ) - c) ^ 2) : ℝ) : ℂ) * (1 / (4 * β)) by
      push_cast; ring, re_ofReal_mul, show t = r / π from rfl]
    field_simp; ring
  have h0 := HurwitzKernelBounds.summable_f_int 0 (-c) ht
  have h1 := HurwitzKernelBounds.summable_f_int 1 (-c) ht
  have hsum := ((h0.mul_left (2 + 4 * |c|)).add (h1.mul_left 4)).mul_left
    ‖1 / (4 * π * β) ^ (1 / 2 : ℂ)‖
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, pow_one]
  rw [gaussCoef, norm_mul, hn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hab : |(n : ℝ)| ≤ |(n : ℝ) + -c| + |c| := by
    calc |(n : ℝ)| = |((n : ℝ) + -c) + c| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have he := Real.exp_pos (-π * ((n : ℝ) + -c) ^ 2 * t)
  nlinarith

end QSeries.Analytic
