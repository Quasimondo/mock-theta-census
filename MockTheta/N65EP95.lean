module

public import QSeries.Analytic.ThetaFunctionalEq
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.QPochhammerInf
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v114 Lemma P95 (i), (iii): the second solution `ℱ̃`, analytically

For `p ∈ ℂ` with `0 < |p| < 1` and `y ≠ 0`:

* `ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r` (`n65e_F`, entire in `y`);
* `ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k` (`n65e_Ft`);
* `P(y) = (−p/y; p²)∞` (`n65e_P`), which vanishes exactly at `y = −p^{2i+1}`, `i ≥ 0`;
* `E(y) = Σ_{k≥1} y^{−k}p^{k(k−1)}(−p^{2k+1}/y; p²)∞` (`n65e_E`, holomorphic on `y ≠ 0`), with
  `ℱ̃·P = −(1 − p)·E` off the zeros of `P`.

`E(y) + P(y) = p²y·E(p²y)` and `ℱP = (1 − p)P + p²y·(ℱP)(p²y)` hold for all `y ≠ 0`, so
`D = ℱP + (1 − p)E` satisfies `D(y) = p²y·D(p²y)` and is a multiple of the theta function
`j(−yp²; p²)` (`QSeries.Analytic.eq_mul_jacobi_of_functionalEq`); the constant comes from
`y = −1/p`, where `ℱ(−1/p) = 1 − p` and `ℱ̃(−1/p) = −(1 − p)((p; p²)∞ − 1)` (Euler).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N65

open Complex Filter Topology Finset QSeries.Analytic

/-- `ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r`. -/
def n65e_F (p y : ℂ) : ℂ := ∑' r : ℕ, y ^ r * p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r

/-- The term `y^{−k}p^{k(k−1)}/(−p/y; p²)_k` of `ℱ̃` (with `k + 1` for `k`). -/
def n65e_ftT (p y : ℂ) (k : ℕ) : ℂ :=
  y⁻¹ ^ (k + 1) * p ^ ((k + 1) * k) / qPochhammer (-p / y) (p ^ 2) (k + 1)

/-- `ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k`. -/
def n65e_Ft (p y : ℂ) : ℂ := -(1 - p) * ∑' k : ℕ, n65e_ftT p y k

/-- `P(y) = (−p/y; p²)∞`. -/
def n65e_P (p y : ℂ) : ℂ := qPochhammerInf (-p / y) (p ^ 2)

/-- The term `y^{−k}p^{k(k−1)}(−p^{2k+1}/y; p²)∞` of `E` (with `k + 1` for `k`). -/
def n65e_eT (p y : ℂ) (k : ℕ) : ℂ :=
  y⁻¹ ^ (k + 1) * p ^ ((k + 1) * k) * qPochhammerInf (-p / y * (p ^ 2) ^ (k + 1)) (p ^ 2)

/-- `E(y) = Σ_{k≥1} y^{−k}p^{k(k−1)}(−p^{2k+1}/y; p²)∞ = ℱ̃(y)·P(y)/(−(1 − p))`. -/
def n65e_E (p y : ℂ) : ℂ := ∑' k : ℕ, n65e_eT p y k

/-- Ramanujan's `j(x; q) = (x; q)∞(q/x; q)∞(q; q)∞`. -/
def n65e_j (x q : ℂ) : ℂ := qPochhammerInf x q * qPochhammerInf (q / x) q * qPochhammerInf q q

variable {p : ℂ}

lemma n65e_choose (k : ℕ) : (k + 1) * k = 2 * (k + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k]
  exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm

section Basic

variable (hp : ‖p‖ < 1)
include hp

lemma n65e_nq : ‖p ^ 2‖ < 1 := by
  rw [norm_pow]; nlinarith [norm_nonneg p]

lemma n65e_P_split (y : ℂ) (n : ℕ) :
    n65e_P p y = qPochhammer (-p / y) (p ^ 2) n *
      qPochhammerInf (-p / y * (p ^ 2) ^ n) (p ^ 2) :=
  qPochhammerInf_eq_qPochhammer_mul _ (n65e_nq hp) n

/-- `ℱ̃`'s term times `P` is `E`'s term. -/
lemma n65e_ftT_mul_P {y : ℂ} (hP : n65e_P p y ≠ 0) (k : ℕ) :
    n65e_ftT p y k * n65e_P p y = n65e_eT p y k := by
  rw [n65e_P_split hp y (k + 1)] at hP ⊢
  have h1 : qPochhammer (-p / y) (p ^ 2) (k + 1) ≠ 0 := left_ne_zero_of_mul hP
  rw [n65e_ftT, n65e_eT, div_mul_eq_mul_div, div_eq_iff h1]
  ring

/-- `P(p²y) = (1 + 1/(yp))·P(y)`. -/
lemma n65e_P_shift {y : ℂ} (hp0 : p ≠ 0) (hy : y ≠ 0) :
    n65e_P p (p ^ 2 * y) = (1 + 1 / (y * p)) * n65e_P p y := by
  rw [n65e_P, qPochhammerInf_eq_one_sub_mul _ (n65e_nq hp), n65e_P]
  congr 1
  · field_simp; ring
  · congr 1; field_simp

/-- The zeros of `P`: `P(y) = 0 ↔ y = −p^{2i+1}` for some `i ≥ 0`. -/
lemma n65e_P_eq_zero_iff (y : ℂ) (hy : y ≠ 0) :
    n65e_P p y = 0 ↔ ∃ i : ℕ, y = -p ^ (2 * i + 1) := by
  rw [n65e_P, qPochhammerInf_eq_zero_iff _ (n65e_nq hp)]
  refine exists_congr fun i ↦ ?_
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hy, ← pow_mul, pow_succ]
  constructor <;> intro h <;> linear_combination -h

end Basic

/-! ### Bounds and holomorphy of `E` -/

lemma n65e_norm_arg_le (hp : ‖p‖ < 1) {y : ℂ} (k : ℕ) :
    ‖-p / y * (p ^ 2) ^ (k + 1)‖ ≤ ‖p‖ / ‖y‖ := by
  rw [norm_mul, norm_div, norm_neg, norm_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    (by nlinarith [norm_nonneg p]))

/-- `|E_k(y)| ≤ exp(|p|/(r(1 − |p|²)))·(|p|²)^{C(k+1,2)}·r^{−k−1}` for `|y| ≥ r > 0`. -/
lemma n65e_norm_eT_le (hp : ‖p‖ < 1) {r : ℝ} (hr : 0 < r) {y : ℂ} (hy : r ≤ ‖y‖) (k : ℕ) :
    ‖n65e_eT p y k‖ ≤ Real.exp (‖p‖ / r / (1 - ‖p ^ 2‖)) *
      ((‖p‖ ^ 2) ^ (k + 1).choose 2 * r⁻¹ ^ (k + 1)) := by
  have hy0 : 0 < ‖y‖ := hr.trans_le hy
  have hq := n65e_nq hp
  rw [n65e_eT, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
  have h1 := norm_qPochhammerInf_le (-p / y * (p ^ 2) ^ (k + 1)) hq
  have h2 : Real.exp (‖-p / y * (p ^ 2) ^ (k + 1)‖ / (1 - ‖p ^ 2‖)) ≤
      Real.exp (‖p‖ / r / (1 - ‖p ^ 2‖)) := by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by linarith))
    exact (n65e_norm_arg_le hp k).trans (div_le_div_of_nonneg_left (norm_nonneg _) hr hy)
  have h3 : ‖p‖ ^ ((k + 1) * k) = (‖p‖ ^ 2) ^ (k + 1).choose 2 := by
    rw [← pow_mul, n65e_choose]
  have h4 : ‖y‖⁻¹ ^ (k + 1) ≤ r⁻¹ ^ (k + 1) := by gcongr
  rw [h3]
  calc ‖y‖⁻¹ ^ (k + 1) * (‖p‖ ^ 2) ^ (k + 1).choose 2 * ‖qPochhammerInf _ (p ^ 2)‖
      ≤ r⁻¹ ^ (k + 1) * (‖p‖ ^ 2) ^ (k + 1).choose 2 * Real.exp (‖p‖ / r / (1 - ‖p ^ 2‖)) := by
        gcongr; exact h1.trans h2
    _ = _ := by ring

lemma n65e_summable_bound (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (R : ℝ) :
    Summable fun k : ℕ ↦ (‖p‖ ^ 2) ^ (k + 1).choose 2 * R ^ (k + 1) := by
  have hρ0 : 0 < ‖p‖ ^ 2 := by positivity
  have hρ : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  exact (summable_nat_add_iff 1).mpr (summable_pow_choose_two_mul_pow hρ0 hρ R)

lemma n65e_summable_eT (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    Summable (n65e_eT p y) :=
  Summable.of_norm_bounded (((n65e_summable_bound hp hp0 ‖y‖⁻¹).mul_left _))
    fun k ↦ n65e_norm_eT_le hp (norm_pos_iff.mpr hy) le_rfl k

lemma n65e_differentiableAt_eT (hp : ‖p‖ < 1) (k : ℕ) {y : ℂ} (hy : y ≠ 0) :
    DifferentiableAt ℂ (fun y ↦ n65e_eT p y k) y := by
  unfold n65e_eT
  refine ((differentiableAt_inv hy).pow _ |>.mul_const _).mul ?_
  refine (differentiable_qPochhammerInf (n65e_nq hp)).differentiableAt.comp y ?_
  exact ((differentiableAt_const _).div differentiableAt_id hy).mul_const _

lemma n65e_differentiableOn_E (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    DifferentiableOn ℂ (n65e_E p) {0}ᶜ := by
  intro y hy
  have hy0 : y ≠ 0 := hy
  set r := ‖y‖ / 2
  have hr : 0 < r := by positivity
  have hU : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hyU : y ∈ {z : ℂ | r < ‖z‖} := by
    simp only [Set.mem_ofPred_eq, r]; linarith [norm_pos_iff.mpr hy0]
  have h := differentiableOn_tsum_of_summable_norm
    ((n65e_summable_bound hp hp0 r⁻¹).mul_left (Real.exp (‖p‖ / r / (1 - ‖p ^ 2‖))))
    (fun k z hz ↦ (n65e_differentiableAt_eT hp k (by
      rintro rfl; simp only [Set.mem_ofPred_eq, norm_zero] at hz; linarith)).differentiableWithinAt)
    hU (fun k z hz ↦ n65e_norm_eT_le hp hr (le_of_lt hz) k)
  exact (h y hyU).differentiableAt (hU.mem_nhds hyU) |>.differentiableWithinAt

lemma n65e_differentiableOn_P (hp : ‖p‖ < 1) : DifferentiableOn ℂ (n65e_P p) {0}ᶜ := by
  intro y hy
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (differentiable_qPochhammerInf (n65e_nq hp)).differentiableAt.comp y ?_
  exact (differentiableAt_const _).div differentiableAt_id hy

/-- `ℱ̃(y) = −(1 − p)·E(y)/P(y)` off the zeros of `P`, and the series of `ℱ̃` converges. -/
lemma n65e_hasSum_ftT (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) (hP : n65e_P p y ≠ 0) :
    HasSum (n65e_ftT p y) (n65e_E p y / n65e_P p y) := by
  have h := ((n65e_summable_eT hp hp0 hy).hasSum).div_const (n65e_P p y)
  refine h.congr_fun fun k ↦ ?_
  rw [← n65e_ftT_mul_P hp hP k]; field_simp

lemma n65e_Ft_eq (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) (hP : n65e_P p y ≠ 0) :
    n65e_Ft p y = -(1 - p) * (n65e_E p y / n65e_P p y) := by
  rw [n65e_Ft, (n65e_hasSum_ftT hp hp0 hy hP).tsum_eq]

/-! ### The functional equation of `E` -/

lemma n65e_eT_shift_zero (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    p ^ 2 * y * n65e_eT p (p ^ 2 * y) 0 = n65e_P p y := by
  rw [n65e_eT, n65e_P]
  simp only [zero_add, pow_one, mul_zero, pow_zero, mul_one]
  have e : -p / (p ^ 2 * y) * p ^ 2 = -p / y := by field_simp
  rw [e]; field_simp

lemma n65e_eT_shift_succ (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) (k : ℕ) :
    p ^ 2 * y * n65e_eT p (p ^ 2 * y) (k + 1) = n65e_eT p y k := by
  rw [n65e_eT, n65e_eT]
  have e : -p / (p ^ 2 * y) * (p ^ 2) ^ (k + 1 + 1) = -p / y * (p ^ 2) ^ (k + 1) := by
    field_simp; ring
  have e2 : p ^ ((k + 1 + 1) * (k + 1)) = p ^ ((k + 1) * k) * (p ^ 2) ^ (k + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e, e2, inv_pow, inv_pow,
    show (p ^ 2 * y) ^ (k + 1 + 1) = p ^ 2 * y * ((p ^ 2) ^ (k + 1) * y ^ (k + 1)) by ring]
  have aux : ∀ a b c X T : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a * ((a * (b * c))⁻¹ * (X * b) * T) = c⁻¹ * X * T := fun a b c X T ha hb hc ↦ by
    field_simp
  exact aux _ _ _ _ _ (mul_ne_zero (pow_ne_zero _ hp0) hy) (pow_ne_zero _ (pow_ne_zero _ hp0))
    (pow_ne_zero _ hy)

/-- `E(y) + P(y) = p²y·E(p²y)` for `y ≠ 0`. -/
lemma n65e_E_fe (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    n65e_E p y + n65e_P p y = p ^ 2 * y * n65e_E p (p ^ 2 * y) := by
  have hy2 : p ^ 2 * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hy
  have h := ((n65e_summable_eT hp hp0 hy2).hasSum).mul_left (p ^ 2 * y)
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one, sum_singleton] at h1
  simp_rw [n65e_eT_shift_succ hp0 hy, n65e_eT_shift_zero hp0 hy] at h1
  have := (n65e_summable_eT hp hp0 hy).hasSum.unique h1
  simp only [n65e_E]
  linear_combination this

/-! ### `ℱ` -/

/-- `‖(a; q)_n‖ ≥ (|q|; |q|)∞` for `‖a‖ ≤ ‖q‖ < 1`. -/
lemma n65e_norm_poch_ge {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ ≤ ‖q‖) (n : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammer a q n‖ := by
  have hn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have h1 := qPochhammerInf_norm_le_norm_qPochhammer hn n
  rw [Real.norm_of_nonneg (norm_nonneg q)] at h1
  refine h1.trans ?_
  rw [qPochhammer, qPochhammer, norm_prod, norm_prod]
  refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have h0 : ‖q‖ * ‖q‖ ^ i ≤ 1 := mul_pow_le_one' hq.le (norm_nonneg q) hq.le i
  rw [Real.norm_of_nonneg (by linarith)]
  have := norm_sub_norm_le (1 : ℂ) (a * q ^ i)
  rw [norm_one, norm_mul, norm_pow] at this
  have : ‖a‖ * ‖q‖ ^ i ≤ ‖q‖ * ‖q‖ ^ i := by gcongr
  linarith

/-- The coefficient `c_r = p^{r²+r}/(p³; p²)_r`. -/
def n65e_c (p : ℂ) (r : ℕ) : ℂ := p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r

lemma n65e_norm_p3 : ‖p ^ 3‖ ≤ ‖p ^ 2‖ ∨ 1 ≤ ‖p‖ := by
  rcases le_or_gt 1 ‖p‖ with h | h
  · exact Or.inr h
  · left; rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) h.le (by norm_num)

lemma n65e_poch3_ne (hp : ‖p‖ < 1) (r : ℕ) : qPochhammer (p ^ 3) (p ^ 2) r ≠ 0 := by
  have hq := n65e_nq hp
  have h3 : ‖p ^ 3‖ ≤ ‖p ^ 2‖ := (n65e_norm_p3 (p := p)).resolve_right (not_le.2 hp)
  intro h
  have := n65e_norm_poch_ge hq h3 r
  rw [h, norm_zero] at this
  exact (qPochhammerInf_norm_pos hq).not_ge this

lemma n65e_norm_cT_le (hp : ‖p‖ < 1) {R : ℝ} {y : ℂ} (hy : ‖y‖ ≤ R) (r : ℕ) :
    ‖y ^ r * p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r‖ ≤
      (qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖)⁻¹ * ((‖p‖ ^ 2) ^ r.choose 2 * R ^ r) := by
  have hq := n65e_nq hp
  have h3 : ‖p ^ 3‖ ≤ ‖p ^ 2‖ := (n65e_norm_p3 (p := p)).resolve_right (not_le.2 hp)
  have hpos := qPochhammerInf_norm_pos hq
  have hge := n65e_norm_poch_ge hq h3 r
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have h1 : ‖p‖ ^ (r ^ 2 + r) ≤ (‖p‖ ^ 2) ^ r.choose 2 := by
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (norm_nonneg _) hp.le ?_
    rw [Nat.choose_two_right]
    have := Nat.div_mul_le_self (r * (r - 1)) 2
    have : r * (r - 1) ≤ r ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  rw [div_le_iff₀ (hpos.trans_le hge)]
  calc ‖y‖ ^ r * ‖p‖ ^ (r ^ 2 + r) ≤ R ^ r * (‖p‖ ^ 2) ^ r.choose 2 := by gcongr
    _ = (qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖)⁻¹ * ((‖p‖ ^ 2) ^ r.choose 2 * R ^ r) *
          qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖ := by field_simp
    _ ≤ _ := by gcongr

lemma n65e_summable_F (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (y : ℂ) :
    Summable fun r : ℕ ↦ y ^ r * p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r := by
  have hρ0 : 0 < ‖p‖ ^ 2 := by positivity
  have hρ : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  exact Summable.of_norm_bounded ((summable_pow_choose_two_mul_pow hρ0 hρ ‖y‖).mul_left _)
    (n65e_norm_cT_le hp le_rfl)

lemma n65e_differentiable_F (hp : ‖p‖ < 1) (hp0 : p ≠ 0) : Differentiable ℂ (n65e_F p) := by
  intro y
  have hρ0 : 0 < ‖p‖ ^ 2 := by positivity
  have hρ : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  set R := ‖y‖ + 1
  have hU : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hyU : y ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have h := differentiableOn_tsum_of_summable_norm
    ((summable_pow_choose_two_mul_pow hρ0 hρ R).mul_left _)
    (fun r ↦ ((differentiable_id.pow r).mul_const _ |>.div_const _).differentiableOn) hU
    (fun r z hz ↦ n65e_norm_cT_le hp (by
      simp only [Metric.mem_ball, dist_zero_right] at hz; exact hz.le) r)
  exact (h y hyU).differentiableAt (hU.mem_nhds hyU)

/-- The recurrence `ℱ(y) = (1 − p) + p(1 + yp)·ℱ(p²y)`, for every `y`. -/
lemma n65e_F_rec (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (y : ℂ) :
    n65e_F p y = (1 - p) + p * (1 + y * p) * n65e_F p (p ^ 2 * y) := by
  have h1 := (n65e_summable_F hp hp0 y).hasSum
  have h2 := (n65e_summable_F hp hp0 (p ^ 2 * y)).hasSum
  have h1s := (hasSum_nat_add_iff' 1).mpr h1
  have h2s := (hasSum_nat_add_iff' 1).mpr h2
  simp only [range_one, sum_singleton, pow_zero, qPochhammer_zero, one_mul, div_one,
    zero_pow (two_ne_zero), add_zero] at h1s h2s
  have h3 := (h2s.mul_left p).add (h2.mul_left (p ^ 2 * y))
  have e : ∀ r : ℕ, y ^ (r + 1) * p ^ ((r + 1) ^ 2 + (r + 1)) /
      qPochhammer (p ^ 3) (p ^ 2) (r + 1) =
      p * ((p ^ 2 * y) ^ (r + 1) * p ^ ((r + 1) ^ 2 + (r + 1)) /
        qPochhammer (p ^ 3) (p ^ 2) (r + 1)) +
      p ^ 2 * y * ((p ^ 2 * y) ^ r * p ^ (r ^ 2 + r) / qPochhammer (p ^ 3) (p ^ 2) r) := by
    intro r
    have hne := n65e_poch3_ne hp r
    have hne1 := n65e_poch3_ne hp (r + 1)
    rw [qPochhammer_succ'] at hne1 ⊢
    have hf : 1 - p ^ 3 * (p ^ 2) ^ r ≠ 0 := right_ne_zero_of_mul hne1
    field_simp
    ring
  simp_rw [e] at h1s
  have := h1s.unique h3
  rw [n65e_F, n65e_F]
  linear_combination this

/-- `ℱ(−1/p) = 1 − p` (Lemma P94 (iv) of v113). -/
lemma n65e_F_neginv (hp : ‖p‖ < 1) (hp0 : p ≠ 0) : n65e_F p (-1 / p) = 1 - p := by
  rw [n65e_F_rec hp hp0]
  have : 1 + -1 / p * p = 0 := by field_simp; ring
  rw [this]; ring

/-! ### `D = ℱP + (1 − p)E` -/

/-- `D(y) = ℱ(y)P(y) + (1 − p)E(y) = (ℱ(y) − ℱ̃(y))·P(y)`. -/
def n65e_D (p y : ℂ) : ℂ := n65e_F p y * n65e_P p y + (1 - p) * n65e_E p y

lemma n65e_D_fe (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    n65e_D p y = p ^ 2 * y * n65e_D p (p ^ 2 * y) := by
  have hE := n65e_E_fe hp hp0 hy
  have hF := n65e_F_rec hp hp0 y
  have hP := n65e_P_shift hp hp0 hy
  rw [n65e_D, n65e_D, hP]
  have hyp : y * p ≠ 0 := mul_ne_zero hy hp0
  have e : p ^ 2 * y * (1 + 1 / (y * p)) = p * (1 + y * p) := by field_simp; ring
  linear_combination (n65e_P p y) * hF + (1 - p) * hE -
    n65e_F p (p ^ 2 * y) * n65e_P p y * e

lemma n65e_differentiableOn_D (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    DifferentiableOn ℂ (n65e_D p) {0}ᶜ :=
  ((n65e_differentiable_F hp hp0).differentiableOn.mul (n65e_differentiableOn_P hp)).add
    ((n65e_differentiableOn_E hp hp0).const_mul _)

lemma n65e_pinf_ne (hp : ‖p‖ < 1) : qPochhammerInf p (p ^ 2) ≠ 0 := by
  refine qPochhammerInf_ne_zero p (n65e_nq hp) fun i h ↦ ?_
  have := congrArg norm h
  rw [norm_mul, norm_pow, norm_pow, norm_one] at this
  have h1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
  have : ‖p‖ * (‖p‖ ^ 2) ^ i < 1 :=
    (mul_le_of_le_one_right (norm_nonneg p) (pow_le_one₀ (by positivity) h1)).trans_lt hp
  linarith

lemma n65e_p2inf_ne (hp : ‖p‖ < 1) : qPochhammerInf (p ^ 2) (p ^ 2) ≠ 0 := by
  have hq := n65e_nq hp
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have := congrArg norm h
  simp only [norm_mul, norm_pow, norm_one] at this hq
  have : ‖p‖ ^ 2 * (‖p‖ ^ 2) ^ i < 1 :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hq.le)).trans_lt hq
  linarith

/-- `ℱ̃(−1/p) = −(1 − p)((p; p²)∞ − 1)` (Lemma P95 (ii), the last value; Euler). -/
lemma n65e_hasSum_ftT_neginv (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    HasSum (n65e_ftT p (-1 / p)) (qPochhammerInf p (p ^ 2) - 1) := by
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero _ hp0
  have h := hasSum_qPochhammerInf_euler hq0 (n65e_nq hp) p
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one, sum_singleton, eulerCoeff, pow_zero, Nat.choose_zero_succ,
    qPochhammer_zero, mul_one, div_one] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [n65e_ftT]
  have e1 : -p / (-1 / p) = p ^ 2 := by field_simp
  have e2 : (-1 / p)⁻¹ = -p := by field_simp
  have e3 : p ^ ((k + 1) * k) = (p ^ 2) ^ (k + 1).choose 2 := by
    rw [← pow_mul, n65e_choose]
  rw [e1, e2, e3, neg_pow]
  ring

/-- `D(y) = (1 − p)/(p; p²)∞·j(−yp²; p²)` for `y ≠ 0`. -/
theorem n65e_D_eq (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    n65e_D p y = (1 - p) / qPochhammerInf p (p ^ 2) * n65e_j (-y * p ^ 2) (p ^ 2) := by
  have hq0 : p ^ 2 ≠ 0 := pow_ne_zero _ hp0
  have hfe : ∀ y : ℂ, y ≠ 0 → n65e_D p y = p ^ 2 * y * n65e_D p (p ^ 2 * y) :=
    fun y hy ↦ n65e_D_fe hp hp0 hy
  have H := fun y (hy : y ≠ 0) ↦
    eq_mul_jacobi_of_functionalEq hq0 (n65e_nq hp) (n65e_differentiableOn_D hp hp0) hfe hy
  set c := laurentCoeffPunct (n65e_D p) 0
  -- the constant, at `y = −1/p`
  have hm : (-1 / p : ℂ) ≠ 0 := by simp [hp0]
  have hPm : n65e_P p (-1 / p) = qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [n65e_P]; congr 1; field_simp
  have hPm0 : n65e_P p (-1 / p) ≠ 0 := hPm ▸ n65e_p2inf_ne hp
  have hEm : n65e_E p (-1 / p) = (qPochhammerInf p (p ^ 2) - 1) * n65e_P p (-1 / p) := by
    have := (n65e_hasSum_ftT hp hp0 hm hPm0).unique (n65e_hasSum_ftT_neginv hp hp0)
    rwa [div_eq_iff hPm0] at this
  have hDm : n65e_D p (-1 / p) =
      (1 - p) * qPochhammerInf (p ^ 2) (p ^ 2) * qPochhammerInf p (p ^ 2) := by
    rw [n65e_D, n65e_F_neginv hp hp0, hEm, hPm]; ring
  have hJm : qPochhammerInf (p ^ 2) (p ^ 2) * qPochhammerInf (-(p ^ 2) * (-1 / p)) (p ^ 2) *
      qPochhammerInf (-1 / (-1 / p)) (p ^ 2) =
      qPochhammerInf (p ^ 2) (p ^ 2) * qPochhammerInf p (p ^ 2) * qPochhammerInf p (p ^ 2) := by
    congr 2 <;> [congr 1; congr 1] <;> field_simp
  have hc : c = (1 - p) / qPochhammerInf p (p ^ 2) := by
    have h := H _ hm
    rw [hDm, hJm] at h
    have h2 := n65e_p2inf_ne hp
    have h1 := n65e_pinf_ne hp
    field_simp
    have : (1 - p) * qPochhammerInf (p ^ 2) (p ^ 2) * qPochhammerInf p (p ^ 2) =
        (c * qPochhammerInf p (p ^ 2)) * (qPochhammerInf (p ^ 2) (p ^ 2) *
          qPochhammerInf p (p ^ 2)) := by rw [h]; ring
    exact (mul_right_cancel₀ (mul_ne_zero h2 h1) (by linear_combination this)).symm
  rw [H y hy, hc, n65e_j]
  congr 1
  have e1 : -(p ^ 2) * y = -y * p ^ 2 := by ring
  have e2 : -1 / y = p ^ 2 / (-y * p ^ 2) := by field_simp
  rw [e1, e2]; ring

/-- **(iii)** `ℱ(y) − ℱ̃(y) = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞)` for `y ≠ 0` off the
poles `−p^{2i+1}` of `ℱ̃`. -/
theorem n65e_F_sub_Ft (hp : ‖p‖ < 1) (hp0 : p ≠ 0) {y : ℂ} (hy : y ≠ 0)
    (hP : n65e_P p y ≠ 0) :
    n65e_F p y - n65e_Ft p y =
      (1 - p) * n65e_j (-y * p ^ 2) (p ^ 2) / (qPochhammerInf p (p ^ 2) * n65e_P p y) := by
  have h1 := n65e_pinf_ne hp
  have e : n65e_F p y - n65e_Ft p y = n65e_D p y / n65e_P p y := by
    rw [n65e_Ft_eq hp hp0 hy hP, n65e_D]; field_simp; ring
  rw [e, n65e_D_eq hp hp0 hy]
  field_simp

end MockTheta.N65
