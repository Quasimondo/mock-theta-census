module

public import MockTheta.N27Mu
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.ThetaOddRoot
public import QSeries.Analytic.RecurrenceSum
import Mathlib.Tactic

/-!
# Summability of the series of the reduced forms of Theorems 37 (v55), 38 (v56)

For `Im x < 0` (`|Q| < 1`, `|P| < 1`, `‖P‖ = e^L`, `L = Re(πi/x) < 0`, `n27_red_L`):

* `n27_red_summable_NQ`: the series `N_Q(v)` (`n27_NQ`);
* `n27_red_summable_Cof`, `n27_red_summable_Eof`: the series `C[r](a)`, `E[r](a)` (`n27_Cof`,
  `n27_Eof`) for coefficients with `‖r_k‖ ≤ C·e^{Lk²}`; this holds for `ρ_k(w̃)`
  (`n27_red_norm_rho_le`, every `w̃`) and for `ρ″_k` (`n27_red_norm_rho2_le`), so
  `n27_red_summable_Cof_rho`, `n27_red_summable_Cof_rho2`, `n27_red_summable_Eof_rho`,
  `n27_red_summable_Eof_rho2`;
* `n27_red_summable_Q0`, `n27_red_summable_Q1`: the (outer) series over `j` of the finite sums
  over `m < j` in `𝒬₀^{c₀}(a)`, `𝒬₁(a)` (`n27_Q0`, `n27_Q1`);
* `n27_Cof_rho2_eq`, `n27_Cof_rho_one_eq`: the explicit forms of `C″ = C[ρ″]` and `C = C[ρ(1)]`
  stated in v55 §3.

Every term is bounded by `C·e^{Ak² + bk + c}` with `A < 0` (`n27_red_summable_of_le`).
-/

@[expose] public section

open Complex Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.Analytic

variable {x : ℂ}

/-! ### Generic bounds -/

/-- `Σ_k e^{Ak² + bk + c} < ∞` for `A < 0`. -/
lemma n27_red_summable_exp_quad {A : ℝ} (hA : A < 0) (b c : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (A * (k : ℝ) ^ 2 + b * k + c) := by
  have h := (summable_exp_neg_quad_real (a := -A) (by linarith) b).comp_injective
    (Nat.cast_injective (R := ℤ))
  refine (h.mul_left (Real.exp c)).congr fun k ↦ ?_
  simp only [Function.comp, Int.cast_natCast]
  rw [← Real.exp_add]
  congr 1
  ring

/-- A series dominated by `C·e^{Ak² + bk + c}`, `A < 0`, converges. -/
lemma n27_red_summable_of_le {f : ℕ → ℂ} {A b c C : ℝ} (hA : A < 0)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ C * Real.exp (A * (k : ℝ) ^ 2 + b * k + c)) : Summable f :=
  Summable.of_norm_bounded ((n27_red_summable_exp_quad hA b c).mul_left C) hf

/-- The finite sums `Σ_{m<j} f(j, m)` with `‖f(j, m)‖ ≤ C·e^{Aj² + bj + c}` form a convergent
series for `A < 0`. -/
lemma n27_red_summable_range_sum {f : ℕ → ℕ → ℂ} {A b c C : ℝ} (hA : A < 0) (hC : 0 ≤ C)
    (hf : ∀ j m : ℕ, m < j → ‖f j m‖ ≤ C * Real.exp (A * (j : ℝ) ^ 2 + b * j + c)) :
    Summable fun j : ℕ ↦ ∑ m ∈ Finset.range j, f j m := by
  refine n27_red_summable_of_le (A := A) (b := b + 1) (c := c) (C := C) hA fun j ↦ ?_
  calc ‖∑ m ∈ Finset.range j, f j m‖ ≤ ∑ m ∈ Finset.range j, ‖f j m‖ := norm_sum_le _ _
    _ ≤ (Finset.range j).card • (C * Real.exp (A * (j : ℝ) ^ 2 + b * j + c)) :=
        Finset.sum_le_card_nsmul _ _ _ fun m hm ↦ hf j m (Finset.mem_range.1 hm)
    _ = (j : ℝ) * (C * Real.exp (A * (j : ℝ) ^ 2 + b * j + c)) := by
        rw [Finset.card_range, nsmul_eq_mul]
    _ ≤ Real.exp j * (C * Real.exp (A * (j : ℝ) ^ 2 + b * j + c)) := by
        gcongr
        linarith [Real.add_one_le_exp (j : ℝ)]
    _ = C * Real.exp (A * (j : ℝ) ^ 2 + (b + 1) * j + c) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- `‖1/(q; q)_n‖ ≤ 1/(‖q‖; ‖q‖)_∞`. -/
lemma n27_red_norm_inv_qPoch_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖((q; q)_n)⁻¹‖ ≤ ((‖q‖; ‖q‖)_∞)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (qPochhammerInf_norm_pos hq) (qPochhammerInf_norm_le_norm_qPochhammer hq n)

/-! ### The moduli of `P`, `Q` and their powers -/

/-- `L = Re(πi/x)`, so that `‖P‖ = e^L` and `‖P^α‖ = e^{αL}` for real `α`. -/
def n27_red_L (x : ℂ) : ℝ := (π * I / x).re

lemma n27_red_L_neg (hx : x.im < 0) : n27_red_L x < 0 := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_red_L, Complex.div_re]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    mul_im, zero_add, zero_div]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [Real.pi_pos]) hx)
    (normSq_pos.2 hx0)

lemma n27_red_norm_P (x : ℂ) : ‖n27_P x‖ = Real.exp (n27_red_L x) := Complex.norm_exp _

lemma n27_red_norm_P_lt_one (hx : x.im < 0) : ‖n27_P x‖ < 1 := by
  rw [n27_red_norm_P]
  exact Real.exp_lt_one_iff.2 (n27_red_L_neg hx)

lemma n27_red_norm_P2_lt_one (hx : x.im < 0) : ‖n27_P x ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (n27_red_norm_P_lt_one hx) two_ne_zero

lemma n27_red_norm_Q (x : ℂ) : ‖n27_Q x‖ = Real.exp (2 * π * x.im) := by
  rw [n27_Q, Complex.norm_exp]
  congr 1
  simp

lemma n27_red_norm_Q_lt_one (hx : x.im < 0) : ‖n27_Q x‖ < 1 := by
  rw [n27_red_norm_Q]
  exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

/-- `‖e^{r·w}‖ = e^{r·Re w}` for real `r`. -/
lemma n27_red_norm_exp_ofReal_mul (r : ℝ) (w : ℂ) : ‖cexp (r * w)‖ = Real.exp (r * w.re) := by
  rw [Complex.norm_exp, re_ofReal_mul]

lemma n27_red_norm_Qp (x : ℂ) (r : ℝ) : ‖n27_Qp x r‖ = Real.exp (r * (2 * π * x.im)) := by
  rw [n27_Qp, show -(2 * π * I * (r : ℂ) * x) = (r : ℂ) * (-(2 * π * I * x)) by ring,
    n27_red_norm_exp_ofReal_mul]
  congr 2
  simp

lemma n27_red_norm_Pp (x : ℂ) (r : ℝ) : ‖n27_Pp x r‖ = Real.exp (r * n27_red_L x) := by
  rw [n27_Pp, show π * I * (r : ℂ) / x = (r : ℂ) * (π * I / x) by ring,
    n27_red_norm_exp_ofReal_mul, n27_red_L]

lemma n27_red_norm_Pp_half (x : ℂ) (k : ℕ) :
    ‖n27_Pp x ((k + 1 / 2) ^ 2)‖ = Real.exp (((k : ℝ) + 1 / 2) ^ 2 * n27_red_L x) := by
  have e : ((k : ℂ) + 1 / 2) ^ 2 = ((((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, n27_red_norm_Pp]

lemma n27_red_norm_exp_half (x a : ℂ) (k : ℕ) :
    ‖cexp (-(2 * π * I * a * (k + 1 / 2) / x))‖ =
      Real.exp (((k : ℝ) + 1 / 2) * (-(2 * π * I * a / x)).re) := by
  rw [show -(2 * π * I * a * ((k : ℂ) + 1 / 2) / x) =
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (-(2 * π * I * a / x)) by push_cast; ring,
    n27_red_norm_exp_ofReal_mul]

lemma n27_red_norm_exp_nat_mul (w : ℂ) (n : ℕ) : ‖cexp (n * w)‖ = Real.exp (n * w.re) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, n27_red_norm_exp_ofReal_mul]

/-- `‖P^n‖ = e^{nL}`. -/
lemma n27_red_norm_P_pow (x : ℂ) (n : ℕ) : ‖n27_P x ^ n‖ = Real.exp (n * n27_red_L x) := by
  rw [norm_pow, n27_red_norm_P, Real.exp_nat_mul]

/-- `‖P^{e}‖ ≤ e^{k²L}` for `e ≥ k²`. -/
lemma n27_red_norm_P_pow_le (hx : x.im < 0) {k e : ℕ} (he : k ^ 2 ≤ e) :
    ‖n27_P x ^ e‖ ≤ Real.exp (n27_red_L x * (k : ℝ) ^ 2) := by
  rw [norm_pow]
  calc ‖n27_P x‖ ^ e ≤ ‖n27_P x‖ ^ (k ^ 2) :=
        pow_le_pow_of_le_one (norm_nonneg _) (n27_red_norm_P_lt_one hx).le he
    _ = _ := by
        rw [n27_red_norm_P, ← Real.exp_nat_mul]
        push_cast
        ring_nf

/-- `‖c_j‖ ≤ e^{(j²/2)·2π·Im x}/(‖Q‖; ‖Q‖)_∞`. -/
lemma n27_red_norm_c_le (hx : x.im < 0) (j : ℕ) :
    ‖n27_c x j‖ ≤ ((‖n27_Q x‖; ‖n27_Q x‖)_∞)⁻¹ * Real.exp (π * x.im * (j : ℝ) ^ 2) := by
  have e : ((j : ℂ) ^ 2 / 2) = (((j : ℝ) ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [n27_c, div_eq_mul_inv, norm_mul, e, n27_red_norm_Qp]
  calc Real.exp ((j : ℝ) ^ 2 / 2 * (2 * π * x.im)) * ‖((n27_Q x; n27_Q x)_j)⁻¹‖
      = ‖((n27_Q x; n27_Q x)_j)⁻¹‖ * Real.exp (π * x.im * (j : ℝ) ^ 2) := by
        rw [mul_comm]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (n27_red_norm_inv_qPoch_le (n27_red_norm_Q_lt_one hx) j) (Real.exp_pos _).le

/-- `‖γ(a − ½ − i)‖ ≤ ‖(ix)^{−1/2}‖·e^{R₀}·e^{|R₁|k − Lk²}` for `i ≤ k`. -/
lemma n27_red_norm_gam_le (hx : x.im < 0) (a : ℂ) {i k : ℕ} (hik : i ≤ k) :
    ‖n27_gam x (a - 1 / 2 - i)‖ ≤
      ‖(I * x) ^ (-(1 / 2) : ℂ)‖ * Real.exp ((-(π * I * (a - 1 / 2) ^ 2 / x)).re) *
        Real.exp (|(2 * π * I * (a - 1 / 2) / x).re| * k - n27_red_L x * (k : ℝ) ^ 2) := by
  have hL := n27_red_L_neg hx
  have e : -(π * I * (a - 1 / 2 - i) ^ 2 / x) = -(π * I * (a - 1 / 2) ^ 2 / x) +
      ((i : ℝ) : ℂ) * (2 * π * I * (a - 1 / 2) / x) +
      (((i : ℝ) ^ 2 : ℝ) : ℂ) * (-(π * I / x)) := by push_cast; ring
  rw [n27_gam, norm_mul, Complex.norm_exp, e, add_re, add_re, re_ofReal_mul, re_ofReal_mul,
    neg_re]
  rw [mul_assoc (‖(I * x) ^ (-(1 / 2) : ℂ)‖), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  set R1 := (2 * π * I * (a - 1 / 2) / x).re
  have hi : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (i : ℝ) * R1 ≤ |R1| * k :=
    (mul_le_mul_of_nonneg_left (le_abs_self R1) hi0).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hi (abs_nonneg R1))
  have h2 : (i : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hi0 hi 2
  simp only [n27_red_L, neg_re] at *
  nlinarith [mul_le_mul_of_nonneg_right h2 (neg_nonneg.2 hL.le)]

/-! ### The coefficients `ρ_k(w̃)`, `ρ″_k` -/

/-- `‖ρ_k(w̃)‖ ≤ C·e^{Lk²}` for every `w̃` (no condition on `w̃`). -/
theorem n27_red_norm_rho_le (hx : x.im < 0) (ω : ℂ) :
    ∃ C : ℝ, ∀ k : ℕ, ‖n27_rho x ω k‖ ≤ C * Real.exp (n27_red_L x * (k : ℝ) ^ 2) := by
  have hP2 := n27_red_norm_P2_lt_one hx
  have h0 : Tendsto (fun k : ℕ ↦ n27_P x ^ (2 * k + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hP2).const_mul (n27_P x)
    rw [mul_zero] at this
    exact this.congr fun k ↦ by ring
  have ht : Tendsto (fun k : ℕ ↦ (1 - ω * n27_P x ^ (2 * k + 1))⁻¹) atTop
      (𝓝 ((1 - ω * 0)⁻¹)) := ((h0.const_mul ω).const_sub 1).inv₀ (by simp)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨‖ω‖ * ((‖n27_P x ^ 2‖; ‖n27_P x ^ 2‖)_∞)⁻¹ * ‖((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹‖ * B,
    fun k ↦ ?_⟩
  have h1 := n27_red_norm_inv_qPoch_le hP2 k
  have h2 : ‖(1 - ω * n27_P x ^ (2 * k + 1))⁻¹‖ ≤ B := hB _ ⟨k, rfl⟩
  have h3 := n27_red_norm_P_pow_le hx (k := k) (e := k ^ 2 + 3 * k + 1) (by omega)
  rw [n27_rho]
  simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_inv] at h1 h2 ⊢
  rw [norm_pow] at h3
  have := norm_nonneg ω
  have hD := (qPochhammerInf_norm_pos hP2).le
  rw [norm_pow] at hD
  have hD' : 0 ≤ ‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖⁻¹ * ((‖n27_P x‖ ^ 2; ‖n27_P x‖ ^ 2)_∞)⁻¹ :=
    mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 hD)
  calc ‖ω‖ * ‖n27_P x‖ ^ (k ^ 2 + 3 * k + 1) *
        ((‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖⁻¹ * ‖(n27_P x ^ 2; n27_P x ^ 2)_k‖⁻¹) *
          ‖1 - ω * n27_P x ^ (2 * k + 1)‖⁻¹)
      ≤ ‖ω‖ * Real.exp (n27_red_L x * (k : ℝ) ^ 2) *
        ((‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖⁻¹ * ((‖n27_P x‖ ^ 2; ‖n27_P x‖ ^ 2)_∞)⁻¹) * B) := by
        gcongr
    _ = _ := by ring

/-- `‖ρ″_k‖ ≤ C·e^{Lk²}`. -/
theorem n27_red_norm_rho2_le (hx : x.im < 0) :
    ∃ C : ℝ, ∀ k : ℕ, ‖n27_rho2 x k‖ ≤ C * Real.exp (n27_red_L x * (k : ℝ) ^ 2) := by
  have hP2 := n27_red_norm_P2_lt_one hx
  refine ⟨((‖n27_P x ^ 2‖; ‖n27_P x ^ 2‖)_∞)⁻¹ * ‖((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹‖,
    fun k ↦ ?_⟩
  have h1 := n27_red_norm_inv_qPoch_le hP2 k
  have h3 := n27_red_norm_P_pow_le hx (k := k) (e := k ^ 2 + k) (by omega)
  rw [n27_rho2]
  simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_inv] at h1 ⊢
  rw [norm_pow] at h3
  calc ‖n27_P x‖ ^ (k ^ 2 + k) *
        (‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖⁻¹ * ‖(n27_P x ^ 2; n27_P x ^ 2)_k‖⁻¹)
      ≤ Real.exp (n27_red_L x * (k : ℝ) ^ 2) *
        (‖(n27_P x ^ 2; n27_P x ^ 2)_∞‖⁻¹ * ((‖n27_P x‖ ^ 2; ‖n27_P x‖ ^ 2)_∞)⁻¹) := by
        gcongr
    _ = _ := by ring

/-! ### The series -/

/-- `N_Q(v) = Σ_j Q^{j²}vʲ/(Q; Q)_j` converges for every `v`. -/
theorem n27_red_summable_NQ (hx : x.im < 0) (v : ℂ) :
    Summable fun j : ℕ ↦ n27_Q x ^ (j ^ 2) * v ^ j / (n27_Q x; n27_Q x)_j := by
  have hQ := n27_red_norm_Q_lt_one hx
  refine (summable_norm_pow_mul_pow_mul hQ v (e := fun j ↦ j ^ 2)
    (fun j ↦ Nat.choose_le_pow j 2)
    (c := fun j ↦ ((n27_Q x; n27_Q x)_j)⁻¹)
    (n27_red_norm_inv_qPoch_le hQ)).of_norm.congr fun j ↦ ?_
  simp only [div_eq_mul_inv]
  ring

/-- `C[r](a)` converges if `‖r_k‖ ≤ C·e^{Lk²}`. -/
theorem n27_red_summable_Cof (hx : x.im < 0) {r : ℕ → ℂ} {C : ℝ}
    (hr : ∀ k : ℕ, ‖r k‖ ≤ C * Real.exp (n27_red_L x * (k : ℝ) ^ 2)) (a : ℂ) :
    Summable fun k : ℕ ↦ (-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) := by
  have hL := n27_red_L_neg hx
  set L := n27_red_L x
  set B := (-(2 * π * I * a / x)).re
  refine n27_red_summable_of_le (A := 2 * L) (b := L + B) (c := L / 4 + B / 2) (C := C)
    (by linarith) fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    n27_red_norm_Pp_half, n27_red_norm_exp_half]
  calc ‖r k‖ * Real.exp (((k : ℝ) + 1 / 2) ^ 2 * L) * Real.exp (((k : ℝ) + 1 / 2) * B)
      ≤ C * Real.exp (L * (k : ℝ) ^ 2) * Real.exp (((k : ℝ) + 1 / 2) ^ 2 * L) *
        Real.exp (((k : ℝ) + 1 / 2) * B) := by gcongr; exact hr k
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- `E[r](a)` converges if `‖r_k‖ ≤ C·e^{Lk²}`. -/
theorem n27_red_summable_Eof (hx : x.im < 0) {r : ℕ → ℂ} {C : ℝ}
    (hr : ∀ k : ℕ, ‖r k‖ ≤ C * Real.exp (n27_red_L x * (k : ℝ) ^ 2)) (a : ℂ) :
    Summable fun k : ℕ ↦ r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a - 1 / 2 - i) := by
  have hL := n27_red_L_neg hx
  have hC : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hr 0))
  set L := n27_red_L x
  set B := (-(2 * π * I * a / x)).re
  set G := ‖(I * x) ^ (-(1 / 2) : ℂ)‖ * Real.exp ((-(π * I * (a - 1 / 2) ^ 2 / x)).re)
  set R1 := |(2 * π * I * (a - 1 / 2) / x).re|
  have hG : 0 ≤ G := by positivity
  refine n27_red_summable_of_le (A := L) (b := L + B + R1 + 1) (c := L / 4 + B / 2)
    (C := C * G) hL fun k ↦ ?_
  have hs : ‖∑ i ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (k + i) * n27_gam x (a - 1 / 2 - i)‖ ≤
      Real.exp k * (G * Real.exp (R1 * k - L * (k : ℝ) ^ 2)) := by
    calc _ ≤ ∑ i ∈ Finset.Icc 1 k, ‖(-1 : ℂ) ^ (k + i) * n27_gam x (a - 1 / 2 - i)‖ :=
          norm_sum_le _ _
      _ ≤ (Finset.Icc 1 k).card • (G * Real.exp (R1 * k - L * (k : ℝ) ^ 2)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact n27_red_norm_gam_le hx a (Finset.mem_Icc.1 hi).2
      _ = (k : ℝ) * (G * Real.exp (R1 * k - L * (k : ℝ) ^ 2)) := by
          rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ _ := by
          gcongr
          linarith [Real.add_one_le_exp (k : ℝ)]
  rw [norm_mul, norm_mul, norm_mul, n27_red_norm_Pp_half, n27_red_norm_exp_half]
  calc ‖r k‖ * Real.exp (((k : ℝ) + 1 / 2) ^ 2 * L) * Real.exp (((k : ℝ) + 1 / 2) * B) *
        ‖∑ i ∈ Finset.Icc 1 k, (-1 : ℂ) ^ (k + i) * n27_gam x (a - 1 / 2 - i)‖
      ≤ C * Real.exp (L * (k : ℝ) ^ 2) * Real.exp (((k : ℝ) + 1 / 2) ^ 2 * L) *
        Real.exp (((k : ℝ) + 1 / 2) * B) *
        (Real.exp k * (G * Real.exp (R1 * k - L * (k : ℝ) ^ 2))) := by
        gcongr
        exact hr k
    _ = C * G * (Real.exp (L * (k : ℝ) ^ 2) * Real.exp (((k : ℝ) + 1 / 2) ^ 2 * L) *
        Real.exp (((k : ℝ) + 1 / 2) * B) * Real.exp k *
        Real.exp (R1 * k - L * (k : ℝ) ^ 2)) := by ring
    _ = _ := by
        simp only [← Real.exp_add]
        congr 2
        ring

theorem n27_red_summable_Cof_rho (hx : x.im < 0) (ω a : ℂ) :
    Summable fun k : ℕ ↦ (-1) ^ k * n27_rho x ω k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) :=
  (n27_red_norm_rho_le hx ω).choose_spec |> fun h ↦ n27_red_summable_Cof hx h a

theorem n27_red_summable_Cof_rho2 (hx : x.im < 0) (a : ℂ) :
    Summable fun k : ℕ ↦ (-1) ^ k * n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) :=
  (n27_red_norm_rho2_le hx).choose_spec |> fun h ↦ n27_red_summable_Cof hx h a

theorem n27_red_summable_Eof_rho (hx : x.im < 0) (ω a : ℂ) :
    Summable fun k : ℕ ↦ n27_rho x ω k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a - 1 / 2 - i) :=
  (n27_red_norm_rho_le hx ω).choose_spec |> fun h ↦ n27_red_summable_Eof hx h a

theorem n27_red_summable_Eof_rho2 (hx : x.im < 0) (a : ℂ) :
    Summable fun k : ℕ ↦ n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) *
        ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a - 1 / 2 - i) :=
  (n27_red_norm_rho2_le hx).choose_spec |> fun h ↦ n27_red_summable_Eof hx h a

/-- `‖Q^{(2jm+j−1−m−m²)/2}‖ ≤ 1` for `m < j`. -/
lemma n27_red_norm_Qp_E_le (hx : x.im < 0) {j m : ℕ} (hm : m < j) :
    ‖n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)‖ ≤ 1 := by
  have e : ((2 * j * m + j - 1 - m - m ^ 2) / 2 : ℂ) =
      (((2 * j * m + j - 1 - m - m ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, n27_red_norm_Qp]
  refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ?_ (by nlinarith [Real.pi_pos]))
  have h1 : (m : ℝ) + 1 ≤ j := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- The series over `j` of the finite sums `Σ_{m<j}` in `𝒬₀^{c₀}(a)` converges. -/
theorem n27_red_summable_Q0 (hx : x.im < 0) (c₀ a : ℂ) :
    Summable fun j : ℕ ↦ ∑ m ∈ Finset.range j, n27_c x j * cexp (2 * π * I * j * c₀) *
      cexp (-(2 * π * I * a * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
  set D := ((‖n27_Q x‖; ‖n27_Q x‖)_∞)⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (qPochhammerInf_norm_pos (n27_red_norm_Q_lt_one hx)).le
  set α := (2 * π * I * c₀).re
  set β := |(-(2 * π * I * a)).re|
  refine n27_red_summable_range_sum (A := π * x.im) (b := α + β) (c := 0) (C := D)
    (by nlinarith [Real.pi_pos]) hD fun j m hm ↦ ?_
  rw [norm_mul, norm_mul, norm_mul,
    show 2 * π * I * (j : ℂ) * c₀ = (j : ℂ) * (2 * π * I * c₀) by ring,
    show -(2 * π * I * a * (m : ℂ)) = (m : ℂ) * (-(2 * π * I * a)) by ring,
    n27_red_norm_exp_nat_mul, n27_red_norm_exp_nat_mul]
  have h1 := n27_red_norm_c_le hx j
  have h2 := n27_red_norm_Qp_E_le hx hm
  have h3 : (m : ℝ) * (-(2 * π * I * a)).re ≤ j * β := by
    have : (m : ℝ) ≤ j := by exact_mod_cast hm.le
    calc (m : ℝ) * (-(2 * π * I * a)).re ≤ m * β :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg m)
      _ ≤ j * β := mul_le_mul_of_nonneg_right this (abs_nonneg _)
  calc ‖n27_c x j‖ * Real.exp (j * α) * Real.exp (m * (-(2 * π * I * a)).re) *
        ‖n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)‖
      ≤ D * Real.exp (π * x.im * (j : ℝ) ^ 2) * Real.exp (j * α) * Real.exp (j * β) * 1 := by
        gcongr
    _ = _ := by
        simp only [mul_one, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- The series over `j` of the finite sums `Σ_{m<j}` in `𝒬₁(a)` converges. -/
theorem n27_red_summable_Q1 (hx : x.im < 0) (a : ℂ) :
    Summable fun j : ℕ ↦ ∑ m ∈ Finset.range j, (-1) ^ j * n27_c x j * (-1) ^ m *
      cexp (-(2 * π * I * a * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2) := by
  set D := ((‖n27_Q x‖; ‖n27_Q x‖)_∞)⁻¹
  have hD : 0 ≤ D := inv_nonneg.2 (qPochhammerInf_norm_pos (n27_red_norm_Q_lt_one hx)).le
  set β := |(-(2 * π * I * a)).re|
  refine n27_red_summable_range_sum (A := π * x.im) (b := β) (c := 0) (C := D)
    (by nlinarith [Real.pi_pos]) hD fun j m hm ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    one_pow, one_mul, mul_one,
    show -(2 * π * I * a * (m : ℂ)) = (m : ℂ) * (-(2 * π * I * a)) by ring,
    n27_red_norm_exp_nat_mul]
  have h1 := n27_red_norm_c_le hx j
  have h2 := n27_red_norm_Qp_E_le hx hm
  have h3 : (m : ℝ) * (-(2 * π * I * a)).re ≤ j * β := by
    have : (m : ℝ) ≤ j := by exact_mod_cast hm.le
    calc (m : ℝ) * (-(2 * π * I * a)).re ≤ m * β :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg m)
      _ ≤ j * β := mul_le_mul_of_nonneg_right this (abs_nonneg _)
  calc ‖n27_c x j‖ * Real.exp (m * (-(2 * π * I * a)).re) *
        ‖n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)‖
      ≤ D * Real.exp (π * x.im * (j : ℝ) ^ 2) * Real.exp (j * β) * 1 := by
        gcongr
    _ = _ := by
        simp only [mul_one, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ### The explicit forms of `C″` and `C` (v55 §3) -/

/-- `C″(a) = (P^{1/4}·e^{−πia/x}/(P²;P²)_∞)·Σ_k P^{2k²+2k}·e^{−2πiak/x}/(P²;P²)_k` (v55 §3). -/
theorem n27_Cof_rho2_eq (x a : ℂ) :
    n27_Cof x (n27_rho2 x) a =
      n27_Pp x (1 / 4) * cexp (-(π * I * a / x)) / (n27_P x ^ 2; n27_P x ^ 2)_∞ *
        ∑' k : ℕ, n27_P x ^ (2 * k ^ 2 + 2 * k) * cexp (-(2 * π * I * a * k / x)) /
          (n27_P x ^ 2; n27_P x ^ 2)_k := by
  rw [n27_Cof, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hP : ∀ n : ℕ, n27_P x ^ n = cexp (n * (π * I / x)) := fun n ↦ by
    rw [n27_P, ← Complex.exp_nat_mul]
  have e1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have e2 : n27_P x ^ (k ^ 2 + k) * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) =
      n27_Pp x (1 / 4) * cexp (-(π * I * a / x)) *
        (n27_P x ^ (2 * k ^ 2 + 2 * k) * cexp (-(2 * π * I * a * k / x))) := by
    rw [hP, hP]
    simp only [n27_Pp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [n27_rho2]
  calc (-1) ^ k * ((-1) ^ k * n27_P x ^ (k ^ 2 + k) /
        ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k)) *
        n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a * (k + 1 / 2) / x))
      = ((-1 : ℂ) ^ k * (-1) ^ k) * (n27_P x ^ (k ^ 2 + k) * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * a * (k + 1 / 2) / x))) /
          ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k) := by ring
    _ = _ := by rw [e1, e2]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- `C(a) = −(P^{5/4}·e^{−πia/x}/(P²;P²)_∞)·Σ_k P^{2k²+4k}·e^{−2πiak/x}/((P²;P²)_k(1 − P^{2k+1}))`
(v55 §3; `C = C[ρ]`, `ρ_k = ρ_k(1)`). -/
theorem n27_Cof_rho_one_eq (x a : ℂ) :
    n27_Cof x (n27_rho x 1) a =
      -(n27_Pp x (5 / 4) * cexp (-(π * I * a / x)) / (n27_P x ^ 2; n27_P x ^ 2)_∞) *
        ∑' k : ℕ, n27_P x ^ (2 * k ^ 2 + 4 * k) * cexp (-(2 * π * I * a * k / x)) /
          ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1))) := by
  rw [n27_Cof, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hP : ∀ n : ℕ, n27_P x ^ n = cexp (n * (π * I / x)) := fun n ↦ by
    rw [n27_P, ← Complex.exp_nat_mul]
  have e1 : (-1 : ℂ) ^ k * (-1) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have e2 : n27_P x ^ (k ^ 2 + 3 * k + 1) * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * a * (k + 1 / 2) / x)) =
      n27_Pp x (5 / 4) * cexp (-(π * I * a / x)) *
        (n27_P x ^ (2 * k ^ 2 + 4 * k) * cexp (-(2 * π * I * a * k / x))) := by
    rw [hP, hP]
    simp only [n27_Pp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [n27_rho]
  calc (-1) ^ k * ((-1) ^ (k + 1) * 1 * n27_P x ^ (k ^ 2 + 3 * k + 1) /
        ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k *
          (1 - 1 * n27_P x ^ (2 * k + 1)))) *
        n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a * (k + 1 / 2) / x))
      = ((-1 : ℂ) ^ k * (-1) ^ (k + 1)) * (n27_P x ^ (k ^ 2 + 3 * k + 1) *
          n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a * (k + 1 / 2) / x))) /
          ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k *
            (1 - n27_P x ^ (2 * k + 1))) := by ring
    _ = _ := by rw [e1, e2]; simp only [div_eq_mul_inv, mul_inv]; ring

end MockTheta.N27
