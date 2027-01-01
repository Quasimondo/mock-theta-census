module

public import MockTheta.G3RadialDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import QSeries.Analytic.RealBounds
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The g₃ paper, §4: the tail sum near a root of unity (v238 Lemma P319 (b), (4.6))

`Q = Q₀ e^{−Bt}`, `X = X₀ e^{−At}` with `Q₀` a primitive `m`-th root of unity, `|X₀| = 1`,
`Re X₀^m > 1/2` (i.e. `‖α‖ < 1/6` for `X₀^m = e^{2πiα}`), `A ∈ ℤ`, `B ≥ 1`. Then
`−X^{−1} + X^{−2} g̃(X, Q) → F_m^{tail}(X₀; Q₀)` as `t → 0⁺`.

The terms `u_n(t) = (Q/X; Q)_n (X; Q)_{n+1} Q^{n+1}` are grouped in blocks of length `m`
(`g3_poch_blocks`); the block products `P_r(t)` are compared with
`p_r = 1 − 2c Y_r^m + Y_r^{2m}` (`Y_r = e^{−rmBt}`, `c = Re X₀^m`), which is `≤ ρ₀ < 1` while
`Y_r^m ≥ 1/2` and `≤ 1` always (`g3_P_bound`); the limit series is geometric in the blocks
(`g3_hasSum_limit`).
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic ComplexConjugate
open scoped QTheory

noncomputable section

namespace MockTheta.G3

/-- `Q(t) = Q₀ e^{−Bt}`. -/
def g3_Qt (Q₀ : ℂ) (B : ℕ) (t : ℝ) : ℂ := Q₀ * (Real.exp (-(B * t)) : ℂ)

/-- `X(t) = X₀ e^{−At}`. -/
def g3_Xt (X₀ : ℂ) (A : ℤ) (t : ℝ) : ℂ := X₀ * (Real.exp (-(A * t)) : ℂ)

/-- The terms `u_n(t) = (Q/X; Q)_n (X; Q)_{n+1} Q^{n+1}` of `g̃(X, Q)`. -/
def g3_u (Q₀ X₀ : ℂ) (A : ℤ) (B : ℕ) (n : ℕ) (t : ℝ) : ℂ :=
  (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_n * (g3_Xt X₀ A t; g3_Qt Q₀ B t)_(n + 1) *
    g3_Qt Q₀ B t ^ (n + 1)

lemma g3_Qt_zero (Q₀ : ℂ) (B : ℕ) : g3_Qt Q₀ B 0 = Q₀ := by simp [g3_Qt]
lemma g3_Xt_zero (X₀ : ℂ) (A : ℤ) : g3_Xt X₀ A 0 = X₀ := by simp [g3_Xt]

/-- Blocks: `(a; q)_{sm+j} = Π_{r<s} (aq^{rm}; q)_m · (aq^{sm}; q)_j`. -/
lemma g3_poch_blocks {R : Type*} [CommRing R] (a q : R) (m s j : ℕ) :
    (a; q)_(s * m + j) = (∏ r ∈ range s, (a * q ^ (r * m); q)_m) * (a * q ^ (s * m); q)_j := by
  induction s generalizing j with
  | zero => simp
  | succ s ih =>
    rw [show (s + 1) * m + j = (s * m + m) + j by ring, qPochhammer_add', ih m, prod_range_succ,
      show s * m + m = (s + 1) * m by ring]

variable {m : ℕ} {Q₀ X₀ : ℂ} {A : ℤ} {B : ℕ}

/-- At `t = 0` the terms repeat with ratio `Δ_m(X₀)` every block: `u_{sm+j}(0) = Δ^s u_j(0)`. -/
lemma g3_u_zero_block (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (s j : ℕ) :
    g3_u Q₀ X₀ A B (s * m + j) 0 = g3_Δ m X₀ ^ s * g3_u Q₀ X₀ A B j 0 := by
  have h1 : ∀ r : ℕ, Q₀ ^ (r * m) = 1 := fun r ↦ by rw [mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  simp only [g3_u, g3_Qt_zero, g3_Xt_zero]
  rw [show s * m + j + 1 = s * m + (j + 1) by ring, g3_poch_blocks, g3_poch_blocks]
  simp only [h1, mul_one, prod_const, card_range, pow_add, one_mul, ← g3_Δ_eq hm hq]
  ring

/-- The limit series: `Σ_n u_n(0) = S_m(X₀, Q₀) / (1 − Δ_m(X₀))` when `‖Δ_m(X₀)‖ < 1`, also
absolutely. -/
lemma g3_hasSum_limit (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hΔ : ‖g3_Δ m X₀‖ < 1) :
    HasSum (fun n ↦ g3_u Q₀ X₀ A B n 0) ((1 - g3_Δ m X₀)⁻¹ * g3_S m Q₀ X₀) ∧
      Summable (fun n ↦ ‖g3_u Q₀ X₀ A B n 0‖) := by
  have : NeZero m := ⟨hm.ne'⟩
  set v : Fin m → ℂ := fun j ↦ g3_u Q₀ X₀ A B j 0
  have hv : ∀ p : ℕ × Fin m, g3_u Q₀ X₀ A B ((Nat.divModEquiv m).symm p) 0 =
      g3_Δ m X₀ ^ p.1 * v p.2 := fun p ↦ by
    simp only [Nat.divModEquiv_symm_apply, v]
    exact (congrArg (fun n ↦ g3_u Q₀ X₀ A B n 0) (by ring)).trans
      (g3_u_zero_block hm hq p.1 p.2)
  have hg := hasSum_geometric_of_norm_lt_one hΔ
  have hgn : Summable fun s : ℕ ↦ ‖g3_Δ m X₀ ^ s‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hΔ
  have hvn : Summable fun j : Fin m ↦ ‖v j‖ := Summable.of_finite
  have hprod := hg.mul (hasSum_fintype v) (summable_mul_of_summable_norm hgn hvn)
  constructor
  · have e : ∑ j, v j = g3_S m Q₀ X₀ := by
      rw [g3_S, ← Fin.sum_univ_eq_sum_range]
      simp [v, g3_u, g3_Qt_zero, g3_Xt_zero]
    rw [← e]
    rw [← (Nat.divModEquiv m).symm.hasSum_iff]
    convert hprod using 1
    exact funext hv
  · rw [← (Nat.divModEquiv m).symm.summable_iff]
    refine (hgn.mul_norm hvn).congr fun p ↦ ?_
    simp only [Function.comp, hv, norm_mul]

/-! ### Norms and the block decomposition for `t > 0` -/

/-- `|Πx_i − Πy_i| ≤ M^{#s} Σ|x_i − y_i|` when all `|x_i|, |y_i| ≤ M`, `M ≥ 1`. -/
lemma g3_prod_sub_le {ι : Type*} (s : Finset ι) (x y : ι → ℂ) {M : ℝ}
    (hM : 1 ≤ M) (hx : ∀ i ∈ s, ‖x i‖ ≤ M) (hy : ∀ i ∈ s, ‖y i‖ ≤ M) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ M ^ s.card * ∑ i ∈ s, ‖x i - y i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    have hx' := fun i hi ↦ hx i (mem_insert_of_mem hi)
    have hy' := fun i hi ↦ hy i (mem_insert_of_mem hi)
    have hya : ‖∏ i ∈ s, y i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖y i‖ ≤ ∏ _i ∈ s, M :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hy'
        _ = M ^ s.card := prod_const _
    have hM0 : 0 ≤ M := by linarith
    have hMs : M ^ s.card ≤ M ^ (s.card + 1) := pow_le_pow_right₀ hM (by omega)
    calc ‖x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i‖
        = ‖x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i‖ := by ring_nf
      _ ≤ ‖x a‖ * ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ + ‖x a - y a‖ * ‖∏ i ∈ s, y i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ M * (M ^ s.card * ∑ i ∈ s, ‖x i - y i‖) + ‖x a - y a‖ * M ^ s.card := by
          gcongr
          · exact hx a (mem_insert_self a s)
          · exact ih hx' hy'
      _ ≤ M ^ (s.card + 1) * (‖x a - y a‖ + ∑ i ∈ s, ‖x i - y i‖) := by
          have : 0 ≤ ∑ i ∈ s, ‖x i - y i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
          have key : ‖x a - y a‖ * M ^ s.card ≤ ‖x a - y a‖ * M ^ s.card * M :=
            le_mul_of_one_le_right (by positivity) hM
          rw [pow_succ]
          nlinarith [key]

lemma g3_norm_Qt (hQ : ‖Q₀‖ = 1) (t : ℝ) : ‖g3_Qt Q₀ B t‖ = Real.exp (-(B * t)) := by
  rw [g3_Qt, norm_mul, hQ, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma g3_norm_Xt (hX : ‖X₀‖ = 1) (t : ℝ) : ‖g3_Xt X₀ A t‖ = Real.exp (-(A * t)) := by
  rw [g3_Xt, norm_mul, hX, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma g3_Xt_ne (hX : ‖X₀‖ = 1) (t : ℝ) : g3_Xt X₀ A t ≠ 0 := by
  rw [← norm_ne_zero_iff, g3_norm_Xt hX]; exact (Real.exp_pos _).ne'

lemma g3_norm_XQ (hQ : ‖Q₀‖ = 1) (hX : ‖X₀‖ = 1) (t : ℝ) (n : ℕ) :
    ‖g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n‖ = Real.exp (-((A + n * B) * t)) := by
  rw [norm_mul, norm_pow, g3_norm_Xt hX, g3_norm_Qt hQ, ← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

lemma g3_norm_QXQ (hQ : ‖Q₀‖ = 1) (hX : ‖X₀‖ = 1) (t : ℝ) (n : ℕ) :
    ‖g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n‖ = Real.exp ((A - (n + 1) * B) * t) := by
  rw [norm_mul, norm_div, norm_pow, g3_norm_Xt hX, g3_norm_Qt hQ, ← Real.exp_nat_mul,
    ← Real.exp_sub, ← Real.exp_add]
  ring_nf

lemma g3_poch_norm_le {a q : ℂ} {E : ℝ} (h : ∀ i : ℕ, ‖a * q ^ i‖ ≤ E) (j : ℕ) :
    ‖(a; q)_j‖ ≤ (1 + E) ^ j := by
  rw [qPochhammer, norm_prod]
  calc _ ≤ ∏ _i ∈ range j, (1 + E) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i _ ↦ (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h i])
    _ = _ := by rw [prod_const, card_range]

/-- For `0 ≤ t ≤ 1`, every factor of the products has `|a Qⁱ| ≤ e^{|A|}`, so
`|(a; Q)_j| ≤ (1 + e^{|A|})^j` for `a = XQⁿ` and `a = (Q/X)Qⁿ`. -/
lemma g3_poch_bound (hQ : ‖Q₀‖ = 1) (hX : ‖X₀‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (n j : ℕ) :
    ‖(g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n; g3_Qt Q₀ B t)_j‖ ≤ (1 + Real.exp |(A : ℝ)|) ^ j ∧
    ‖(g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ n; g3_Qt Q₀ B t)_j‖ ≤
      (1 + Real.exp |(A : ℝ)|) ^ j := by
  have hA : |(A : ℝ)| * t ≤ |(A : ℝ)| := by nlinarith [abs_nonneg (A : ℝ)]
  constructor
  · refine g3_poch_norm_le (fun i ↦ ?_) j
    rw [mul_assoc, ← pow_add, g3_norm_XQ hQ hX]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ (n + i : ℕ) * B * t := by positivity
    push_cast at this ⊢
    nlinarith [neg_abs_le (A : ℝ)]
  · refine g3_poch_norm_le (fun i ↦ ?_) j
    rw [mul_assoc, ← pow_add, g3_norm_QXQ hQ hX]
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ ((n + i : ℕ) + 1) * B * t := by positivity
    push_cast at this ⊢
    nlinarith [le_abs_self (A : ℝ)]

/-- The block product `P_r(t) = ((Q/X)Q^{rm}; Q)_m (XQ^{rm}; Q)_m`. -/
def g3_P (Q₀ X₀ : ℂ) (A : ℤ) (B m r : ℕ) (t : ℝ) : ℂ :=
  (g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m *
    (g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m

lemma g3_u_block (s j : ℕ) (t : ℝ) :
    g3_u Q₀ X₀ A B (s * m + j) t = (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t) *
      ((g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m); g3_Qt Q₀ B t)_j *
        (g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (s * m); g3_Qt Q₀ B t)_(j + 1) *
        g3_Qt Q₀ B t ^ (s * m + j + 1)) := by
  rw [g3_u, g3_poch_blocks, show s * m + j + 1 = s * m + (j + 1) by ring, g3_poch_blocks]
  simp only [g3_P, prod_mul_distrib]
  ring

/-! ### One block against its value at `t = 0` -/

lemma g3_Qt_pow (Q₀ : ℂ) (B : ℕ) (t : ℝ) (n : ℕ) :
    g3_Qt Q₀ B t ^ n = Q₀ ^ n * (Real.exp (-(n * B * t)) : ℂ) := by
  rw [g3_Qt, mul_pow, ← ofReal_pow, ← Real.exp_nat_mul]; ring_nf

/-- The factors of `P_r(t)` as real multiples of those at `t = 0`. -/
lemma g3_factors (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (r i : ℕ) :
    g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m) * g3_Qt Q₀ B t ^ i =
        X₀⁻¹ * Q₀ ^ (i + 1) *
          (Real.exp (-(r * m * B * t)) * Real.exp ((A - (i + 1) * B) * t) : ℝ) ∧
    g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m) * g3_Qt Q₀ B t ^ i =
        X₀ * Q₀ ^ i * (Real.exp (-(r * m * B * t)) * Real.exp (-((A + i * B) * t)) : ℝ) := by
  have h1 : Q₀ ^ (r * m) = 1 := by rw [mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  set E1 := cexp (-(B * t : ℝ))
  set E2 := cexp (-(A * t : ℝ))
  have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
  have hQt : g3_Qt Q₀ B t = Q₀ * E1 := by simp [g3_Qt, E1, ofReal_exp]
  have hXt : g3_Xt X₀ A t = X₀ * E2 := by simp [g3_Xt, E2, ofReal_exp]
  rw [hQt, hXt]
  constructor
  · have : Q₀ * E1 / (X₀ * E2) * (Q₀ * E1) ^ (r * m) * (Q₀ * E1) ^ i =
        X₀⁻¹ * Q₀ ^ (i + 1) * (E1 ^ (r * m + i + 1) * E2⁻¹) := by
      rw [mul_pow, mul_pow, h1]; field_simp; ring
    rw [this, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    push_cast
    rw [← Complex.exp_add]
    congr 2; ring
  · have : X₀ * E2 * (Q₀ * E1) ^ (r * m) * (Q₀ * E1) ^ i =
        X₀ * Q₀ ^ i * (E1 ^ (r * m + i) * E2) := by
      rw [mul_pow, mul_pow, h1]; ring
    rw [this, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    rw [← Complex.exp_add]
    congr 2; ring

/-- `‖(1 − wZ)(1 − w^{−1}Z)‖ = 1 − 2 Re(w) Z + Z²` for `‖w‖ = 1`, `Z ∈ ℝ`. -/
lemma g3_norm_pt {w : ℂ} (hw : ‖w‖ = 1) (Z : ℝ) :
    ‖(1 - w * Z) * (1 - w⁻¹ * Z)‖ = 1 - 2 * w.re * Z + Z ^ 2 := by
  have hn : normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
  have hinv : w⁻¹ = conj w := by rw [Complex.inv_def, hn, inv_one, ofReal_one, mul_one]
  have hc : (1 - conj w * Z) = conj (1 - w * Z) := by simp
  rw [hinv, hc, norm_mul, Complex.norm_conj, ← sq, Complex.sq_norm, normSq_apply]
  have h2 : w.re * w.re + w.im * w.im = 1 := by rw [← normSq_apply, hn]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_im, one_im,
    mul_im, zero_sub]
  linear_combination Z ^ 2 * h2

/-- For `1/2 < Re w ≤ 1` and `0 ≤ Z ≤ 1`: `1 − 2 Re(w) Z + Z² ≤ 1 − (2 Re w − 1) Z`. -/
lemma g3_pt_le {c Z : ℝ} (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    1 - 2 * c * Z + Z ^ 2 ≤ 1 - (2 * c - 1) * Z := by nlinarith

/-- One factor `1 − wYe^x` against `1 − wY`, for `‖w‖ = 1`, `|x| ≤ 1`, `0 ≤ Y ≤ 1`. -/
lemma g3_factor_close {w : ℂ} (hw : ‖w‖ = 1) {x Y : ℝ} (hx : |x| ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) :
    ‖1 - w * ((Y * Real.exp x : ℝ) : ℂ)‖ ≤ 4 ∧ ‖1 - w * (Y : ℂ)‖ ≤ 2 ∧
      ‖(1 - w * ((Y * Real.exp x : ℝ) : ℂ)) - (1 - w * (Y : ℂ))‖ ≤ 2 * |x| * Y := by
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have he : Real.exp x ≤ 3 := (Real.exp_le_exp.2 (le_of_abs_le hx)).trans he1
  have hep := Real.exp_pos x
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_, ?_⟩
  · rw [norm_one, norm_mul, hw, one_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  · rw [norm_one, norm_mul, hw, one_mul, norm_real, Real.norm_of_nonneg hY0]; linarith
  · rw [show (1 - w * ((Y * Real.exp x : ℝ) : ℂ)) - (1 - w * (Y : ℂ)) =
        -w * ((Y * (Real.exp x - 1) : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_neg, hw,
      one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hY0]
    have := Real.abs_exp_sub_one_le hx
    nlinarith

/-- `P_r(t)` against `p̃(Y) = (1 − X₀^m Y^m)(1 − X₀^{−m} Y^m)`, `Y = e^{−rmBt}`:
`‖P_r(t)‖ ≤ 1 − 2 Re(X₀^m) Y^m + Y^{2m} + C₁ t Y` while `(|A| + mB) t ≤ 1`. -/
lemma g3_P_close (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htD : (|(A : ℝ)| + m * B) * t ≤ 1) (r : ℕ) :
    ‖g3_P Q₀ X₀ A B m r t‖ ≤ 1 - 2 * (X₀ ^ m).re * Real.exp (-(r * m * B * t)) ^ m +
      (Real.exp (-(r * m * B * t)) ^ m) ^ 2 +
        16 ^ m * m * (12 * (|(A : ℝ)| + m * B)) * t * Real.exp (-(r * m * B * t)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  set Y := Real.exp (-(r * m * B * t)) with hYdef
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  have hY1 : Y ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ r * m * B * t := by positivity
    linarith)
  set D := |(A : ℝ)| + m * B
  -- the factors
  set x : ℕ → ℂ := fun i ↦
    (1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) *
      (1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ))
  set y : ℕ → ℂ := fun i ↦ (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) * (1 - X₀ * Q₀ ^ i * (Y : ℂ))
  have hP : g3_P Q₀ X₀ A B m r t = ∏ i ∈ range m, x i := by
    rw [g3_P, qPochhammer, qPochhammer, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [(g3_factors (A := A) (B := B) hq hX0 t r i).1,
      (g3_factors (A := A) (B := B) hq hX0 t r i).2]
  have hp : ∏ i ∈ range m, y i =
      (1 - X₀ ^ m * ((Y ^ m : ℝ) : ℂ)) * (1 - (X₀ ^ m)⁻¹ * ((Y ^ m : ℝ) : ℂ)) := by
    have e1 := g3_poch_root hm hq (X₀⁻¹ * Q₀ * Y)
    have e2 := g3_poch_root hm hq (X₀ * Y)
    rw [qPochhammer] at e1 e2
    simp only [y, prod_mul_distrib]
    rw [show ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) =
        ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring,
      show ∏ i ∈ range m, (1 - X₀ * Q₀ ^ i * (Y : ℂ)) =
        ∏ i ∈ range m, (1 - X₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring, e1, e2,
      mul_pow, mul_pow, mul_pow, hq.pow_eq_one, inv_pow]
    push_cast; ring
  have hwm : ‖X₀ ^ m‖ = 1 := by rw [norm_pow, hX, one_pow]
  have hnorm := g3_norm_pt hwm (Y ^ m)
  have hdiff : ‖∏ i ∈ range m, x i - ∏ i ∈ range m, y i‖ ≤ 16 ^ m * m * (12 * D) * t * Y := by
    have hb : ∀ i ∈ range m, |(A - (i + 1) * B) * t| ≤ D * t ∧ |-((A + i * B) * t)| ≤ D * t :=
      fun i hi ↦ by
        have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
        have hB0 : (0 : ℝ) ≤ B := by positivity
        have h1 : ((i : ℝ) + 1) * B ≤ m * B := mul_le_mul_of_nonneg_right hi' hB0
        have h2 : (i : ℝ) * B ≤ m * B := mul_le_mul_of_nonneg_right (by linarith) hB0
        have h3 : (0 : ℝ) ≤ i * B := by positivity
        have hA1 := neg_abs_le (A : ℝ)
        have hA2 := le_abs_self (A : ℝ)
        rw [abs_mul, abs_of_nonneg ht0, abs_neg, abs_mul, abs_of_nonneg ht0]
        exact ⟨mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) ht0,
          mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) ht0⟩
    have hw1 : ∀ i, ‖X₀⁻¹ * Q₀ ^ (i + 1)‖ = 1 := fun i ↦ by
      rw [norm_mul, norm_inv, norm_pow, hX, hQ1]; simp
    have hw2 : ∀ i, ‖X₀ * Q₀ ^ i‖ = 1 := fun i ↦ by rw [norm_mul, norm_pow, hX, hQ1]; simp
    have hDt : D * t ≤ 1 := htD
    have hfac := fun i (hi : i ∈ range m) ↦
      (g3_factor_close (hw1 i) ((hb i hi).1.trans hDt) hY0 hY1)
    have hfac2 := fun i (hi : i ∈ range m) ↦
      (g3_factor_close (hw2 i) ((hb i hi).2.trans hDt) hY0 hY1)
    calc _ ≤ 16 ^ (range m).card * ∑ i ∈ range m, ‖x i - y i‖ := by
          refine g3_prod_sub_le _ _ _ (by norm_num) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · simp only [x, norm_mul]
            nlinarith [(hfac i hi).1, (hfac2 i hi).1, norm_nonneg
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ))]
          · simp only [y, norm_mul]
            nlinarith [(hfac i hi).2.1, (hfac2 i hi).2.1, norm_nonneg
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))]
      _ ≤ 16 ^ m * ∑ _i ∈ range m, 12 * D * t * Y := by
          rw [card_range]
          gcongr with i hi
          obtain ⟨a1, a2, a3⟩ := hfac i hi
          obtain ⟨b1, b2, b3⟩ := hfac2 i hi
          have e : x i - y i =
              ((1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) -
                (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))) *
                (1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) +
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) *
                ((1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) -
                  (1 - X₀ * Q₀ ^ i * (Y : ℂ))) := by simp only [x, y]; ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have h1 := (hb i hi).1
          have h2 := (hb i hi).2
          have := norm_nonneg (1 - X₀ * Q₀ ^ i *
            ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ))
          have := norm_nonneg ((1 - X₀⁻¹ * Q₀ ^ (i + 1) *
            ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) -
                (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)))
          have := norm_nonneg (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))
          have := norm_nonneg ((1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) -
                  (1 - X₀ * Q₀ ^ i * (Y : ℂ)))
          nlinarith [mul_le_mul a3 b1 (norm_nonneg _) (by positivity),
            mul_le_mul a2 b3 (norm_nonneg _) (by norm_num), mul_le_mul_of_nonneg_right h1 hY0,
            mul_le_mul_of_nonneg_right h2 hY0]
      _ = 16 ^ m * m * (12 * D) * t * Y := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [hP]
  have h1 := norm_le_insert' (∏ i ∈ range m, x i) (∏ i ∈ range m, y i)
  rw [hp, hnorm] at h1
  rw [hp] at hdiff
  linarith

/-! ### The product of the blocks -/

/-- `Σ_{r<s} e^{−rmBt} ≤ 1 + 1/(mBt)`. -/
lemma g3_sum_Y_le {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (s : ℕ) :
    ∑ r ∈ range s, Real.exp (-(r * b * t)) ≤ 1 + 1 / (b * t) := by
  have hρ0 : 0 ≤ Real.exp (-(b * t)) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(b * t)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  calc _ = ∑ r ∈ range s, Real.exp (-(b * t)) ^ r := sum_congr rfl fun r _ ↦ by
          rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ ∑' r, Real.exp (-(b * t)) ^ r :=
        (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (range s) (fun _ _ ↦ by positivity)
    _ = 1 / (1 - Real.exp (-(b * t))) := by rw [tsum_geometric_of_lt_one hρ0 hρ1, one_div]
    _ ≤ _ := one_div_one_sub_exp_neg_le (by positivity)

/-- The number of `r < s` with `r m² B t ≤ log 2` is at least `min(s, κ/t)`,
`κ = log 2 / (m² B)`. -/
lemma g3_card_good {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (s : ℕ) :
    min (s : ℝ) (Real.log 2 / b / t) ≤
      ((range s).filter (fun r : ℕ ↦ r * b * t ≤ Real.log 2)).card := by
  set N := ⌊Real.log 2 / b / t⌋₊
  have hsub : range (min s (N + 1)) ⊆ (range s).filter (fun r : ℕ ↦ r * b * t ≤ Real.log 2) := by
    intro r hr
    rw [mem_range, lt_min_iff] at hr
    rw [mem_filter, mem_range]
    refine ⟨hr.1, ?_⟩
    have h1 : (r : ℝ) ≤ Real.log 2 / b / t :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 hr.2)).trans
        (Nat.floor_le (by have := Real.log_pos one_lt_two; positivity))
    rw [div_div, le_div_iff₀ (by positivity)] at h1
    linarith
  have := card_le_card hsub
  rw [card_range] at this
  calc min (s : ℝ) (Real.log 2 / b / t) ≤ ((min s (N + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_min]
        exact min_le_min le_rfl (by push_cast; exact (Nat.lt_floor_add_one _).le)
    _ ≤ _ := by exact_mod_cast this

/-- `‖Π_{r<s} P_r(t)‖ ≤ e^{2C₁} e^{−a min(s, κ/t)}`, `a = (2 Re X₀^m − 1)/4`, for small `t > 0`. -/
lemma g3_prodP_bound (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hB : 0 < B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (htD : (|(A : ℝ)| + m * B) * t ≤ 1)
    (htC : 16 ^ m * m * (12 * (|(A : ℝ)| + m * B)) * t ≤ (2 * (X₀ ^ m).re - 1) / 4) (s : ℕ) :
    ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖ ≤
      Real.exp (2 * (16 ^ m * m * (12 * (|(A : ℝ)| + m * B)))) *
        Real.exp (-((2 * (X₀ ^ m).re - 1) / 4) *
          min (s : ℝ) (Real.log 2 / (m * m * B) / t)) := by
  set C₁ := 16 ^ m * m * (12 * (|(A : ℝ)| + m * B))
  set c := (X₀ ^ m).re
  set a := (2 * c - 1) / 4
  have hC1 : 0 ≤ C₁ := by positivity
  have hc1 : c ≤ 1 := (re_le_norm _).trans (by rw [norm_pow, hX, one_pow])
  have hmB : (0 : ℝ) < m * B := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                   have : (0 : ℝ) < B := by exact_mod_cast hB
                                   positivity
  set good : ℕ → Prop := fun r ↦ (r : ℝ) * (m * m * B) * t ≤ Real.log 2
  let f : ℕ → ℝ := fun r ↦ -(a * if good r then 1 else 0) + C₁ * t * Real.exp (-(r * (m * B) * t))
  have hr : ∀ r, ‖g3_P Q₀ X₀ A B m r t‖ ≤ Real.exp (f r) := fun r ↦ by
    have hP := g3_P_close (A := A) hm hq hX ht0.le htD r
    set Y := Real.exp (-(r * m * B * t))
    have hY0 : 0 ≤ Y := (Real.exp_pos _).le
    have hY1 : Y ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ r * m * B * t := by positivity
      linarith)
    have hZ0 : 0 ≤ Y ^ m := by positivity
    have hZ1 : Y ^ m ≤ 1 := pow_le_one₀ hY0 hY1
    have hpt := g3_pt_le (c := c) hZ0 hZ1
    have hYe : Real.exp (-(r * (m * B) * t)) = Y := by congr 1; ring
    have hP' : ‖g3_P Q₀ X₀ A B m r t‖ ≤ 1 - 2 * c * Y ^ m + (Y ^ m) ^ 2 + C₁ * t * Y := hP
    have hCt : 0 ≤ C₁ * t := by positivity
    have hCY : C₁ * t * Y ≤ C₁ * t := mul_le_of_le_one_right hCt hY1
    have hCY0 : 0 ≤ C₁ * t * Y := by positivity
    have haeq : a = (2 * c - 1) / 4 := rfl
    have ha0 : 0 ≤ 2 * c - 1 := by linarith
    simp only [f, hYe]
    by_cases hg : good r
    · simp only [hg, ite_true, mul_one]
      have hZ : 1 / 2 ≤ Y ^ m := by
        rw [← Real.exp_nat_mul, show (m : ℝ) * -(r * m * B * t) = -(r * (m * m * B) * t) by ring,
          ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
        apply Real.exp_le_exp.2
        rw [one_div, Real.log_inv]
        linarith [hg]
      have : (2 * c - 1) / 2 ≤ (2 * c - 1) * Y ^ m := by nlinarith
      calc _ ≤ 1 - a := by linarith
        _ ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    · simp only [hg, ite_false, mul_zero, neg_zero, zero_add]
      have : 0 ≤ (2 * c - 1) * Y ^ m := by positivity
      linarith [Real.add_one_le_exp (C₁ * t * Y)]
  have hcard := g3_card_good (b := m * m * B) (by positivity) ht0 s
  have hsum := g3_sum_Y_le (b := m * B) hmB ht0 s
  rw [norm_prod]
  calc ∏ r ∈ range s, ‖g3_P Q₀ X₀ A B m r t‖ ≤ ∏ r ∈ range s, Real.exp (f r) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ hr r
    _ = Real.exp (∑ r ∈ range s, f r) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        simp only [f, sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_boole]
        have hmB1 : (1 : ℝ) ≤ m * B := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have : (1 : ℝ) ≤ B := by exact_mod_cast hB
          nlinarith
        have h1 : C₁ * t * (1 + 1 / (m * B * t)) ≤ 2 * C₁ := by
          rw [mul_add, mul_one, show C₁ * t * (1 / (m * B * t)) = C₁ / (m * B) by
            field_simp]
          have : C₁ / (m * B) ≤ C₁ := div_le_self hC1 hmB1
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ C₁ * t)
        have ha : 0 ≤ a := le_trans (by positivity) htC
        have h3 := mul_le_mul_of_nonneg_left hcard ha
        simp only [good] at h3 ⊢
        linarith

/-! ### The dominating series -/

/-- `λ √s ≤ a min(s, κ/t) + s b t` with `λ = min(a, 2√(aκb))`. -/
lemma g3_exponent {a κ b t : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (s : ℕ) :
    min a (2 * √(a * κ * b)) * √s ≤ a * min (s : ℝ) (κ / t) + s * b * t := by
  have hs0 : (0 : ℝ) ≤ s := s.cast_nonneg
  have hsq : √(s : ℝ) ^ 2 = s := Real.sq_sqrt hs0
  have hsb : 0 ≤ (s : ℝ) * b * t := by positivity
  have hls : min a (2 * √(a * κ * b)) * √s ≤ a * √s :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  rcases le_total (s : ℝ) (κ / t) with h | h
  · rw [min_eq_left h]
    clear h
    have : √(s : ℝ) ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast h0
        nlinarith [Real.sqrt_nonneg (s : ℝ), Real.one_le_sqrt.2 h1]
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  · rw [min_eq_right h]
    have hL : 0 ≤ 2 * √(a * κ * b) * √s := by positivity
    have hR : 0 ≤ a * (κ / t) + s * b * t := by positivity
    have key : (2 * √(a * κ * b) * √s) ^ 2 ≤ (a * (κ / t) + s * b * t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hsq]
      have : (a * (κ / t) + s * b * t) ^ 2 - 2 ^ 2 * (a * κ * b) * s =
          (a * (κ / t) - s * b * t) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (a * (κ / t) - s * b * t)]
    calc _ ≤ 2 * √(a * κ * b) * √s :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := (pow_le_pow_iff_left₀ hL hR two_ne_zero).1 key

/-- `Σ_s e^{−λ√s} < ∞` for `λ > 0`. -/
lemma g3_summable_exp_sqrt {lam : ℝ} (hlam : 0 < lam) :
    Summable fun s : ℕ ↦ Real.exp (-(lam * √s)) := by
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun s : ℕ ↦ 1 / ((s + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun s ↦ ?_)
    (hp.mul_left (24 / lam ^ 4))
  have hs : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hx : 0 ≤ lam * √((s + 1 : ℕ) : ℝ) := by positivity
  have h4 := Real.pow_div_factorial_le_exp _ hx 4
  have hsq : √((s + 1 : ℕ) : ℝ) ^ 4 = ((s + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hs.le]
  rw [mul_pow, hsq, show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h4
  rw [Real.exp_neg]
  calc _ ≤ (lam ^ 4 * ((s + 1 : ℕ) : ℝ) ^ 2 / 24)⁻¹ := inv_anti₀ (by positivity) h4
    _ = _ := by field_simp

/-- The domination: `‖u_{sm+j}(t)‖ ≤ K e^{−λ√s}` for small `t > 0`. -/
lemma g3_u_bound (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hB : 0 < B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (htD : (|(A : ℝ)| + m * B) * t ≤ 1)
    (htC : 16 ^ m * m * (12 * (|(A : ℝ)| + m * B)) * t ≤ (2 * (X₀ ^ m).re - 1) / 4) (s j : ℕ)
    (hj : j < m) :
    ‖g3_u Q₀ X₀ A B (s * m + j) t‖ ≤
      Real.exp (2 * (16 ^ m * m * (12 * (|(A : ℝ)| + m * B)))) *
        (1 + Real.exp |(A : ℝ)|) ^ (2 * m) *
        Real.exp (-(min ((2 * (X₀ ^ m).re - 1) / 4)
          (2 * √((2 * (X₀ ^ m).re - 1) / 4 * (Real.log 2 / (m * m * B)) * (m * B))) * √s)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  set a := (2 * (X₀ ^ m).re - 1) / 4
  set E := 1 + Real.exp |(A : ℝ)|
  have hE : 1 ≤ E := by have := Real.exp_pos |(A : ℝ)|; simp only [E]; linarith
  have ha : 0 ≤ a := le_trans (by positivity) htC
  have hP := g3_prodP_bound (A := A) hm hq hX hB ht0 ht1 htD htC s
  have hexp := g3_exponent (a := a) (κ := Real.log 2 / (m * m * B)) (b := m * B) ha
    (by have := Real.log_pos one_lt_two; positivity) (by positivity) ht0 s
  obtain ⟨-, h1⟩ := g3_poch_bound (A := A) (B := B) hQ1 hX ht0.le ht1 (s * m) j
  obtain ⟨h2, -⟩ := g3_poch_bound (A := A) (B := B) hQ1 hX ht0.le ht1 (s * m) (j + 1)
  have h3 : ‖g3_Qt Q₀ B t ^ (s * m + j + 1)‖ ≤ Real.exp (-(s * (m * B) * t)) := by
    rw [norm_pow, g3_norm_Qt hQ1, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (s * m : ℝ) ≤ ((s * m + j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hBt : (0 : ℝ) ≤ B * t := by positivity
    push_cast at this ⊢
    nlinarith
  have hEj : E ^ j * E ^ (j + 1) ≤ E ^ (2 * m) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hE (by omega)
  rw [g3_u_block, norm_mul, norm_mul, norm_mul]
  calc _ ≤ (Real.exp (2 * (16 ^ m * m * (12 * (|(A : ℝ)| + m * B)))) *
        Real.exp (-a * min (s : ℝ) (Real.log 2 / (m * m * B) / t))) *
        (E ^ j * E ^ (j + 1) * Real.exp (-(s * (m * B) * t))) := by
          gcongr
    _ ≤ (Real.exp (2 * (16 ^ m * m * (12 * (|(A : ℝ)| + m * B)))) *
        Real.exp (-a * min (s : ℝ) (Real.log 2 / (m * m * B) / t))) *
        (E ^ (2 * m) * Real.exp (-(s * (m * B) * t))) := by gcongr
    _ = Real.exp (2 * (16 ^ m * m * (12 * (|(A : ℝ)| + m * B)))) * E ^ (2 * m) *
        Real.exp (-(a * min (s : ℝ) (Real.log 2 / (m * m * B) / t) + s * (m * B) * t)) := by
          rw [neg_add, Real.exp_add, neg_mul]; ring
    _ ≤ _ := by gcongr

/-! ### The limit (4.6) -/

lemma g3_Qt_cont (Q₀ : ℂ) (B : ℕ) : Continuous (g3_Qt Q₀ B) := by
  unfold g3_Qt; fun_prop

lemma g3_Xt_cont (X₀ : ℂ) (A : ℤ) : Continuous (g3_Xt X₀ A) := by
  unfold g3_Xt; fun_prop

lemma g3_poch_cont {a q : ℝ → ℂ} (ha : Continuous a) (hq : Continuous q) (n : ℕ) :
    Continuous fun t ↦ (a t; q t)_n := by
  simp only [qPochhammer]
  exact continuous_finsetProd _ fun i _ ↦ continuous_const.sub (ha.mul (hq.pow i))

lemma g3_u_cont (hX : ‖X₀‖ = 1) (n : ℕ) : Continuous (g3_u Q₀ X₀ A B n) := by
  have hQ := g3_Qt_cont Q₀ B
  have hXc := g3_Xt_cont X₀ A
  have hd : Continuous fun t ↦ g3_Qt Q₀ B t / g3_Xt X₀ A t :=
    hQ.div hXc fun t ↦ g3_Xt_ne hX t
  unfold g3_u
  exact ((g3_poch_cont hd hQ n).mul (g3_poch_cont hXc hQ (n + 1))).mul (hQ.pow _)

/-- `‖Δ_m(X₀)‖ = 2 − 2 Re X₀^m`. -/
lemma g3_norm_Δ (hX : ‖X₀‖ = 1) : ‖g3_Δ m X₀‖ = 2 - 2 * (X₀ ^ m).re := by
  have hw : ‖X₀ ^ m‖ = 1 := by rw [norm_pow, hX, one_pow]
  have := g3_norm_pt hw 1
  rw [ofReal_one, mul_one, mul_one] at this
  rw [g3_Δ, inv_pow, this]; ring

/-- `Re w > 1/2` and `‖w‖ = 1` exclude `w³ = −1`. -/
lemma g3_one_add_cube_ne {w : ℂ} (hw : ‖w‖ = 1) (hc : 1 / 2 < w.re) : 1 + w ^ 3 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hn : w.re * w.re + w.im * w.im = 1 := by
    rw [← normSq_apply, ← Complex.sq_norm, hw, one_pow]
  simp [pow_succ] at hre him
  nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1 / 2)]

/-- **v238 Lemma P319 (b)**, (4.6): `−X^{−1} + X^{−2} g̃(X, Q) → F_m^{tail}(X₀; Q₀)`. -/
theorem g3_tail_limit (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1) (hB : 0 < B)
    (hc : 1 / 2 < (X₀ ^ m).re) :
    Tendsto (fun t ↦ -(g3_Xt X₀ A t)⁻¹ + (g3_Xt X₀ A t)⁻¹ ^ 2 *
      g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t)) (𝓝[>] 0) (𝓝 (g3_Ftail m Q₀ X₀)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hΔ : ‖g3_Δ m X₀‖ < 1 := by rw [g3_norm_Δ hX]; linarith
  obtain ⟨hsum0, -⟩ := g3_hasSum_limit (A := A) (B := B) hm hq hΔ
  set e := (Nat.divModEquiv m).symm
  set C₁ := 16 ^ m * m * (12 * (|(A : ℝ)| + m * B))
  set a := (2 * (X₀ ^ m).re - 1) / 4
  have ha : 0 < a := by simp only [a]; linarith
  set lam := min a (2 * √(a * (Real.log 2 / (m * m * B)) * (m * B)))
  have hlam : 0 < lam := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < B := by exact_mod_cast hB
    have := Real.log_pos one_lt_two
    exact lt_min ha (by positivity)
  set K := Real.exp (2 * C₁) * (1 + Real.exp |(A : ℝ)|) ^ (2 * m)
  -- `g̃` as a sum over `(s, j)`
  have hgt : ∀ t, g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t) =
      ∑' p : ℕ × Fin m, g3_u Q₀ X₀ A B (e p) t := fun t ↦
    (e.tsum_eq (fun n ↦ g3_u Q₀ X₀ A B n t)).symm
  have hlim0 : ∑' p : ℕ × Fin m, g3_u Q₀ X₀ A B (e p) 0 = (1 - g3_Δ m X₀)⁻¹ * g3_S m Q₀ X₀ := by
    rw [e.tsum_eq (fun n ↦ g3_u Q₀ X₀ A B n 0)]; exact hsum0.tsum_eq
  have hbs : Summable fun p : ℕ × Fin m ↦ K * Real.exp (-(lam * √(p.1 : ℝ))) := by
    have h1 := g3_summable_exp_sqrt hlam
    have := summable_mul_of_summable_norm (R := ℝ) (f := fun s : ℕ ↦ Real.exp (-(lam * √s)))
      (g := fun _ : Fin m ↦ K) (by simpa using h1) (Summable.of_finite)
    simpa [mul_comm] using this
  -- eventually small `t`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 ∧ (|(A : ℝ)| + m * B) * t ≤ 1 ∧ C₁ * t ≤ a := by
    have hc0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have e1 := hc0.eventually (ge_mem_nhds one_pos)
    have e2 := (hc0.const_mul (|(A : ℝ)| + m * B)).eventually
      (ge_mem_nhds (by simp : (|(A : ℝ)| + m * B) * 0 < 1))
    have e3 := (hc0.const_mul C₁).eventually (ge_mem_nhds (by simpa using ha : C₁ * 0 < a))
    filter_upwards [self_mem_nhdsWithin, e1, e2, e3] with t h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  have hT := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
    (f := fun t p ↦ g3_u Q₀ X₀ A B (e p) t) (g := fun p ↦ g3_u Q₀ X₀ A B (e p) 0) hbs
    (fun p ↦ ((g3_u_cont hX _).tendsto 0).mono_left nhdsWithin_le_nhds)
    (hev.mono fun t ⟨h0, h1, h2, h3⟩ p ↦ g3_u_bound hm hq hX hB h0 h1 h2 h3 p.1 p.2 p.2.2)
  simp only [hlim0] at hT
  have hXl : Tendsto (g3_Xt X₀ A) (𝓝[>] 0) (𝓝 X₀) := by
    have := ((g3_Xt_cont X₀ A).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [g3_Xt_zero] at this
  have hXi := hXl.inv₀ hX0
  have := (hXi.neg).add ((hXi.pow 2).mul hT)
  simp only [hgt]
  rw [g3_Ftail]
  convert this using 2
  ring

end MockTheta.G3
