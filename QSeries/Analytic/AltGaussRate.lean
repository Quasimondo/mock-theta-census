module

public import QSeries.Analytic.AltSumRate
public import QSeries.Analytic.SectorOnePlus
import Mathlib.Tactic

/-!
# Alternating Gaussian sums: `Σ_j (−1)^j e^{−x(Aj² + Bj + C)} = 1/2 + O(|x|)`

For `A > 0`, `B, C ≥ 0`, as `x → 0` in every sector `κ|x| ≤ Re x`:
`2·Σ_{j≥0} (−1)^j e^{−x(Aj² + Bj + C)} = 1 + O(|x|)` (`onePlusO_alt_gauss`).

The second-difference bound of `AltSumRate.lean` gives only `O(|x|^{1/2})`; here one Euler
step `Σ(−1)^j g_j = g₀/2 + Σ(−1)^j(g_j − g_{j+1})/2` (`alt_tsum_euler_step`) is applied first,
so that third derivatives enter, whose sums over `j` are `O(|x|)`.
-/

@[expose] public section

open Complex Filter

noncomputable section

namespace QSeries.Analytic

/-- `Σ_j (−1)^j g_j = g₀/2 + (Σ_j (−1)^j (g_j − g_{j+1}))/2`. -/
theorem alt_tsum_euler_step (g : ℕ → ℂ) (hg : Summable fun j ↦ ‖g j‖) :
    ∑' j : ℕ, (-1) ^ j * g j = g 0 / 2 + (∑' j : ℕ, (-1) ^ j * (g j - g (j + 1))) / 2 := by
  have hs0 : Summable fun j : ℕ ↦ (-1 : ℂ) ^ j * g j :=
    Summable.of_norm_bounded hg fun j ↦ by simp
  have hs1 : Summable fun j : ℕ ↦ (-1 : ℂ) ^ j * g (j + 1) :=
    Summable.of_norm_bounded ((summable_nat_add_iff 1).2 hg) fun j ↦ by simp
  have h0 := hs0.tsum_eq_zero_add
  have e : ∑' j : ℕ, (-1 : ℂ) ^ j * (g j - g (j + 1)) =
      ∑' j : ℕ, (-1 : ℂ) ^ j * g j - ∑' j : ℕ, (-1 : ℂ) ^ j * g (j + 1) := by
    rw [← hs0.tsum_sub hs1]; congr 1; ext j; ring
  have e2 : ∑' j : ℕ, (-1 : ℂ) ^ (j + 1) * g (j + 1) = -∑' j : ℕ, (-1 : ℂ) ^ j * g (j + 1) := by
    rw [← tsum_neg]; congr 1; ext j; ring
  rw [e2] at h0
  rw [e]; simp only [pow_zero, one_mul] at h0
  linear_combination h0 / 2

/-- `w ≤ e^{w²/2}` and `w³ ≤ 2e^{w²/2}` for `w ≥ 0`. -/
lemma le_exp_sq_half (w : ℝ) : w ≤ Real.exp (w ^ 2 / 2) := by
  have := Real.add_one_le_exp (w ^ 2 / 2); nlinarith [sq_nonneg (w - 1)]

lemma pow_three_le_exp_sq_half (w : ℝ) : w ^ 3 ≤ 2 * Real.exp (w ^ 2 / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ w ^ 2 / 2)
  nlinarith [sq_nonneg (w * (w / 2 - 1)), sq_nonneg w]

/-- For `y ≥ j ≥ 0`, `a > 0`, `r = √a`: `y e^{−ay²} ≤ e^{−aj²/2}/r`. -/
lemma mul_exp_neg_le {a y : ℝ} (ha : 0 < a) {j : ℝ} (hj : 0 ≤ j) (hjy : j ≤ y) :
    y * Real.exp (-(a * y ^ 2)) ≤ Real.exp (-(a / 2 * j ^ 2)) / Real.sqrt a := by
  have hr := Real.sqrt_pos.2 ha
  have hrr := Real.sq_sqrt ha.le
  rw [le_div_iff₀ hr]
  have h1 := le_exp_sq_half (Real.sqrt a * y)
  have e : Real.exp (-(a * y ^ 2)) = Real.exp (-(a / 2 * y ^ 2)) * Real.exp (-(a / 2 * y ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(a / 2 * y ^ 2)) ≤ Real.exp (-(a / 2 * j ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hj hjy 2])
  have h3 : Real.sqrt a * y * Real.exp (-(a / 2 * y ^ 2)) ≤ 1 := by
    have : (Real.sqrt a * y) ^ 2 / 2 = a / 2 * y ^ 2 := by rw [mul_pow, hrr]; ring
    rw [this] at h1
    calc Real.sqrt a * y * Real.exp (-(a / 2 * y ^ 2)) ≤
        Real.exp (a / 2 * y ^ 2) * Real.exp (-(a / 2 * y ^ 2)) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  calc y * Real.exp (-(a * y ^ 2)) * Real.sqrt a =
      (Real.sqrt a * y * Real.exp (-(a / 2 * y ^ 2))) * Real.exp (-(a / 2 * y ^ 2)) := by
        rw [e]; ring
    _ ≤ 1 * Real.exp (-(a / 2 * j ^ 2)) := by
        gcongr
    _ = _ := one_mul _

/-- For `y ≥ j ≥ 0`, `a > 0`, `r = √a`: `y³ e^{−ay²} ≤ 2e^{−aj²/2}/r³`. -/
lemma pow_three_mul_exp_neg_le {a y : ℝ} (ha : 0 < a) {j : ℝ} (hj : 0 ≤ j)
    (hjy : j ≤ y) :
    y ^ 3 * Real.exp (-(a * y ^ 2)) ≤ 2 * Real.exp (-(a / 2 * j ^ 2)) / Real.sqrt a ^ 3 := by
  have hr := Real.sqrt_pos.2 ha
  have hrr := Real.sq_sqrt ha.le
  rw [le_div_iff₀ (by positivity)]
  have h1 := pow_three_le_exp_sq_half (Real.sqrt a * y)
  have e : Real.exp (-(a * y ^ 2)) = Real.exp (-(a / 2 * y ^ 2)) * Real.exp (-(a / 2 * y ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(a / 2 * y ^ 2)) ≤ Real.exp (-(a / 2 * j ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hj hjy 2])
  have h3 : (Real.sqrt a * y) ^ 3 * Real.exp (-(a / 2 * y ^ 2)) ≤ 2 := by
    have : (Real.sqrt a * y) ^ 2 / 2 = a / 2 * y ^ 2 := by rw [mul_pow, hrr]; ring
    rw [this] at h1
    calc (Real.sqrt a * y) ^ 3 * Real.exp (-(a / 2 * y ^ 2)) ≤
        2 * Real.exp (a / 2 * y ^ 2) * Real.exp (-(a / 2 * y ^ 2)) := by gcongr
      _ = 2 := by rw [mul_assoc, ← Real.exp_add]; simp
  calc y ^ 3 * Real.exp (-(a * y ^ 2)) * Real.sqrt a ^ 3 =
      ((Real.sqrt a * y) ^ 3 * Real.exp (-(a / 2 * y ^ 2))) * Real.exp (-(a / 2 * y ^ 2)) := by
        rw [e]; ring
    _ ≤ 2 * Real.exp (-(a / 2 * j ^ 2)) := by gcongr

section Gauss

variable (A B C : ℝ) (x : ℂ)

/-- The phase `f(y) = Ay² + By + C`. -/
def gaussF (y : ℝ) : ℝ := A * y ^ 2 + B * y + C

/-- `W(y) = e^{−x f(y)}` and its first three derivatives. -/
def gaussW (y : ℝ) : ℂ := cexp (-x * (gaussF A B C y : ℂ))

def gaussW1 (y : ℝ) : ℂ := -x * ((2 * A * y + B : ℝ) : ℂ) * gaussW A B C x y

def gaussW2 (y : ℝ) : ℂ :=
  (x ^ 2 * ((2 * A * y + B : ℝ) : ℂ) ^ 2 - 2 * A * x) * gaussW A B C x y

def gaussW3 (y : ℝ) : ℂ :=
  (6 * A * x ^ 2 * ((2 * A * y + B : ℝ) : ℂ) - x ^ 3 * ((2 * A * y + B : ℝ) : ℂ) ^ 3) *
    gaussW A B C x y

variable {A B C x}

lemma hasDerivAt_gaussF (y : ℝ) :
    HasDerivAt (fun y ↦ ((gaussF A B C y : ℝ) : ℂ)) ((2 * A * y + B : ℝ) : ℂ) y := by
  have h : HasDerivAt (gaussF A B C) (2 * A * y + B) y := by
    have := (((hasDerivAt_pow 2 y).const_mul A).add ((hasDerivAt_id' y).const_mul B)).add_const C
    exact this.congr_deriv (by norm_num; ring)
  exact h.ofReal_comp

lemma hasDerivAt_gaussLin (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((2 * A * y + B : ℝ) : ℂ)) ((2 * A : ℝ) : ℂ) y := by
  have h : HasDerivAt (fun y : ℝ ↦ 2 * A * y + B) (2 * A) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * A)).add_const B
  exact h.ofReal_comp

lemma hasDerivAt_gaussW (y : ℝ) : HasDerivAt (gaussW A B C x) (gaussW1 A B C x y) y := by
  have := ((hasDerivAt_gaussF (A := A) (B := B) (C := C) y).const_mul (-x)).cexp
  unfold gaussW1 gaussW; convert this using 1; ring

lemma hasDerivAt_gaussW1 (y : ℝ) : HasDerivAt (gaussW1 A B C x) (gaussW2 A B C x y) y := by
  have := ((hasDerivAt_gaussLin (A := A) (B := B) y).const_mul (-x)).mul (hasDerivAt_gaussW (A := A)
    (B := B) (C := C) (x := x) y)
  unfold gaussW2; unfold gaussW1 at this ⊢; convert this using 1; push_cast; ring

lemma hasDerivAt_gaussW2 (y : ℝ) : HasDerivAt (gaussW2 A B C x) (gaussW3 A B C x y) y := by
  have h1 := ((hasDerivAt_gaussLin (A := A) (B := B) y).pow 2).const_mul (x ^ 2)
  have := (h1.sub_const (2 * A * x)).mul (hasDerivAt_gaussW (A := A) (B := B) (C := C)
    (x := x) y)
  unfold gaussW3; unfold gaussW2 at this ⊢; unfold gaussW1 at this
  convert this using 1; simp only [Pi.pow_apply]; push_cast; ring

variable (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C)
include hA hB hC

omit hA in
lemma norm_gaussW_le (hx : 0 ≤ x.re) {y : ℝ} (hy : 0 ≤ y) :
    ‖gaussW A B C x y‖ ≤ Real.exp (-(x.re * A * y ^ 2)) := by
  rw [gaussW, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (-x * (gaussF A B C y : ℂ)).re = -(x.re * gaussF A B C y) := by
    rw [neg_mul, neg_re, Complex.re_mul_ofReal]
  rw [this, gaussF]
  have : 0 ≤ x.re * (B * y + C) := mul_nonneg hx (by positivity)
  nlinarith

lemma norm_gaussW_le_one (hx : 0 ≤ x.re) {y : ℝ} (hy : 0 ≤ y) : ‖gaussW A B C x y‖ ≤ 1 :=
  (norm_gaussW_le (A := A) hB hC hx hy).trans (by
    rw [Real.exp_le_one_iff]; have := mul_nonneg (mul_nonneg hx hA.le) (sq_nonneg y); linarith)

lemma norm_gaussW1_le (hx : 0 ≤ x.re) {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 2) :
    ‖gaussW1 A B C x y‖ ≤ ‖x‖ * (4 * A + B) := by
  rw [gaussW1, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h1 := norm_gaussW_le_one hA hB hC hx hy
  have h2 : 2 * A * y + B ≤ 4 * A + B := by nlinarith
  calc ‖x‖ * (2 * A * y + B) * ‖gaussW A B C x y‖ ≤ ‖x‖ * (4 * A + B) * 1 := by
        gcongr
    _ = _ := mul_one _

/-- The third derivative on `[j, ∞)`, `a = A·Re x`, `r = √a`. -/
lemma norm_gaussW3_le (hx : 0 < x.re) {j y : ℝ} (hj : 0 ≤ j) (hjy : j ≤ y) :
    ‖gaussW3 A B C x y‖ ≤ Real.exp (-(x.re * A / 2 * j ^ 2)) *
      (6 * A * ‖x‖ ^ 2 * (2 * A + B) * (1 / Real.sqrt (x.re * A) + 1) +
        4 * ‖x‖ ^ 3 * (2 * A + B) ^ 3 * (2 / Real.sqrt (x.re * A) ^ 3 + 1)) := by
  have hy : 0 ≤ y := hj.trans hjy
  set a := x.re * A with ha_def
  have ha : 0 < a := mul_pos hx hA
  set E := Real.exp (-(a / 2 * j ^ 2))
  set e := Real.exp (-(a * y ^ 2))
  set K := 2 * A + B
  set L := 2 * A * y + B
  have hL0 : 0 ≤ L := by positivity
  have hLK : L ≤ K * (y + 1) := by nlinarith
  have hW := norm_gaussW_le (A := A) hB hC hx.le hy
  rw [show x.re * A * y ^ 2 = a * y ^ 2 by ring] at hW
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have h1 := mul_exp_neg_le ha hj hjy
  have h3 := pow_three_mul_exp_neg_le ha hj hjy
  have h0 : e ≤ E := Real.exp_le_exp.2 (by nlinarith [pow_le_pow_left₀ hj hjy 2])
  rw [gaussW3, norm_mul]
  have hfac : ‖6 * A * x ^ 2 * ((L : ℝ) : ℂ) - x ^ 3 * ((L : ℝ) : ℂ) ^ 3‖ ≤
      6 * A * ‖x‖ ^ 2 * L + ‖x‖ ^ 3 * L ^ 3 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0,
      Complex.norm_ofNat, abs_of_pos hA]
  have hK0 : 0 ≤ K := by positivity
  have hr := Real.sqrt_pos.2 ha
  have hc1 : L * e ≤ K * (E / Real.sqrt a + E) := by
    calc L * e ≤ K * (y + 1) * e := by gcongr
      _ = K * (y * e + e) := by ring
      _ ≤ K * (E / Real.sqrt a + E) := by gcongr
  have hc3 : L ^ 3 * e ≤ 4 * K ^ 3 * (2 * E / Real.sqrt a ^ 3 + E) := by
    have hy3 : (y + 1) ^ 3 ≤ 4 * (y ^ 3 + 1) := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
    calc L ^ 3 * e ≤ (K * (y + 1)) ^ 3 * e := by gcongr
      _ = K ^ 3 * ((y + 1) ^ 3 * e) := by ring
      _ ≤ K ^ 3 * (4 * (y ^ 3 + 1) * e) := by gcongr
      _ = 4 * K ^ 3 * (y ^ 3 * e + e) := by ring
      _ ≤ 4 * K ^ 3 * (2 * E / Real.sqrt a ^ 3 + E) := by gcongr
  calc ‖6 * A * x ^ 2 * ((L : ℝ) : ℂ) - x ^ 3 * ((L : ℝ) : ℂ) ^ 3‖ * ‖gaussW A B C x y‖
      ≤ (6 * A * ‖x‖ ^ 2 * L + ‖x‖ ^ 3 * L ^ 3) * e := by gcongr
    _ = 6 * A * ‖x‖ ^ 2 * (L * e) + ‖x‖ ^ 3 * (L ^ 3 * e) := by ring
    _ ≤ 6 * A * ‖x‖ ^ 2 * (K * (E / Real.sqrt a + E)) +
        ‖x‖ ^ 3 * (4 * K ^ 3 * (2 * E / Real.sqrt a ^ 3 + E)) := by gcongr
    _ = _ := by ring

omit hB hC in
lemma poly_aux {u ir m : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hm : u * ir ^ 2 ≤ m) {K : ℝ}
    (hK : 0 ≤ K) :
    (1 + ir) * (6 * A * u ^ 2 * K * (ir + 1) + 4 * u ^ 3 * K ^ 3 * (2 * ir ^ 3 + 1)) ≤
      u * (6 * A * K * (3 + 3 * m) + 4 * K ^ 3 * (2 + 3 * m + 4 * m ^ 2)) := by
  have hir1 : ir ≤ 1 + ir ^ 2 := by nlinarith [sq_nonneg (ir - 1)]
  have e1 : (1 + ir) * (ir + 1) ≤ 3 + 3 * ir ^ 2 := by nlinarith
  have h3 : ir ^ 3 ≤ ir ^ 2 + ir ^ 4 := by
    have := mul_le_mul_of_nonneg_left hir1 (sq_nonneg ir); nlinarith
  have e2 : (1 + ir) * (2 * ir ^ 3 + 1) ≤ 2 + 3 * ir ^ 2 + 4 * ir ^ 4 := by nlinarith
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have f1 : u ^ 2 * (3 + 3 * ir ^ 2) ≤ u * (3 + 3 * m) := by
    have : u ^ 2 * (3 + 3 * ir ^ 2) = 3 * u ^ 2 + 3 * u * (u * ir ^ 2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3 * u)
    nlinarith
  have f2 : u ^ 3 * (2 + 3 * ir ^ 2 + 4 * ir ^ 4) ≤ u * (2 + 3 * m + 4 * m ^ 2) := by
    have : u ^ 3 * (2 + 3 * ir ^ 2 + 4 * ir ^ 4) =
        2 * u ^ 3 + 3 * u ^ 2 * (u * ir ^ 2) + 4 * u * (u * ir ^ 2) ^ 2 := by ring
    rw [this]
    have a1 : 3 * u ^ 2 * (u * ir ^ 2) ≤ 3 * u * m := by
      have := mul_le_mul hu2 hm (by positivity) hu0
      nlinarith
    have a2 : 4 * u * (u * ir ^ 2) ^ 2 ≤ 4 * u * m ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hm 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have g1 : 0 ≤ 6 * A * K := by positivity
  have g2 : 0 ≤ 4 * K ^ 3 := by positivity
  calc (1 + ir) * (6 * A * u ^ 2 * K * (ir + 1) + 4 * u ^ 3 * K ^ 3 * (2 * ir ^ 3 + 1)) =
      6 * A * K * (u ^ 2 * ((1 + ir) * (ir + 1))) +
        4 * K ^ 3 * (u ^ 3 * ((1 + ir) * (2 * ir ^ 3 + 1))) := by ring
    _ ≤ 6 * A * K * (u ^ 2 * (3 + 3 * ir ^ 2)) +
        4 * K ^ 3 * (u ^ 3 * (2 + 3 * ir ^ 2 + 4 * ir ^ 4)) := by gcongr
    _ ≤ 6 * A * K * (u * (3 + 3 * m)) + 4 * K ^ 3 * (u * (2 + 3 * m + 4 * m ^ 2)) := by gcongr
    _ = _ := by ring

/-- `‖2Σ_j (−1)^j e^{−x f(j)} − 1‖ ≤ K‖x‖` for `κ‖x‖ ≤ Re x`, `‖x‖ ≤ 1`, `‖x‖C ≤ 1`. -/
theorem norm_two_alt_gauss_sub_one_le {κ : ℝ} (hκ : 0 < κ) (hx0 : x ≠ 0) (hs : κ * ‖x‖ ≤ x.re)
    (hx1 : ‖x‖ ≤ 1) (hxC : ‖x‖ * C ≤ 1) :
    ‖2 * ∑' j : ℕ, (-1) ^ j * gaussW A B C x j - 1‖ ≤
      (2 * C + (4 * A + B) / 2 + (4 * A + B) / 2 + Real.exp 1 / 4 *
        (6 * A * (2 * A + B) * (3 + 3 / (κ * A)) +
          4 * (2 * A + B) ^ 3 * (2 + 3 / (κ * A) + 4 / (κ * A) ^ 2))) * ‖x‖ := by
  have hu0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hre : 0 < x.re := lt_of_lt_of_le (mul_pos hκ hu0) hs
  set a := x.re * A with ha_def
  have ha : 0 < a := mul_pos hre hA
  set r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have hrr : r ^ 2 = a := Real.sq_sqrt ha.le
  set K := 2 * A + B
  have hK0 : 0 ≤ K := by positivity
  set g : ℕ → ℂ := fun j ↦ gaussW A B C x j
  have hgb : ∀ j : ℕ, ‖g j‖ ≤ Real.exp (-(a * (j : ℝ) ^ 2)) := fun j ↦ by
    have := norm_gaussW_le (A := A) hB hC hre.le (Nat.cast_nonneg (α := ℝ) j)
    simpa [ha_def, mul_assoc] using this
  have hgs : Summable fun j ↦ ‖g j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgb (summable_exp_neg_mul_sq ha)
  -- the Euler step
  have hE := alt_tsum_euler_step g hgs
  set U : ℝ → ℂ := fun y ↦ gaussW A B C x y - gaussW A B C x (y + 1)
  set M : ℕ → ℝ := fun j ↦ Real.exp (-(a / 2 * (j : ℝ) ^ 2)) *
      (6 * A * ‖x‖ ^ 2 * K * (1 / r + 1) + 4 * ‖x‖ ^ 3 * K ^ 3 * (2 / r ^ 3 + 1))
  have hMs : Summable M := (summable_exp_neg_mul_sq (half_pos ha)).mul_right _
  have hUj : ∀ j : ℕ, U (0 + 1 * j) = g j - g (j + 1) := fun j ↦ by
    change gaussW A B C x (0 + 1 * (j : ℝ)) - gaussW A B C x (0 + 1 * (j : ℝ) + 1) =
      gaussW A B C x (j : ℝ) - gaussW A B C x ((j + 1 : ℕ) : ℝ)
    rw [zero_add, one_mul, Nat.cast_succ]
  have key := norm_alt_tsum_sample_sub_le (W := U)
    (W1 := fun y ↦ gaussW1 A B C x y - gaussW1 A B C x (y + 1))
    (W2 := fun y ↦ gaussW2 A B C x y - gaussW2 A B C x (y + 1)) (x₀ := 0) (h := 1)
    (D := 2 * (‖x‖ * (4 * A + B))) (M := M) zero_le_one
    (fun y _ ↦ (hasDerivAt_gaussW y).sub (hasDerivAt_gaussW (y + 1)).comp_add_const)
    (fun y _ ↦ (hasDerivAt_gaussW1 y).sub (hasDerivAt_gaussW1 (y + 1)).comp_add_const)
    (by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (hgs.add ((summable_nat_add_iff 1).2 hgs))
      rw [hUj]; exact norm_sub_le _ _)
    (fun y hy ↦ by
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_gaussW1_le hA hB hC hre.le hy.1 (by linarith [hy.2])
      have h2 := norm_gaussW1_le hA hB hC hre.le (x := x) (y := y + 1) (by linarith [hy.1])
        (by linarith [hy.2])
      linarith)
    hMs
    (fun j y hy ↦ by
      simp only [zero_add, one_mul] at hy
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hb : ∀ z ∈ Set.Icc y (y + 1), ‖gaussW3 A B C x z‖ ≤ M j := fun z hz ↦ by
        have := norm_gaussW3_le hA hB hC hre hj0 (hy.trans hz.1)
        simpa [M, ha_def, K, r, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := gaussW2 A B C x)
        (f' := gaussW3 A B C x) (C := M j) (a := y) (b := y + 1)
        (fun z _ ↦ (hasDerivAt_gaussW2 z).hasDerivWithinAt) (fun z hz ↦ hb z ⟨hz.1, hz.2.le⟩)
        (y + 1) ⟨by linarith, le_rfl⟩
      rw [norm_sub_rev]; simpa using this)
  simp only [hUj] at key
  -- the pieces
  have hU0 : ‖U 0‖ ≤ ‖x‖ * (4 * A + B) := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := gaussW A B C x)
      (f' := gaussW1 A B C x) (C := ‖x‖ * (4 * A + B)) (a := 0) (b := 1)
      (fun z _ ↦ (hasDerivAt_gaussW z).hasDerivWithinAt)
      (fun z hz ↦ norm_gaussW1_le hA hB hC hre.le hz.1 (by linarith [hz.2])) 1 ⟨zero_le_one, le_rfl⟩
    simp only [U, zero_add]; rw [norm_sub_rev]; simpa using this
  have hg0 : ‖g 0 - 1‖ ≤ 2 * ‖x‖ * C := by
    have e : g 0 = cexp (-x * (C : ℂ)) := by simp [g, gaussW, gaussF]
    rw [e]
    have h1 : ‖-x * (C : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]; exact hxC
    refine (Complex.norm_exp_sub_one_le h1).trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]; ring
  have hSE : ∑' j : ℕ, Real.exp (-(a / 2 * (j : ℝ) ^ 2)) ≤ Real.exp 1 * (1 + 1 / r) := by
    refine (tsum_exp_neg_mul_sq_le (half_pos ha)).trans ?_
    gcongr
    have h2 : r ≤ 2 * Real.sqrt (a / 2) := by
      rw [show r = Real.sqrt a from rfl, show 2 * Real.sqrt (a / 2) = Real.sqrt (4 * (a / 2)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h2
  set Kc := 6 * A * ‖x‖ ^ 2 * K * (1 / r + 1) + 4 * ‖x‖ ^ 3 * K ^ 3 * (2 / r ^ 3 + 1)
  have hKc0 : 0 ≤ Kc := by positivity
  have hSM : ∑' j, M j ≤ Real.exp 1 * (1 + 1 / r) * Kc := by
    simp only [M]; rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hSE hKc0
  -- the polynomial inequality
  set u := ‖x‖
  set ir := 1 / r
  have hir : 0 < ir := by positivity
  have hir2 : u * ir ^ 2 ≤ 1 / (κ * A) := by
    rw [show ir ^ 2 = 1 / a by rw [show ir = 1 / r from rfl, div_pow, hrr, one_pow],
      mul_one_div, div_le_div_iff₀ ha (by positivity)]
    nlinarith
  set m := 1 / (κ * A)
  have hm0 : 0 ≤ m := by positivity
  have hir1 : ir ≤ 1 + ir ^ 2 := by nlinarith [sq_nonneg (ir - 1)]
  have hu1 : u ≤ 1 := hx1
  have hu0' : 0 ≤ u := hu0.le
  have hpoly : (1 + ir) * Kc ≤
      u * (6 * A * K * (3 + 3 * m) + 4 * K ^ 3 * (2 + 3 * m + 4 * m ^ 2)) := by
    have hKc : Kc = 6 * A * u ^ 2 * K * (ir + 1) + 4 * u ^ 3 * K ^ 3 * (2 * ir ^ 3 + 1) := by
      simp only [Kc, ir, u]; ring
    rw [hKc]
    exact poly_aux hA hu0' hu1 hir2 hK0
  -- assemble
  have hT := key
  set T := ∑' j : ℕ, (-1 : ℂ) ^ j * (g j - g (j + 1))
  have h2S : 2 * ∑' j : ℕ, (-1) ^ j * gaussW A B C x j - 1 = (g 0 - 1) + T := by
    have : ∑' j : ℕ, (-1 : ℂ) ^ j * gaussW A B C x j = ∑' j : ℕ, (-1) ^ j * g j := rfl
    rw [this, hE]; ring
  have hTb : ‖T‖ ≤ ‖U 0‖ / 2 + 2 * (u * (4 * A + B)) / 4 + Real.exp 1 * (1 + ir) * Kc / 4 := by
    have := norm_sub_norm_le T (U 0 / 2)
    rw [norm_div, Complex.norm_ofNat] at this
    have hm : 1 * (2 * (u * (4 * A + B))) / 4 + 1 ^ 2 * (∑' j, M j) / 4 ≤
        2 * (u * (4 * A + B)) / 4 + Real.exp 1 * (1 + ir) * Kc / 4 := by
      simp only [one_mul, one_pow]; linarith
    linarith
  rw [h2S]
  calc ‖g 0 - 1 + T‖ ≤ ‖g 0 - 1‖ + ‖T‖ := norm_add_le _ _
    _ ≤ 2 * u * C + (u * (4 * A + B) / 2 + 2 * (u * (4 * A + B)) / 4 +
        Real.exp 1 * ((1 + ir) * Kc) / 4) := by
        have := hTb; rw [mul_assoc (Real.exp 1)] at this
        linarith [hU0]
    _ ≤ 2 * u * C + (u * (4 * A + B) / 2 + 2 * (u * (4 * A + B)) / 4 + Real.exp 1 *
        (u * (6 * A * K * (3 + 3 * m) + 4 * K ^ 3 * (2 + 3 * m + 4 * m ^ 2))) / 4) := by
        gcongr
    _ = _ := by simp only [m, K, u]; ring

/-- **`2Σ_j (−1)^j e^{−x(Aj² + Bj + C)} = 1 + O(|x|)`** in every sector `κ|x| ≤ Re x`. -/
theorem onePlusO_alt_gauss :
    OnePlusO fun x ↦ 2 * ∑' j : ℕ, (-1) ^ j * gaussW A B C x j := by
  intro κ hκ
  refine ⟨_, min 1 (1 / (C + 1)), by positivity, fun x hx0 hs hδ ↦
    norm_two_alt_gauss_sub_one_le hA hB hC hκ hx0 hs (lt_of_lt_of_le hδ (min_le_left _ _)).le ?_⟩
  have h := lt_of_lt_of_le hδ (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at h
  nlinarith [norm_nonneg x]

end Gauss



end QSeries.Analytic
