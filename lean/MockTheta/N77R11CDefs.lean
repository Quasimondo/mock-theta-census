module

public import MockTheta.N77R10T322
public import QSeries.Ball.PowNorm
public import QSeries.Ball.SqrtLog
import Mathlib.Tactic

/-!
# `A_ε(h, k) ≠ 0` by ball arithmetic: the evaluator

For odd `k ≥ 3`, `ζ = e(h/k)`, `x = φ^{−1/k}` (so `u₀ = x²`) and
`P = ∏_{b=1}^{k−1}(1 − ζ^{2b}u₀) ≠ 0`, the product `P·A_ε(h, k)` is the polynomial expression
`(1 − ζ)Σ_{n ≤ (k−1)/2}(−ε)^{n+1}ζⁿ(ζ; ζ²)_n x^{n+1}Σ_{r<k}ζ^{r(r+1)/2}Suf_r·(xζ^{n+1})^r`,
`Suf_r = ∏_{b=r+1}^{k−1}(1 − ζ^{2b}x²)` (`n77_r11_PA`). It is evaluated on balls
(`QSeries.Ball`) by a backward Horner loop in `r` (`n77_r11_bk`, using `ζ^{k} = 1`) inside a
forward loop in `n` (`n77_r11_fw`); `n77_r11_check k h x0 x1` checks `|P·A_ε| ≥ 1` for both
`ε = ±1`, given `x0 ≤ 2⁶⁴x ≤ x1` (checked by `n77_r11_xok`). Soundness: `n77_r11_Aeps_ne`.
-/

open Complex Finset QSeries.Modular QSeries.Ball QSeries.Ball.CBall
open scoped QTheory Real

@[expose] public section

namespace MockTheta.N77

/-! ### The evaluator -/

/-- `1 − z` on balls. -/
def n77_r11_sub1 (x : CBall) : CBall := add one (neg x)

/-- State of the backward loop at `r`: `Suf_r`, `ζ^{2r}`, `ζ^{r(r+1)/2}`, `ζ^{−r}`, and the
Horner sum `Σ_{i ≤ k−1−r} d_{r+i}Yⁱ`. -/
structure n77_r11_St where
  s : CBall
  z2 : CBall
  tri : CBall
  cb : CBall
  acc : CBall

/-- The backward loop, `j` steps from `r = k − 1`. -/
def n77_r11_bk (zB zb2B x2B YB : CBall) : ℕ → n77_r11_St
  | 0 => ⟨one, zb2B, one, zB, one⟩
  | j + 1 =>
    let st := n77_r11_bk zB zb2B x2B YB j
    let s := mul st.s (n77_r11_sub1 (mul st.z2 x2B))
    let tri := mul st.tri st.cb
    ⟨s, mul st.z2 zb2B, tri, mul st.cb zB, add (mul tri s) (mul YB st.acc)⟩

/-- State of the forward loop at `j`: `ζ^j(ζ; ζ²)_j x^{j+1}`, `ζ^{j+1}`, `ζ^{2j+1}` and the two
partial sums (for `ε = −1` and `ε = 1`). -/
structure n77_r11_Fw where
  v : CBall
  zn : CBall
  zo : CBall
  sA : CBall
  sB : CBall

/-- The forward loop. -/
def n77_r11_fw (k : ℕ) (zB zb2B z2B xB x2B : CBall) : ℕ → n77_r11_Fw
  | 0 => ⟨xB, zB, zB, zero, zero⟩
  | j + 1 =>
    let st := n77_r11_fw k zB zb2B z2B xB x2B j
    let p := mul st.v (n77_r11_bk zB zb2B x2B (mul xB st.zn) (k - 1)).acc
    ⟨mul (mul (mul st.v zB) (n77_r11_sub1 st.zo)) xB, mul st.zn zB, mul st.zo z2B,
      add st.sA p, if j % 2 = 0 then add st.sB (neg p) else add st.sB p⟩

/-- The ball of `2πh/k`. -/
def n77_r11_angB (k h : ℕ) : CBall := divInt (mul (ofRat (2 * h) 1) piB) k

/-- `|P·A_ε(h, k)| ≥ 1` for `ε = ±1`, given the ball `zB` of `ζ`. -/
def n77_r11_checkZ (k : ℕ) (zB : CBall) (x0 x1 : ℤ) : Bool :=
  absGe (mul (n77_r11_sub1 zB) (n77_r11_fw k zB (mul (conjB zB) (conjB zB)) (mul zB zB)
      (realB x0 x1) (mul (realB x0 x1) (realB x0 x1)) ((k + 1) / 2)).sA) S &&
    absGe (mul (n77_r11_sub1 zB) (n77_r11_fw k zB (mul (conjB zB) (conjB zB)) (mul zB zB)
      (realB x0 x1) (mul (realB x0 x1) (realB x0 x1)) ((k + 1) / 2)).sB) S

/-- `|P·A_ε(h, k)| ≥ 1` for `ε = ±1`, with `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1`. -/
def n77_r11_check (k h : ℕ) (x0 x1 : ℤ) : Bool :=
  (expA (mulI (n77_r11_angB k h))).elim false fun zB ↦ n77_r11_checkZ k zB x0 x1

/-- The numerator of `2⁶⁴φ`. -/
def n77_r11_G0 : ℤ := 29847458893032750101

/-- `x0 ≤ 2⁶⁴φ^{−1/k} ≤ x1`, via `(x0/2⁶⁴)^k ≤ φ^{−1} ≤ (x1/2⁶⁴)^k`. -/
def n77_r11_xok (k : ℕ) (x0 x1 : ℤ) : Bool :=
  decide (0 ≤ x0 ∧ 0 ≤ x1 ∧ x0 ^ k ≤ (n77_r11_G0 - S) * S ^ (k - 1) ∧
    (n77_r11_G0 + 1 - S) * S ^ (k - 1) ≤ x1 ^ k)

/-- All `0 < h < k` coprime to `k`. -/
def n77_r11_checkK (k : ℕ) (x0 x1 : ℤ) : Bool :=
  n77_r11_xok k x0 x1 && (List.range k).all fun h ↦ Nat.gcd h k != 1 || n77_r11_check k h x0 x1

noncomputable section

/-! ### Exact values -/

/-- `Suf_r = ∏_{b=r+1}^{k−1}(1 − ζ^{2b}X)`. -/
def n77_r11_suf (ζ X : ℂ) (k r : ℕ) : ℂ := ∏ b ∈ Ico (r + 1) k, (1 - ζ ^ (2 * b) * X)

/-- `d_r = ζ^{r(r+1)/2}Suf_r`. -/
def n77_r11_d (ζ X : ℂ) (k r : ℕ) : ℂ := ζ ^ (r + 1).choose 2 * n77_r11_suf ζ X k r

/-- The inner sum `Σ_{r<k} d_r Y^r`. -/
def n77_r11_I (ζ X Y : ℂ) (k : ℕ) : ℂ := ∑ r ∈ range k, n77_r11_d ζ X k r * Y ^ r

lemma n77_r11_pow_choose (k : ℕ) (hk : Odd k) {ζ : ℂ} (hζ : ζ ^ k = 1) : ζ ^ k.choose 2 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [Nat.choose_two_right, show (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m by
    rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_cancel_left _ two_pos], pow_mul, hζ, one_pow]

/-- Soundness of the backward loop. -/
lemma n77_r11_bk_mem {k : ℕ} (hk : Odd k) {ζ X Y : ℂ} (hζ : ζ ^ k = 1) {zB zb2B x2B YB : CBall}
    (hz : Mem ζ zB) (hzb : Mem (ζ⁻¹ * ζ⁻¹) zb2B) (hx : Mem X x2B) (hY : Mem Y YB) :
    ∀ j r : ℕ, j + r + 1 = k →
      Mem (n77_r11_suf ζ X k r) (n77_r11_bk zB zb2B x2B YB j).s ∧
      Mem (ζ ^ (2 * r)) (n77_r11_bk zB zb2B x2B YB j).z2 ∧
      Mem (ζ ^ (r + 1).choose 2) (n77_r11_bk zB zb2B x2B YB j).tri ∧
      Mem (ζ ^ r)⁻¹ (n77_r11_bk zB zb2B x2B YB j).cb ∧
      Mem (∑ i ∈ range (j + 1), n77_r11_d ζ X k (r + i) * Y ^ i)
        (n77_r11_bk zB zb2B x2B YB j).acc := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (by obtain ⟨m, rfl⟩ := hk; omega)] at hζ; exact zero_ne_one hζ
  intro j
  induction j with
  | zero =>
    intro r hr
    simp only [zero_add] at hr
    subst hr
    have hs : n77_r11_suf ζ X (r + 1) r = 1 := by simp [n77_r11_suf]
    have ht : ζ ^ (r + 1).choose 2 = 1 := n77_r11_pow_choose _ hk hζ
    simp only [n77_r11_bk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hs]; exact mem_one
    · convert hzb using 1
      field_simp
      rw [← pow_add, show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul', hζ, one_pow]
    · rw [ht]; exact mem_one
    · convert hz using 1
      rw [inv_eq_iff_eq_inv]
      exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ])
    · simp only [zero_add, range_one, sum_singleton, add_zero, pow_zero, mul_one, n77_r11_d, ht,
        hs]
      exact mem_one
  | succ j ih =>
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (r + 1) (by omega)
    have hsuf : n77_r11_suf ζ X k r =
        n77_r11_suf ζ X k (r + 1) * (1 - ζ ^ (2 * (r + 1)) * X) := by
      rw [n77_r11_suf, n77_r11_suf, Finset.prod_eq_prod_Ico_succ_bot (by omega), mul_comm]
    have hS : Mem (n77_r11_suf ζ X k r) (n77_r11_bk zB zb2B x2B YB (j + 1)).s := by
      rw [hsuf]
      exact mem_mul h1 (mem_add mem_one (mem_neg (mem_mul h2 hx)))
    have hT : Mem (ζ ^ (r + 1).choose 2) (n77_r11_bk zB zb2B x2B YB (j + 1)).tri := by
      have e : ζ ^ (r + 1).choose 2 = ζ ^ (r + 1 + 1).choose 2 * (ζ ^ (r + 1))⁻¹ := by
        rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right, pow_add]
        field_simp
      rw [e]
      exact mem_mul h3 h4
    refine ⟨hS, ?_, hT, ?_, ?_⟩
    · have e : ζ ^ (2 * r) = ζ ^ (2 * (r + 1)) * (ζ⁻¹ * ζ⁻¹) := by
        field_simp; ring
      rw [e]; exact mem_mul h2 hzb
    · have e : (ζ ^ r)⁻¹ = (ζ ^ (r + 1))⁻¹ * ζ := by
        field_simp; ring
      rw [e]; exact mem_mul h4 hz
    · have e : ∑ i ∈ range (j + 1 + 1), n77_r11_d ζ X k (r + i) * Y ^ i =
          ζ ^ (r + 1).choose 2 * n77_r11_suf ζ X k r +
            Y * ∑ i ∈ range (j + 1), n77_r11_d ζ X k (r + 1 + i) * Y ^ i := by
        rw [Finset.sum_range_succ', mul_sum]
        simp only [add_zero, pow_zero, mul_one, n77_r11_d]
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        rw [show r + (i + 1) = r + 1 + i by ring, pow_succ]; ring
      rw [e]
      exact mem_add (mem_mul hT hS) (mem_mul hY h5)

/-- `vⱼ = ζ^j(ζ; ζ²)_j x^{j+1}`. -/
def n77_r11_v (ζ x : ℂ) (j : ℕ) : ℂ := ζ ^ j * qPochhammer ζ (ζ ^ 2) j * x ^ (j + 1)

/-- Soundness of the forward loop. -/
lemma n77_r11_fw_mem {k : ℕ} (hk : Odd k) {ζ x : ℂ} (hζ : ζ ^ k = 1)
    {zB zb2B z2B xB x2B : CBall} (hz : Mem ζ zB) (hzb : Mem (ζ⁻¹ * ζ⁻¹) zb2B)
    (hz2 : Mem (ζ * ζ) z2B) (hx : Mem x xB) (hx2 : Mem (x * x) x2B) (j : ℕ) :
    Mem (n77_r11_v ζ x j) (n77_r11_fw k zB zb2B z2B xB x2B j).v ∧
    Mem (ζ ^ (j + 1)) (n77_r11_fw k zB zb2B z2B xB x2B j).zn ∧
    Mem (ζ ^ (2 * j + 1)) (n77_r11_fw k zB zb2B z2B xB x2B j).zo ∧
    Mem (∑ n ∈ range j, n77_r11_v ζ x n * n77_r11_I ζ (x * x) (x * ζ ^ (n + 1)) k)
      (n77_r11_fw k zB zb2B z2B xB x2B j).sA ∧
    Mem (∑ n ∈ range j, (-1) ^ (n + 1) * n77_r11_v ζ x n *
        n77_r11_I ζ (x * x) (x * ζ ^ (n + 1)) k)
      (n77_r11_fw k zB zb2B z2B xB x2B j).sB := by
  have hk1 : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [n77_r11_v, n77_r11_fw] using hx
    · simpa [n77_r11_fw] using hz
    · simpa [n77_r11_fw] using hz
    · simpa [n77_r11_fw] using mem_zero
    · simpa [n77_r11_fw] using mem_zero
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hI : Mem (n77_r11_I ζ (x * x) (x * ζ ^ (j + 1)) k)
        (n77_r11_bk zB zb2B x2B (mul xB (n77_r11_fw k zB zb2B z2B xB x2B j).zn) (k - 1)).acc := by
      have := (n77_r11_bk_mem hk hζ hz hzb hx2 (mem_mul hx h2) (k - 1) 0 (by omega)).2.2.2.2
      simpa [n77_r11_I, Nat.sub_add_cancel hk1] using this
    have hp := mem_mul h1 hI
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have e : n77_r11_v ζ x (j + 1) = n77_r11_v ζ x j * ζ * (1 - ζ ^ (2 * j + 1)) * x := by
        simp only [n77_r11_v, qPochhammer, prod_range_succ]
        rw [show ζ * (ζ ^ 2) ^ j = ζ ^ (2 * j + 1) by ring]; ring
      rw [e]
      exact mem_mul (mem_mul (mem_mul h1 hz) (mem_add mem_one (mem_neg h3))) hx
    · rw [pow_succ]; exact mem_mul h2 hz
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, pow_add, sq]; exact mem_mul h3 hz2
    · rw [sum_range_succ]; exact mem_add h4 hp
    · simp only [n77_r11_fw]
      rw [sum_range_succ]
      split_ifs with hj
      · have : (-1 : ℂ) ^ (j + 1) = -1 := by
          rw [pow_succ, (Nat.even_iff.2 hj).neg_one_pow]; ring
        rw [this]
        convert mem_add h5 (mem_neg hp) using 1; ring
      · have : (-1 : ℂ) ^ (j + 1) = 1 := by
          rw [pow_succ, (Nat.odd_iff.2 (by omega)).neg_one_pow]; ring
        rw [this]
        convert mem_add h5 hp using 1; ring

/-! ### `P·A_ε` -/

/-- `ζ = e(h/k)` has `ζ^k = 1` for natural `h`. -/
lemma n77_r11_zeta_pow {k : ℕ} (hk : k ≠ 0) (h : ℤ) : qOf ((h : ℂ) / k) ^ k = 1 := by
  rw [qOf_pow, show (k : ℂ) * ((h : ℂ) / k) = (h : ℂ) by field_simp]
  exact qOf_int h

lemma n77_r11_norm_zeta (k : ℕ) (h : ℤ) : ‖qOf ((h : ℂ) / k)‖ = 1 := by
  rw [qOf, Complex.norm_exp]
  simp [Complex.div_re, Complex.mul_re]

/-- `x = φ^{−1/k}`. -/
def n77_r11_x (k : ℕ) : ℝ := Real.goldenRatio ^ (-(1 / k : ℝ))

lemma n77_r11_x_pos (k : ℕ) : 0 < n77_r11_x k := Real.rpow_pos_of_pos Real.goldenRatio_pos _

lemma n77_r11_gpow (k n : ℕ) : Real.goldenRatio ^ (-((n : ℝ) / k)) = n77_r11_x k ^ n := by
  rw [n77_r11_x, ← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le]
  congr 1; ring

lemma n77_r11_u0 (k : ℕ) : n77_r10_u0 k = n77_r11_x k ^ 2 := by
  rw [n77_r10_u0, ← n77_r11_gpow]; norm_num

lemma n77_r11_x_pow (k : ℕ) (hk : k ≠ 0) : n77_r11_x k ^ k = Real.goldenRatio⁻¹ := by
  rw [← n77_r11_gpow, div_self (by exact_mod_cast hk), Real.rpow_neg_one]

lemma n77_r11_x_lt (k : ℕ) (hk : k ≠ 0) : n77_r11_x k < 1 := by
  rw [n77_r11_x]
  apply Real.rpow_lt_one_of_one_lt_of_neg Real.one_lt_goldenRatio
  have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have : 0 < 1 / (k : ℝ) := by positivity
  linarith

lemma n77_r11_fac_ne (k : ℕ) (hk : k ≠ 0) (h : ℤ) (b : ℕ) :
    1 - qOf ((h : ℂ) / k) ^ (2 * b) * (n77_r10_u0 k : ℂ) ≠ 0 := by
  intro e
  have h1 : ‖qOf ((h : ℂ) / k) ^ (2 * b) * (n77_r10_u0 k : ℂ)‖ = 1 := by
    rw [← sub_eq_zero.1 e]; simp
  rw [norm_mul, norm_pow, n77_r11_norm_zeta, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, n77_r11_u0, abs_of_pos (by have := n77_r11_x_pos k; positivity)] at h1
  have := n77_r11_x_lt k hk
  have := n77_r11_x_pos k
  nlinarith

/-- `P = ∏_{b=1}^{k−1}(1 − ζ^{2b}u₀)`. -/
def n77_r11_P (h : ℤ) (k : ℕ) : ℂ :=
  ∏ b ∈ Ico 1 k, (1 - qOf ((h : ℂ) / k) ^ (2 * b) * (n77_r10_u0 k : ℂ))

lemma n77_r11_P_ne (h : ℤ) {k : ℕ} (hk : k ≠ 0) : n77_r11_P h k ≠ 0 :=
  prod_ne_zero_iff.2 fun b _ ↦ n77_r11_fac_ne k hk h b

/-- `P·B_{h,k}(n) = x^{n+1}Σ_{r<k}d_r(xζ^{n+1})^r`. -/
lemma n77_r11_PB (h : ℤ) {k : ℕ} (hk0 : k ≠ 0) (n : ℕ) :
    n77_r11_P h k * n77_r10_B h k n =
      ((n77_r11_x k : ℂ)) ^ (n + 1) * n77_r11_I (qOf ((h : ℂ) / k))
        ((n77_r11_x k : ℂ) * (n77_r11_x k : ℂ)) ((n77_r11_x k : ℂ) * qOf ((h : ℂ) / k) ^ (n + 1))
          k := by
  rw [n77_r10_B, show (-(((n : ℝ) + 1) / k)) = -(((n + 1 : ℕ) : ℝ) / k) by push_cast; ring,
    n77_r11_gpow, mul_left_comm, mul_sum, n77_r11_I, Complex.ofReal_pow]
  congr 1
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' : r + 1 ≤ k := by simp at hr; omega
  set ζ := qOf ((h : ℂ) / k)
  set x : ℂ := ((n77_r11_x k : ℝ) : ℂ)
  have hP : n77_r11_P h k = (∏ b ∈ Ico 1 (r + 1), (1 - ζ ^ (2 * b) * (n77_r10_u0 k : ℂ))) *
      n77_r11_suf ζ (x * x) k r := by
    rw [n77_r11_P, n77_r11_suf, ← Finset.prod_Ico_consecutive _ (by omega) hr']
    congr 1
    refine prod_congr rfl fun b _ ↦ ?_
    rw [n77_r11_u0]; push_cast; ring
  have hne : ∏ b ∈ Ico 1 (r + 1), (1 - ζ ^ (2 * b) * (n77_r10_u0 k : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun b _ ↦ n77_r11_fac_ne k hk0 h b
  rw [hP, n77_r11_d, n77_r11_gpow]
  push_cast
  rw [div_eq_mul_inv]
  calc _ = ((∏ b ∈ Ico 1 (r + 1), (1 - ζ ^ (2 * b) * (n77_r10_u0 k : ℂ))) *
        (∏ b ∈ Ico 1 (r + 1), (1 - ζ ^ (2 * b) * (n77_r10_u0 k : ℂ)))⁻¹) *
        (n77_r11_suf ζ (x * x) k r * (ζ ^ ((r + 1).choose 2 + r * (n + 1)) * x ^ r)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne, one_mul, pow_add]; ring

/-- **`P·A_ε` as a polynomial expression.** -/
lemma n77_r11_PA (ε : ℂ) (h : ℤ) {k : ℕ} (hk : 3 ≤ k) :
    n77_r11_P h k * n77_r10_Aeps ε h k =
      (1 - qOf ((h : ℂ) / k)) * ∑ n ∈ range ((k + 1) / 2), (-ε) ^ (n + 1) *
        n77_r11_v (qOf ((h : ℂ) / k)) (n77_r11_x k) n *
          n77_r11_I (qOf ((h : ℂ) / k)) (n77_r11_x k * n77_r11_x k)
            (n77_r11_x k * qOf ((h : ℂ) / k) ^ (n + 1)) k := by
  have hk0 : k ≠ 0 := by omega
  rw [n77_r10_Aeps, if_neg (by omega), mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [show ∀ A B C D : ℂ, n77_r11_P h k * (A * B * C * D) = A * B * C * (n77_r11_P h k * D) from
    fun _ _ _ _ ↦ by ring, n77_r11_PB h hk0, n77_r11_v]
  ring

/-! ### Soundness -/

lemma n77_r11_mem_x {k : ℕ} (hk : k ≠ 0) {x0 x1 : ℤ} (h : n77_r11_xok k x0 x1 = true) :
    Mem ((n77_r11_x k : ℝ) : ℂ) (realB x0 x1) := by
  simp only [n77_r11_xok, decide_eq_true_eq] at h
  obtain ⟨h0, h0', hlo, hhi⟩ := h
  have hS := S_pos
  have hx := n77_r11_x_pos k
  have hxk := n77_r11_x_pow k hk
  obtain ⟨g1, g2⟩ := goldenB_bounds
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
    rw [Real.inv_goldenRatio]; linarith [Real.goldenRatio_add_goldenConj]
  have hSk : (S : ℝ) ^ k = S ^ (k - 1) * S := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  apply mem_realB
  · by_contra hc
    push_neg at hc
    have h1 : ((x0 : ℝ) / S) ^ k ≤ Real.goldenRatio⁻¹ := by
      rw [div_pow, div_le_iff₀ (by positivity), hinv, hSk]
      have : ((x0 ^ k : ℤ) : ℝ) ≤ (((n77_r11_G0 - S) * S ^ (k - 1) : ℤ) : ℝ) := by
        exact_mod_cast hlo
      push_cast [n77_r11_G0] at this
      have e : (Real.goldenRatio - 1) * (S ^ (k - 1) * S) =
          (Real.goldenRatio * S - S) * S ^ (k - 1) := by ring
      rw [e]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := (div_le_iff₀ hS).1 g1
      push_cast at this ⊢; linarith
    have h2 : n77_r11_x k < (x0 : ℝ) / S := by rwa [lt_div_iff₀ hS]
    have := pow_lt_pow_left₀ h2 hx.le hk
    rw [hxk] at this; linarith
  · by_contra hc
    push_neg at hc
    have h1 : Real.goldenRatio⁻¹ ≤ ((x1 : ℝ) / S) ^ k := by
      rw [div_pow, le_div_iff₀ (by positivity), hinv, hSk]
      have : (((n77_r11_G0 + 1 - S) * S ^ (k - 1) : ℤ) : ℝ) ≤ ((x1 ^ k : ℤ) : ℝ) := by
        exact_mod_cast hhi
      push_cast [n77_r11_G0] at this
      have e : (Real.goldenRatio - 1) * (S ^ (k - 1) * S) =
          (Real.goldenRatio * S - S) * S ^ (k - 1) := by ring
      rw [e]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) this
      have := (le_div_iff₀ hS).1 g2
      push_cast at this ⊢
      linarith
    have h0'' : (0 : ℝ) ≤ x1 / S := by
      have : (0 : ℝ) ≤ x1 := by exact_mod_cast h0'
      positivity
    have h2 : (x1 : ℝ) / S < n77_r11_x k := by rwa [div_lt_iff₀ hS]
    have := pow_lt_pow_left₀ h2 h0'' hk
    rw [hxk] at this; linarith

lemma n77_r11_conj_zeta (k : ℕ) (h : ℤ) :
    (starRingEnd ℂ) (qOf ((h : ℂ) / k)) = (qOf ((h : ℂ) / k))⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n77_r11_norm_zeta]; simp

lemma n77_r11_mem_zeta {k h : ℕ} (hk : k ≠ 0) {zB : CBall}
    (he : expA (mulI (n77_r11_angB k h)) = some zB) : Mem (qOf ((h : ℂ) / k)) zB := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h1 : Mem (I * ((((2 * (h : ℤ) : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (π : ℂ)) / ((k : ℤ) : ℂ)))
      (mulI (n77_r11_angB k h)) :=
    mem_mulI (mem_divInt (mem_mul (mem_ofRat (2 * h) one_pos) mem_pi) hk')
  have h2 := mem_expA h1 he
  have e : qOf ((h : ℂ) / k) =
      cexp (I * ((((2 * (h : ℤ) : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (π : ℂ)) / ((k : ℤ) : ℂ))) := by
    rw [qOf]
    have : 2 * (π : ℂ) * I * ((h : ℂ) / k) =
        I * ((((2 * (h : ℤ) : ℤ) : ℂ) / ((1 : ℤ) : ℂ) * (π : ℂ)) / ((k : ℤ) : ℂ)) := by
      push_cast; ring
    rw [this]
  rw [e]; exact h2

/-- **Soundness of the certificate**: `n77_r11_check` proves `A_ε(h, k) ≠ 0` for `ε = ±1`. -/
lemma n77_r11_Aeps_ne {k h : ℕ} {x0 x1 : ℤ} (hk : Odd k) (hk3 : 3 ≤ k)
    (hx : n77_r11_xok k x0 x1 = true) (hc : n77_r11_check k h x0 x1 = true) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) : n77_r10_Aeps ε h k ≠ 0 := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨zB, he, hc1⟩ : ∃ zB, expA (mulI (n77_r11_angB k h)) = some zB ∧
      n77_r11_checkZ k zB x0 x1 = true := by
    unfold n77_r11_check at hc
    revert hc
    rcases expA (mulI (n77_r11_angB k h)) with _ | zB
    · intro hc; exact absurd hc Bool.false_ne_true
    · intro hc; exact ⟨zB, rfl, hc⟩
  have hc' := Bool.and_eq_true_iff.1 hc1
  have hz : Mem (qOf (((h : ℤ) : ℂ) / k)) zB := by
    have := n77_r11_mem_zeta hk0 he
    rwa [show ((h : ℂ)) = (((h : ℤ) : ℂ)) by push_cast; rfl] at this
  have hzb : Mem ((qOf (((h : ℤ) : ℂ) / k))⁻¹ * (qOf (((h : ℤ) : ℂ) / k))⁻¹)
      (mul (conjB zB) (conjB zB)) := by
    have := mem_conj hz
    rw [n77_r11_conj_zeta] at this
    exact mem_mul this this
  have hxm := n77_r11_mem_x hk0 hx
  have hfw := n77_r11_fw_mem hk (n77_r11_zeta_pow hk0 h) hz hzb (mem_mul hz hz) hxm
    (mem_mul hxm hxm) ((k + 1) / 2)
  have hP := n77_r11_P_ne (h : ℤ) hk0
  intro h0
  have hPA := n77_r11_PA ε (h : ℤ) hk3
  rw [h0, mul_zero] at hPA
  have hsub : Mem (1 - qOf (((h : ℤ) : ℂ) / k)) (n77_r11_sub1 zB) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg hz)
  rcases hε with rfl | rfl
  · have := absGe_spec (mem_mul hsub hfw.2.2.2.2) hc'.2
    rw [div_self S_pos.ne'] at this
    have e : (1 - qOf (((h : ℤ) : ℂ) / k)) * ∑ n ∈ range ((k + 1) / 2), (-1) ^ (n + 1) *
        n77_r11_v (qOf (((h : ℤ) : ℂ) / k)) (n77_r11_x k) n *
          n77_r11_I (qOf (((h : ℤ) : ℂ) / k)) (n77_r11_x k * n77_r11_x k)
            (n77_r11_x k * qOf (((h : ℤ) : ℂ) / k) ^ (n + 1)) k = 0 := hPA.symm
    rw [e, norm_zero] at this; linarith
  · have := absGe_spec (mem_mul hsub hfw.2.2.2.1) hc'.1
    rw [div_self S_pos.ne'] at this
    have e : (1 - qOf (((h : ℤ) : ℂ) / k)) * ∑ n ∈ range ((k + 1) / 2),
        n77_r11_v (qOf (((h : ℤ) : ℂ) / k)) (n77_r11_x k) n *
          n77_r11_I (qOf (((h : ℤ) : ℂ) / k)) (n77_r11_x k * n77_r11_x k)
            (n77_r11_x k * qOf (((h : ℤ) : ℂ) / k) ^ (n + 1)) k = 0 := by
      have e := hPA.symm
      simp only [neg_neg, one_pow, one_mul] at e
      exact e
    rw [e, norm_zero] at this; linarith

end

end MockTheta.N77
