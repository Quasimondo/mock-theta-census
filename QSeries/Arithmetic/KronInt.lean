module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Int.ModEq
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Kronecker substitution over `ℤ`: coefficients of a polynomial from its value at `2^B`

For `f ∈ ℤ[X]` whose coefficients below `L` satisfy `2|fᵢ| < 2^B`, the coefficients below `L` are
the balanced base-`2^B` digits of any `w ≡ f(2^B) mod 2^{BL}` (`coeff_eq_digit`); in particular
they vanish when `2^{BL} ∣ f(2^B)` (`coeff_eq_zero_of_dvd`). Only `f(2^B) mod 2^{BL}` enters,
which depends only on `f mod X^L`, so the kernel can check such identities with its big-number
arithmetic on numbers of `BL` bits.

The coefficient bounds come from the truncated `ℓ¹` norm `tl L f = Σ_{i<L} |fᵢ|`: it is
subadditive, submultiplicative (`tl_mul`), not increased by `X^m·` (`tl_X_pow_mul`), and
`tl L [n; k]_X ≤ C(n, k)` for the Gaussian binomial coefficients (`tl_qChoose`).
-/

@[expose] public section

open Polynomial Finset

namespace QSeries.KronInt

/-! ### Balanced digits -/

/-- The balanced residue of `w` modulo `2^B`, in `[−2^{B−1}, 2^{B−1})`. -/
def bal (B : ℕ) (w : ℤ) : ℤ :=
  if 2 * (w % 2 ^ B) < 2 ^ B then w % 2 ^ B else w % 2 ^ B - 2 ^ B

/-- The `i`-th balanced base-`2^B` digit of `w`. -/
def digit (B : ℕ) : ℕ → ℤ → ℤ
  | 0, w => bal B w
  | i + 1, w => digit B i ((w - bal B w) / 2 ^ B)

lemma bal_modEq (B : ℕ) (w : ℤ) : bal B w ≡ w [ZMOD 2 ^ B] := by
  unfold bal
  split_ifs
  · exact Int.emod_emod_of_dvd w dvd_rfl
  · rw [Int.ModEq, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd w dvd_rfl,
      Int.emod_emod_of_dvd w dvd_rfl]

lemma bal_bounds (B : ℕ) (w : ℤ) : -(2 ^ B) ≤ 2 * bal B w ∧ 2 * bal B w < 2 ^ B := by
  have hp : (0 : ℤ) < 2 ^ B := by positivity
  have h0 := Int.emod_nonneg w hp.ne'
  have h1 := Int.emod_lt_of_pos w hp
  unfold bal
  split_ifs with h <;> constructor <;> omega

lemma dvd_sub_bal (B : ℕ) (w : ℤ) : (2 : ℤ) ^ B ∣ w - bal B w :=
  (Int.ModEq.dvd (bal_modEq B w))

@[simp] lemma bal_zero (B : ℕ) : bal B 0 = 0 := by simp [bal]

@[simp] lemma digit_zero_right (B i : ℕ) : digit B i 0 = 0 := by
  induction i with
  | zero => simp [digit]
  | succ i ih => simp [digit, ih]

/-- Two balanced residues that are congruent modulo `2^B` are equal. -/
lemma eq_of_modEq_of_bounds {B : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD 2 ^ B])
    (ha : -(2 ^ B) ≤ 2 * a ∧ 2 * a < 2 ^ B) (hb : -(2 ^ B) < 2 * b ∧ 2 * b < 2 ^ B) : a = b := by
  have hd : (2 : ℤ) ^ B ∣ a - b := Int.ModEq.dvd h.symm
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

/-- **Decoding.** If the coefficients of `f` below `L` satisfy `2|fᵢ| < 2^B` and
`f(2^B) ≡ w mod 2^{BL}`, then `fᵢ` is the `i`-th balanced digit of `w` for `i < L`. -/
theorem coeff_eq_digit {B : ℕ} : ∀ (L : ℕ) (f : ℤ[X]) (w : ℤ),
    (∀ i < L, 2 * |f.coeff i| < 2 ^ B) → f.eval (2 ^ B) ≡ w [ZMOD 2 ^ (B * L)] →
    ∀ i < L, f.coeff i = digit B i w := by
  intro L
  induction L with
  | zero => intro f w _ _ i hi; omega
  | succ L ih =>
    intro f w hb hw i hi
    have hsplit : f.eval (2 ^ B) = f.coeff 0 + 2 ^ B * (divX f).eval (2 ^ B) := by
      conv_lhs => rw [← divX_mul_X_add f]
      simp; ring
    have hpow : (2 : ℤ) ^ (B * (L + 1)) = 2 ^ B * 2 ^ (B * L) := by
      rw [← pow_add]; ring_nf
    have hw0 : f.coeff 0 ≡ w [ZMOD 2 ^ B] := by
      have h1 : f.eval (2 ^ B) ≡ w [ZMOD 2 ^ B] :=
        Int.ModEq.of_mul_right _ (hpow ▸ hw)
      have h2 : f.eval (2 ^ B) ≡ f.coeff 0 [ZMOD 2 ^ B] := by
        rw [hsplit]
        exact (Int.modEq_iff_dvd.2 ⟨-(divX f).eval (2 ^ B), by ring⟩)
      exact h2.symm.trans h1
    have hc0 : f.coeff 0 = bal B w := by
      have hb0 := hb 0 (by omega)
      have habs := abs_lt.1 (show |2 * f.coeff 0| < 2 ^ B by rw [abs_mul]; simpa using hb0)
      refine (eq_of_modEq_of_bounds ((bal_modEq B w).trans hw0.symm) (bal_bounds B w)
        ⟨by linarith, by linarith⟩).symm
    rcases i with _ | i
    · simpa [digit] using hc0
    · rw [digit]
      have hdx : ∀ j, (divX f).coeff j = f.coeff (j + 1) := fun j ↦ coeff_divX
      rw [← hdx]
      refine ih (divX f) _ (fun j hj ↦ by rw [hdx]; exact hb _ (by omega)) ?_ i (by omega)
      obtain ⟨c, hc⟩ := dvd_sub_bal B w
      have hq : (w - bal B w) / 2 ^ B = c := by
        rw [hc]; exact Int.mul_ediv_cancel_left c (by positivity)
      rw [hq]
      have hp : (0 : ℤ) < 2 ^ B := by positivity
      have key : 2 ^ B * (divX f).eval (2 ^ B) ≡ 2 ^ B * c [ZMOD 2 ^ B * 2 ^ (B * L)] := by
        have : 2 ^ B * c = w - f.coeff 0 := by rw [← hc, hc0]
        rw [this, ← hpow]
        have h3 : 2 ^ B * (divX f).eval (2 ^ B) = f.eval (2 ^ B) - f.coeff 0 := by
          rw [hsplit]; ring
        rw [h3]
        exact Int.ModEq.sub_right _ hw
      exact Int.ModEq.mul_left_cancel' hp.ne' key

/-- If the coefficients below `L` satisfy `2|fᵢ| < 2^B` and `2^{BL} ∣ f(2^B)`, they vanish. -/
theorem coeff_eq_zero_of_dvd {B L : ℕ} {f : ℤ[X]} (hb : ∀ i < L, 2 * |f.coeff i| < 2 ^ B)
    (hd : (2 : ℤ) ^ (B * L) ∣ f.eval (2 ^ B)) : ∀ i < L, f.coeff i = 0 := by
  intro i hi
  rw [coeff_eq_digit L f 0 hb (Int.modEq_zero_iff_dvd.2 hd) i hi, digit_zero_right]

/-! ### The truncated `ℓ¹` norm -/

/-- `tl L f = Σ_{i<L} |fᵢ|`. -/
noncomputable def tl (L : ℕ) (f : ℤ[X]) : ℕ := ∑ i ∈ range L, (f.coeff i).natAbs

lemma abs_coeff_le_tl {L i : ℕ} (f : ℤ[X]) (hi : i < L) : |f.coeff i| ≤ (tl L f : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast single_le_sum (f := fun j ↦ (f.coeff j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (mem_range.2 hi)

lemma tl_add (L : ℕ) (f g : ℤ[X]) : tl L (f + g) ≤ tl L f + tl L g := by
  rw [tl, tl, tl, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by rw [coeff_add]; exact Int.natAbs_add_le _ _

@[simp] lemma tl_neg (L : ℕ) (f : ℤ[X]) : tl L (-f) = tl L f := by simp [tl]

lemma tl_sub (L : ℕ) (f g : ℤ[X]) : tl L (f - g) ≤ tl L f + tl L g := by
  rw [sub_eq_add_neg]; exact (tl_add L f (-g)).trans (by rw [tl_neg])

@[simp] lemma tl_zero (L : ℕ) : tl L 0 = 0 := by simp [tl]

lemma tl_mono {L L' : ℕ} (h : L ≤ L') (f : ℤ[X]) : tl L f ≤ tl L' f :=
  sum_le_sum_of_subset (range_subset_range.2 h)

lemma tl_X_mul (L : ℕ) (f : ℤ[X]) : tl L (X * f) ≤ tl L f := by
  rcases L with _ | L
  · simp [tl]
  rw [tl, sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero, Int.natAbs_zero, add_zero]
  exact tl_mono (by omega) f

lemma tl_X_pow_mul (L m : ℕ) (f : ℤ[X]) : tl L (X ^ m * f) ≤ tl L f := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc]; exact (tl_X_mul L _).trans ih

lemma tl_X_pow_mul_eq_zero {L m : ℕ} (h : L ≤ m) (f : ℤ[X]) : tl L (X ^ m * f) = 0 := by
  rw [tl]
  refine sum_eq_zero fun i hi ↦ ?_
  simp only [mem_range] at hi
  simp [coeff_X_pow_mul', show ¬ m ≤ i by omega]

lemma tl_C_mul (L : ℕ) (a : ℤ) (f : ℤ[X]) : tl L (C a * f) = a.natAbs * tl L f := by
  simp [tl, mul_sum, Int.natAbs_mul]

lemma tl_sum {ι : Type*} (L : ℕ) (s : Finset ι) (F : ι → ℤ[X]) :
    tl L (∑ i ∈ s, F i) ≤ ∑ i ∈ s, tl L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (tl_add L _ _).trans (by omega)

lemma tl_one (L : ℕ) : tl L 1 ≤ 1 := by
  rcases L with _ | L
  · simp [tl]
  rw [tl, sum_range_succ']
  simp [coeff_one]

lemma tl_X_pow (L m : ℕ) : tl L (X ^ m) ≤ 1 := by
  simpa using (tl_X_pow_mul L m 1).trans (tl_one L)

lemma tl_mul (L : ℕ) (f g : ℤ[X]) : tl L (f * g) ≤ tl L f * tl L g := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, sum_mul]
  refine (tl_sum L _ _).trans ?_
  have : ∀ i ∈ range (f.natDegree + 1), tl L (C (f.coeff i) * X ^ i * g) ≤
      (if i < L then (f.coeff i).natAbs else 0) * tl L g := fun i _ ↦ by
    rw [mul_assoc, tl_C_mul]
    split_ifs with h
    · exact Nat.mul_le_mul_left _ (tl_X_pow_mul L i g)
    · rw [tl_X_pow_mul_eq_zero (by omega), mul_zero, zero_mul]
  refine (sum_le_sum this).trans ?_
  rw [← sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [sum_ite, sum_const_zero, add_zero, tl]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
  simp only [mem_filter, mem_range] at hi ⊢
  exact hi.2

/-- `tl L [n; k]_X ≤ C(n, k)`. -/
lemma tl_qChoose (L : ℕ) : ∀ n k : ℕ, tl L (qChoose (X : ℤ[X]) n k) ≤ n.choose k
  | _, 0 => by simpa [qChoose] using tl_one L
  | 0, _ + 1 => by simp [qChoose]
  | n + 1, k + 1 => by
    rw [qChoose_succ_succ, Nat.choose_succ_succ]
    exact (tl_add L _ _).trans (Nat.add_le_add (tl_qChoose L n k)
      ((tl_X_pow_mul L _ _).trans (tl_qChoose L n (k + 1))))

end QSeries.KronInt
