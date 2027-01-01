module

public import QSeries.ClassNumber.Hurwitz
public import QSeries.ClassNumber.BetaErfc
import Mathlib.Tactic

/-!
# Zagier's completed class number series `Ĥ` as a function on the upper half-plane

Scope: the definition and convergence of Zagier's weight-`3/2` series

  `Ĥ(τ) = Σ_{n≥0} H(n)qⁿ + (1/(16π√v)) Σ_{x∈ℤ} β(4πx²v) q^{−x²}`

(`zagierHat`, `zagierHol`, `zagierNonHol`; `H = hurwitzH`, `β = betaZ`), and the identification of
its non-holomorphic part with the unary series `U₂` of `QSeries.IndefTwo.Factor` for `N = 2`; its
modularity (Zagier's theorem) is not proved here.

* `abs_hurwitzH_le`: `|H(n)| ≤ 27n³ + 1` (counting the reduced forms in their box);
* `summable_norm_zagierHol`, `summable_norm_zagierNonHol`: absolute convergence for `v > 0`;
* `zagierNonHol_eq_unaryU2`: `(1/(16π√v)) Σ_x β(4πx²v)q^{−x²} = U₂(0, 0; τ)/8` for `N = 2`, i.e.
  the non-holomorphic part of `Ĥ` is `1/8` of the completion of `Σ_x −2|x| q^{−x²}`
  (`QSeries.ClassNumber.phiU_two_eq_betaZ`); `zagierHat_eq`.

A generic regrouping tool for `q`-expansions: `hasSum_fiber_finset` (a summable family regrouped
along `g : ι → ℕ` into finite fibres `T D`).
-/

@[expose] public section

noncomputable section

open Complex Real Finset

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-! ## A polynomial bound for `H(n)` -/

lemma formWeight_le_one (f : Form) : formWeight f ≤ 1 := by
  unfold formWeight; split_ifs <;> norm_num

lemma card_red_le (n : ℕ) : ((red n).card : ℚ) ≤ n * (2 * n + 1) * n := by
  have h := card_filter_le ((Icc (1 : ℤ) (n : ℤ)) ×ˢ (Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
    (Icc (1 : ℤ) (n : ℤ))) fun f ↦ f.2.1 ^ 2 + n = 4 * f.1 * f.2.2 ∧ |f.2.1| ≤ f.1 ∧
      f.1 ≤ f.2.2 ∧ ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)
  rw [card_product, card_product, Int.card_Icc, Int.card_Icc] at h
  have e1 : ((n : ℤ) + 1 - 1).toNat = n := by simp
  have e2 : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [e1, e2] at h
  have : (red n).card ≤ n * ((2 * n + 1) * n) := h
  calc ((red n).card : ℚ) ≤ ((n * ((2 * n + 1) * n) : ℕ) : ℚ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

/-- **A polynomial bound for the Hurwitz class number**: `|H(n)| ≤ 27n³ + 1`. -/
theorem abs_hurwitzH_le (n : ℕ) : |hurwitzH n| ≤ 27 * n ^ 3 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hurwitzH_zero]; norm_num [abs_div]
  rw [abs_of_nonneg (hurwitzH_nonneg hn), hurwitzH_of_pos hn]
  have h1 : ∑ f ∈ red n, formWeight f ≤ (red n).card := by
    simpa using sum_le_sum fun f (_ : f ∈ red n) ↦ formWeight_le_one f
  have h2 := card_red_le n
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

/-! ## The series -/

/-- The holomorphic part `Σ_{n≥0} H(n)qⁿ`. -/
def zagierHol (τ : ℂ) : ℂ := ∑' n : ℕ, (hurwitzH n : ℂ) * cexp (2 * π * I * τ * n)

/-- The summand `β(4πx²v)/(16π√v)·q^{−x²}` of the non-holomorphic part. -/
def zagierNonHolTerm (τ : ℂ) (x : ℤ) : ℂ :=
  ((betaZ (4 * π * (x : ℝ) ^ 2 * τ.im) / (16 * π * √τ.im) : ℝ) : ℂ) *
    cexp (-(2 * π * I * τ * (x : ℂ) ^ 2))

/-- The non-holomorphic part `(1/(16π√v)) Σ_{x∈ℤ} β(4πx²v) q^{−x²}`. -/
def zagierNonHol (τ : ℂ) : ℂ := ∑' x : ℤ, zagierNonHolTerm τ x

/-- **Zagier's completed class number series** `Ĥ(τ)`. -/
def zagierHat (τ : ℂ) : ℂ := zagierHol τ + zagierNonHol τ

lemma norm_cexp_nat (τ : ℂ) (n : ℕ) :
    ‖cexp (2 * π * I * τ * n)‖ = rexp (-2 * π * τ.im) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1; simp; ring

/-- **Absolute convergence of `Σ H(n)qⁿ`** for `v > 0`. -/
theorem summable_norm_zagierHol {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun n : ℕ ↦ ‖(hurwitzH n : ℂ) * cexp (2 * π * I * τ * n)‖ := by
  set r := rexp (-2 * π * τ.im)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact Real.exp_lt_one_iff.2 (by nlinarith [pi_pos])
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).mul_left 27).add
      (summable_geometric_of_lt_one hr0 (by simpa [Real.norm_of_nonneg hr0] using hr)))
  rw [norm_mul, norm_cexp_nat, norm_ratCast]
  have h := abs_hurwitzH_le n
  have h' : |(hurwitzH n : ℝ)| ≤ 27 * n ^ 3 + 1 := by exact_mod_cast h
  have hp : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

/-- The summand of the non-holomorphic part is `1/8` of the summand of `U₂(0, 0; τ)` for
`N = 2`. -/
lemma zagierNonHolTerm_eq {τ : ℂ} (hτ : 0 < τ.im) (x : ℤ) :
    zagierNonHolTerm τ x = (QSeries.IndefTwo.phiU 2 τ.im (0 + x) : ℂ) *
      QSeries.IndefTwo.qeD 2 0 0 τ x / 8 := by
  rw [zagierNonHolTerm, QSeries.IndefTwo.qeD, zero_add, phiU_two_eq_betaZ hτ]
  have e : cexp (2 * π * I * ((-(2 * (x : ℝ) * 0)) : ℝ)) = 1 := by simp
  rw [e, mul_one]
  push_cast
  ring_nf

/-- **The non-holomorphic part of `Ĥ` is `U₂/8`**: `(1/(16π√v)) Σ_x β(4πx²v)q^{−x²} =
U₂(0, 0; τ)/8` with `U₂` of `QSeries.IndefTwo.Factor` for `N = 2` (the completion of
`Σ_x −2|x|q^{−x²}`). -/
theorem zagierNonHol_eq_unaryU2 {τ : ℂ} (hτ : 0 < τ.im) :
    zagierNonHol τ = QSeries.IndefTwo.unaryU2 2 0 0 τ / 8 := by
  rw [zagierNonHol, QSeries.IndefTwo.unaryU2, ← tsum_div_const]
  exact tsum_congr fun x ↦ zagierNonHolTerm_eq hτ x

/-- Absolute convergence of the non-holomorphic part. -/
theorem summable_norm_zagierNonHol {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun x : ℤ ↦ ‖zagierNonHolTerm τ x‖ := by
  refine ((QSeries.IndefTwo.summable_norm_unaryU2 two_pos 0 0 τ hτ).div_const 8).congr
    fun x ↦ ?_
  rw [zagierNonHolTerm_eq hτ, norm_div]
  simp

/-- `Ĥ = Σ H(n)qⁿ + U₂(0, 0; τ)/8`. -/
theorem zagierHat_eq {τ : ℂ} (hτ : 0 < τ.im) :
    zagierHat τ = zagierHol τ + QSeries.IndefTwo.unaryU2 2 0 0 τ / 8 := by
  rw [zagierHat, zagierNonHol_eq_unaryU2 hτ]

/-! ## Regrouping a series into finite fibres -/

/-- **Regrouping along finite fibres**: if `Σ f = s` and `g : ι → ℕ` has the property that every
`i` with `f i ≠ 0` lies in `T (g i)`, while `g = D` on `T D`, then `Σ_D Σ_{i∈T D} f i = s`. -/
theorem hasSum_fiber_finset {ι : Type*} {f : ι → ℂ} {s : ℂ} (hf : HasSum f s) (g : ι → ℕ)
    (T : ℕ → Finset ι) (hT : ∀ i, f i ≠ 0 → i ∈ T (g i)) (hg : ∀ D, ∀ i ∈ T D, g i = D) :
    HasSum (fun D ↦ ∑ i ∈ T D, f i) s := by
  convert hf.tsum_fiberwise g using 1
  funext D
  rw [_root_.tsum_subtype, tsum_eq_sum (s := T D)]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [Set.indicator_of_mem (by simpa using hg D i hi)]
  · intro i hi
    by_cases h : i ∈ g ⁻¹' {D}
    · rw [Set.indicator_of_mem h]
      by_contra hne
      have := hT i hne
      rw [show g i = D by simpa using h] at this
      exact hi this
    · rw [Set.indicator_of_notMem h]

end QSeries.ClassNumber
