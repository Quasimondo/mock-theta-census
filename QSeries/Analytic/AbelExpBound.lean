module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic

/-!
# Abel summation against `e^{−f(j)t}` with bounded partial sums

* `norm_cexp_neg_sub_le`: for real `a ≤ b` and `Re t > 0`,
  `‖e^{−at} − e^{−bt}‖ ≤ (‖t‖/Re t)(e^{−a Re t} − e^{−b Re t})`;
* `norm_tsum_mul_cexp_le`: if `‖Σ_{j<N} χ(j)‖ ≤ B` for all `N` and `f` is nondecreasing with
  `f(0) ≥ 0`, then `‖Σ_j χ(j)e^{−f(j)t}‖ ≤ B‖t‖/Re t` (`Re t > 0`, the series summable);
* `norm_sum_range_le_of_antiperiodic`: `χ(j + m) = −χ(j)`, `‖χ‖ ≤ 1` give
  `‖Σ_{j<N} χ(j)‖ ≤ 2m`.

So a series `Σ_j χ(j)e^{−f(j)t}` with an antiperiodic coefficient is bounded in every sector
`κ‖t‖ ≤ Re t`, uniformly as `t → 0`.
-/

@[expose] public section

open Complex Finset intervalIntegral

noncomputable section

namespace QSeries.Analytic

/-- `∫_a^b e^{−rx} dx = (e^{−ra} − e^{−rb})/r`. -/
lemma integral_exp_neg_mul {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (-(r * x)) = (Real.exp (-(r * a)) - Real.exp (-(r * b))) / r := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ -Real.exp (-(r * y)) / r) (Real.exp (-(r * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(r * y)) (-(r * 1)) x :=
      ((hasDerivAt_id x).const_mul r).neg
    have h2 := ((Real.hasDerivAt_exp _).comp x h1).neg.div_const r
    convert h2 using 1
    · funext y; simp [Function.comp]
    · field_simp
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x ↦
    Real.exp (-(r * x))).intervalIntegrable _ _)]
  ring

/-- `‖e^{−at} − e^{−bt}‖ ≤ (‖t‖/Re t)(e^{−a Re t} − e^{−b Re t})` for `a ≤ b`, `Re t > 0`. -/
theorem norm_cexp_neg_sub_le {a b : ℝ} (hab : a ≤ b) {t : ℂ} (ht : 0 < t.re) :
    ‖cexp (-(a * t)) - cexp (-(b * t))‖ ≤
      ‖t‖ / t.re * (Real.exp (-(t.re * a)) - Real.exp (-(t.re * b))) := by
  have ht0 : -t ≠ 0 := neg_ne_zero.2 fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have hI := integral_exp_mul_complex (a := a) (b := b) ht0
  have he : cexp (-(a * t)) - cexp (-(b * t)) = t * ∫ x in a..b, cexp (-t * x) := by
    have ht1 : t ≠ 0 := fun h ↦ ht0 (by rw [h, neg_zero])
    rw [hI]; field_simp; ring_nf
  rw [he, norm_mul]
  have hb : ‖∫ x in a..b, cexp (-t * x)‖ ≤ ∫ x in a..b, Real.exp (-(t.re * x)) := by
    refine norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun x _ ↦ ?_)
      ((by fun_prop : Continuous fun x ↦ Real.exp (-(t.re * x))).intervalIntegrable _ _)
    rw [Complex.norm_exp]; simp
  rw [integral_exp_neg_mul ht.ne'] at hb
  calc ‖t‖ * ‖∫ x in a..b, cexp (-t * x)‖ ≤
      ‖t‖ * ((Real.exp (-(t.re * a)) - Real.exp (-(t.re * b))) / t.re) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

/-- **Abel summation bound**: `‖Σ_j χ(j)e^{−f(j)t}‖ ≤ B‖t‖/Re t`. -/
theorem norm_tsum_mul_cexp_le {χ : ℕ → ℂ} {B : ℝ} (hχ : ∀ N, ‖∑ j ∈ range N, χ j‖ ≤ B)
    {f : ℕ → ℝ} (hf : Monotone f) (hf0 : 0 ≤ f 0) {t : ℂ} (ht : 0 < t.re)
    (hs : Summable fun j ↦ χ j * cexp (-(f j * t))) :
    ‖∑' j, χ j * cexp (-(f j * t))‖ ≤ B * (‖t‖ / t.re) := by
  have hB : 0 ≤ B := by simpa using hχ 0
  set ρ := ‖t‖ / t.re
  have hρ : 1 ≤ ρ := by
    rw [le_div_iff₀ ht, one_mul]; exact (Complex.re_le_norm t)
  set w : ℕ → ℂ := fun j ↦ cexp (-(f j * t))
  set e : ℕ → ℝ := fun j ↦ Real.exp (-(t.re * f j))
  have hw : ∀ j, ‖w j‖ = e j := fun j ↦ by
    simp only [w, e, Complex.norm_exp, neg_re, Complex.re_ofReal_mul]; ring_nf
  have hdiff : ∀ j, ‖w (j + 1) - w j‖ ≤ ρ * (e j - e (j + 1)) := fun j ↦ by
    rw [norm_sub_rev]; exact norm_cexp_neg_sub_le (hf (Nat.le_succ j)) ht
  have he0 : e 0 ≤ 1 := by
    simp only [e, Real.exp_le_one_iff]; nlinarith
  have hpart : ∀ n, ‖∑ j ∈ range n, χ j * w j‖ ≤ B * ρ := by
    intro n
    have hp := sum_range_by_parts' (f := χ) (g := w) n
    simp only [smul_eq_mul] at hp
    rw [hp]
    calc ‖(∑ i ∈ range n, χ i) * w (n - 1) - ∑ i ∈ range (n - 1),
          (∑ j ∈ range (i + 1), χ j) * (w (i + 1) - w i)‖
        ≤ B * e (n - 1) + ∑ i ∈ range (n - 1), B * (ρ * (e i - e (i + 1))) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, hw]; exact mul_le_mul_of_nonneg_right (hχ n) (Real.exp_pos _).le
          · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
            rw [norm_mul]
            exact mul_le_mul (hχ _) (hdiff i) (norm_nonneg _) hB
      _ = B * e (n - 1) + B * ρ * (e 0 - e (n - 1)) := by
          rw [← mul_sum, ← mul_sum, sum_range_sub' e]; ring
      _ ≤ B * ρ := by
          have h1 : 0 ≤ e (n - 1) := (Real.exp_pos _).le
          nlinarith [mul_nonneg hB (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg hB
            (zero_le_one.trans hρ)) (sub_nonneg.2 he0)]
  exact le_of_tendsto' (hs.hasSum.tendsto_sum_nat.norm) hpart

/-- Antiperiodic bounded coefficients have bounded partial sums. -/
theorem norm_sum_range_le_of_antiperiodic {χ : ℕ → ℂ} {m : ℕ} (hχ : ∀ j, χ (j + m) = -χ j)
    (h1 : ∀ j, ‖χ j‖ ≤ 1) (N : ℕ) : ‖∑ j ∈ range N, χ j‖ ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : ∀ j, χ j = 0 := fun j ↦ by
      have := hχ j
      rw [add_zero, eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at this
      exact this.resolve_left two_ne_zero
    simp [h0]
  have hper : ∀ n, ∑ j ∈ range (n + 2 * m), χ j = ∑ j ∈ range n, χ j := by
    intro n
    rw [show n + 2 * m = (n + m) + m by ring, sum_range_add, sum_range_add, add_assoc]
    have : ∑ x ∈ range m, χ (n + m + x) = -∑ x ∈ range m, χ (n + x) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun j _ ↦ ?_
      rw [show n + m + j = n + j + m by ring, hχ]
    rw [this]; ring
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < 2 * m
    · refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun j _ ↦ h1 j).trans ?_
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hN.le
    · push Not at hN
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 * m := ⟨N - 2 * m, by omega⟩
      rw [hper]
      exact ih n (by omega)

end QSeries.Analytic
