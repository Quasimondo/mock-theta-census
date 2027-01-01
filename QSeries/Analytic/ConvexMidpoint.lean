module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# The midpoint rule for convex functions, with the trapezoid correction

Let `F′ = g` and `g′` monotone (so `g` is convex). On `[m − s, m + s]`:

* `2s·g(m) ≤ F(m + s) − F(m − s)` (midpoint rule underestimates, `convex_midpoint_le`);
* `F(m + s) − F(m − s) ≤ s·(g(m − s) + g(m + s))` (trapezoid overestimates,
  `convex_le_trapezoid`);
* `s·(g(m − s) + g(m + s)) ≤ 2s·g(m) + s²·(g′(m + s) − g′(m − s))` (tangent lines at the ends);

and summed over consecutive intervals of length `2s` (`convex_midpoint_sum_bounds`):
`2s·Σ_{k<N} g(c + (2k+1)s) ≤ F(c + 2Ns) − F(c) ≤ 2s·Σ_{k<N} g(c + (2k+1)s) +
s²·(g′(c + 2Ns) − g′(c))`.

All derivatives are global (`HasDerivAt` at every real point); the proofs use the mean value
theorem only.

Source: `MockTheta/N55CP42.lean` (v74 Lemma P42).
-/

@[expose] public section

namespace QSeries.Analytic

/-- A function with nonnegative derivative on `[a, b]` increases there (mean value theorem). -/
lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  obtain ⟨c, hc, hcf⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hf x (Set.Ioo_subset_Icc_self hx))
  have := h0 c (Set.Ioo_subset_Icc_self hc)
  rw [hcf] at this
  have hba : 0 < b - a := by linarith
  have := (div_nonneg_iff.1 this)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- A function continuous on `[a, b]` with nonnegative derivative on `(a, b)` increases there. -/
lemma le_of_hasDerivAt_nonneg_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  obtain ⟨c, hc', hcf⟩ := exists_hasDerivAt_eq_slope f f' h hc hf
  have := h0 c hc'
  rw [hcf] at this
  have := (div_nonneg_iff.1 this)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

/-- The strict version: positive derivative on `(a, b)`, `a < b`. -/
lemma lt_of_hasDerivAt_pos_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Set.Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨c, hc', hcf⟩ := exists_hasDerivAt_eq_slope f f' hab hc hf
  have := h0 c hc'
  rw [hcf] at this
  have := (div_pos_iff.1 this)
  rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
  · linarith
  · linarith

variable {F g g' : ℝ → ℝ}

/-- Convexity at the midpoint: `2g(m) ≤ g(m − s) + g(m + s)` if `g′` is monotone. -/
lemma convex_two_mul_le (hg : ∀ t, HasDerivAt g (g' t) t) (hmono : Monotone g') (m : ℝ)
    {s : ℝ} (hs : 0 ≤ s) : 2 * g m ≤ g (m - s) + g (m + s) := by
  have := le_of_hasDerivAt_nonneg (f := fun r ↦ g (m - r) + g (m + r))
    (f' := fun r ↦ -g' (m - r) + g' (m + r)) hs
    (fun r _ ↦ by
      have h1 := HasDerivAt.comp r (hg (m - r)) ((hasDerivAt_id r).const_sub m)
      have h2 := HasDerivAt.comp r (hg (m + r)) ((hasDerivAt_id r).const_add m)
      exact (h1.add h2).congr_deriv (by ring))
    (fun r hr ↦ by have := hmono (show m - r ≤ m + r by linarith [hr.1]); linarith)
  simp only [sub_zero, add_zero] at this
  linarith

/-- **The midpoint rule underestimates the integral of a convex function.** -/
theorem convex_midpoint_le (hF : ∀ t, HasDerivAt F (g t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hmono : Monotone g') (m : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    2 * s * g m ≤ F (m + s) - F (m - s) := by
  have := le_of_hasDerivAt_nonneg (f := fun r ↦ F (m + r) - F (m - r) - 2 * r * g m)
    (f' := fun r ↦ g (m - r) + g (m + r) - 2 * g m) hs
    (fun r _ ↦ by
      have h1 := HasDerivAt.comp r (hF (m + r)) ((hasDerivAt_id r).const_add m)
      have h2 := HasDerivAt.comp r (hF (m - r)) ((hasDerivAt_id r).const_sub m)
      have h3 := ((hasDerivAt_id r).const_mul 2).mul_const (g m)
      exact ((h1.sub h2).sub h3).congr_deriv (by simp; ring))
    (fun r hr ↦ by linarith [convex_two_mul_le hg hmono m hr.1])
  simp only [add_zero, sub_zero, mul_zero, zero_mul, sub_self] at this
  linarith

/-- **The trapezoid rule overestimates the integral of a convex function.** -/
theorem convex_le_trapezoid (hF : ∀ t, HasDerivAt F (g t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hmono : Monotone g') (m : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    F (m + s) - F (m - s) ≤ s * (g (m - s) + g (m + s)) := by
  have := le_of_hasDerivAt_nonneg
    (f := fun r ↦ r * (g (m - r) + g (m + r)) - (F (m + r) - F (m - r)))
    (f' := fun r ↦ r * (g' (m + r) - g' (m - r))) hs
    (fun r _ ↦ by
      have h1 := HasDerivAt.comp r (hF (m + r)) ((hasDerivAt_id r).const_add m)
      have h2 := HasDerivAt.comp r (hF (m - r)) ((hasDerivAt_id r).const_sub m)
      have h3 := HasDerivAt.comp r (hg (m - r)) ((hasDerivAt_id r).const_sub m)
      have h4 := HasDerivAt.comp r (hg (m + r)) ((hasDerivAt_id r).const_add m)
      exact (((hasDerivAt_id r).mul (h3.add h4)).sub (h1.sub h2)).congr_deriv
        (by simp; ring))
    (fun r hr ↦ mul_nonneg hr.1 (sub_nonneg.2 (hmono (by linarith [hr.1]))))
  simp only [zero_mul, add_zero, sub_zero, sub_self] at this
  linarith

/-- The tangent lines at the two ends: `g(m ± s) ≤ g(m) ± s·g′(m ± s)`, summed. -/
lemma convex_ends_le (hg : ∀ t, HasDerivAt g (g' t) t) (hmono : Monotone g') (m : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    s * (g (m - s) + g (m + s)) ≤ 2 * s * g m + s ^ 2 * (g' (m + s) - g' (m - s)) := by
  have hR := le_of_hasDerivAt_nonneg (f := fun r ↦ g m + r * g' (m + s) - g (m + r))
    (f' := fun r ↦ g' (m + s) - g' (m + r)) hs
    (fun r _ ↦ by
      have h := HasDerivAt.comp r (hg (m + r)) ((hasDerivAt_id r).const_add m)
      exact (((hasDerivAt_id r).mul_const (g' (m + s))).const_add (g m) |>.sub h).congr_deriv
        (by simp))
    (fun r hr ↦ sub_nonneg.2 (hmono (by linarith [hr.2])))
  have hL := le_of_hasDerivAt_nonneg (f := fun r ↦ g m - r * g' (m - s) - g (m - r))
    (f' := fun r ↦ g' (m - r) - g' (m - s)) hs
    (fun r _ ↦ by
      have h := HasDerivAt.comp r (hg (m - r)) ((hasDerivAt_id r).const_sub m)
      exact (((hasDerivAt_id r).mul_const (g' (m - s))).const_sub (g m) |>.sub h).congr_deriv
        (by simp; ring))
    (fun r hr ↦ sub_nonneg.2 (hmono (by linarith [hr.2])))
  simp only [zero_mul, add_zero, sub_zero, sub_self] at hR hL
  nlinarith

/-- **Midpoint sums of a convex function against its integral**, over `N` consecutive intervals
of length `2s` starting at `c`. -/
theorem convex_midpoint_sum_bounds (hF : ∀ t, HasDerivAt F (g t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hmono : Monotone g') (c : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ) :
    2 * s * ∑ k ∈ Finset.range N, g (c + (2 * k + 1) * s) ≤ F (c + 2 * N * s) - F c ∧
      F (c + 2 * N * s) - F c ≤ 2 * s * ∑ k ∈ Finset.range N, g (c + (2 * k + 1) * s) +
        s ^ 2 * (g' (c + 2 * N * s) - g' c) := by
  have hpt : ∀ k : ℕ, c + (2 * k + 1) * s + s = c + 2 * ((k + 1 : ℕ) : ℝ) * s ∧
      c + (2 * k + 1) * s - s = c + 2 * (k : ℝ) * s := fun k ↦ by
    constructor <;> push_cast <;> ring
  have htel : ∀ f : ℝ → ℝ, f (c + 2 * N * s) - f c =
      ∑ k ∈ Finset.range N, (f (c + 2 * ((k + 1 : ℕ) : ℝ) * s) - f (c + 2 * (k : ℝ) * s)) := by
    intro f
    rw [Finset.sum_range_sub (fun k : ℕ ↦ f (c + 2 * (k : ℝ) * s))]
    simp
  rw [htel F, htel g']
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    have := convex_midpoint_le hF hg hmono (c + (2 * k + 1) * s) hs
    rwa [(hpt k).1, (hpt k).2] at this
  · refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := convex_le_trapezoid hF hg hmono (c + (2 * k + 1) * s) hs
    have h2 := convex_ends_le hg hmono (c + (2 * k + 1) * s) hs
    rw [(hpt k).1, (hpt k).2] at h1 h2
    linarith

end QSeries.Analytic
