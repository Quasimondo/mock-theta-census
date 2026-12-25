module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic

/-!
# Taylor bounds for real functions from a global bound on the `n`-th derivative

If `F 0, F 1, …, F n : ℝ → ℝ` are successive derivatives (`(F k)′ = F (k + 1)` everywhere for
`k < n`) and `|F n| ≤ M`, then for all `a, s`:

  `|F 0 (a + s) − Σ_{k<n} F k a·sᵏ/k!| ≤ M·|s|ⁿ`  (`real_taylor_abs_le`).

The constant is not the sharp `M/n!`: the proof is the mean value inequality, applied `n` times.
Also: a function with `R(0) = R′(0) = 0` and `R″ ≤ 0` is `≤ 0` (`real_le_zero_of_deriv2_nonpos`).
-/

@[expose] public section

open Finset

namespace QSeries.Analytic

/-- The derivative of the Taylor polynomial `Σ_{k<n+1} c_k sᵏ/k!` is `Σ_{k<n} c_{k+1} sᵏ/k!`. -/
lemma hasDerivAt_taylor_poly (c : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s ↦ ∑ k ∈ range (n + 1), c k * s ^ k / k.factorial)
      (∑ k ∈ range n, c (k + 1) * s ^ k / k.factorial) s := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, range_zero, sum_empty]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have h1 : HasDerivAt (fun s : ℝ ↦ c (n + 1) * s ^ (n + 1) / ((n + 1).factorial : ℝ))
        (c (n + 1) * s ^ n / (n.factorial : ℝ)) s := by
      have := ((hasDerivAt_pow (n + 1) s).const_mul (c (n + 1))).div_const
        ((n + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast; ring
    rw [show (fun s ↦ ∑ k ∈ range (n + 1 + 1), c k * s ^ k / (k.factorial : ℝ)) =
        ((fun s ↦ ∑ k ∈ range (n + 1), c k * s ^ k / (k.factorial : ℝ)) +
          fun s ↦ c (n + 1) * s ^ (n + 1) / ((n + 1).factorial : ℝ)) from
        funext fun s ↦ by simp [sum_range_succ], sum_range_succ]
    exact ih.add h1

/-- **Taylor bound.** If `(F k)′ = F (k + 1)` on `ℝ` for `k < n` and `|F n| ≤ M`, then
`|F 0 (a + s) − Σ_{k<n} F k a·sᵏ/k!| ≤ M·|s|ⁿ`. -/
theorem real_taylor_abs_le {n : ℕ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x) {M : ℝ} (hM : ∀ x, |F n x| ≤ M)
    (a s : ℝ) : |F 0 (a + s) - ∑ k ∈ range n, F k a * s ^ k / k.factorial| ≤ M * |s| ^ n := by
  induction n generalizing F s with
  | zero => simpa using hM (a + s)
  | succ n ih =>
    have ih' := fun t ↦ ih (F := fun k ↦ F (k + 1))
      (fun k hk x ↦ hF (k + 1) (by omega) x) hM t
    set R : ℝ → ℝ := fun t ↦ F 0 (a + t) - ∑ k ∈ range (n + 1), F k a * t ^ k / k.factorial
    have hR : ∀ t, HasDerivAt R (F 1 (a + t) - ∑ k ∈ range n, F (k + 1) a * t ^ k / k.factorial)
        t := by
      intro t
      have h0 : HasDerivAt (fun t ↦ F 0 (a + t)) (F 1 (a + t)) t := by
        have := HasDerivAt.comp_const_add a t (hF 0 (by omega) (a + t))
        simpa using this
      exact h0.sub (hasDerivAt_taylor_poly (fun k ↦ F k a) n t)
    have hR0 : R 0 = 0 := by
      simp only [R, add_zero]
      rw [sum_range_succ']
      simp
    set D : Set ℝ := Set.Icc (-|s|) |s|
    have hb : ∀ t ∈ D, ‖F 1 (a + t) - ∑ k ∈ range n, F (k + 1) a * t ^ k / k.factorial‖ ≤
        M * |s| ^ n := by
      intro t ht
      rw [Real.norm_eq_abs]
      refine (ih' t).trans ?_
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      have : |t| ≤ |s| := abs_le.2 ht
      gcongr
    have h := (convex_Icc (-|s|) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hR t).hasDerivWithinAt) hb
      (show (0 : ℝ) ∈ D from ⟨by simp, abs_nonneg s⟩)
      (show s ∈ D from ⟨neg_abs_le s, le_abs_self s⟩)
    rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc |R s| ≤ M * |s| ^ n * |s| := h
      _ = M * |s| ^ (n + 1) := by ring

/-- If `R(0) = 0`, `R′ = R₁`, `R₁(0) = 0` and `R₁′ = R₂ ≤ 0` on `ℝ`, then `R ≤ 0`. -/
theorem real_le_zero_of_deriv2_nonpos {R R₁ R₂ : ℝ → ℝ} (hR : ∀ x, HasDerivAt R (R₁ x) x)
    (hR₁ : ∀ x, HasDerivAt R₁ (R₂ x) x) (h2 : ∀ x, R₂ x ≤ 0) (hR0 : R 0 = 0) (hR10 : R₁ 0 = 0)
    (s : ℝ) : R s ≤ 0 := by
  have hanti : Antitone R₁ := antitone_of_hasDerivAt_nonpos hR₁ h2
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope R R₁ hs
      (fun x _ ↦ (hR x).continuousAt.continuousWithinAt) (fun x _ ↦ hR x)
    have h1 : 0 ≤ R₁ c := hR10 ▸ hanti hc.2.le
    rw [hR0, eq_div_iff (by linarith)] at hcd
    nlinarith [hc.1]
  · exact hR0.le
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope R R₁ hs
      (fun x _ ↦ (hR x).continuousAt.continuousWithinAt) (fun x _ ↦ hR x)
    have h1 : R₁ c ≤ 0 := hR10 ▸ hanti hc.1.le
    rw [hR0, eq_div_iff (by linarith)] at hcd
    nlinarith [hc.2]

end QSeries.Analytic
