module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Sums of an antitone function against its primitive

If `F' = f` on `(x₀, ∞)`, `F` is continuous on `[x₀, ∞)` and `f` is antitone there, then for a
step `t > 0` (mean value theorem, no integrals):

* `antitoneDeriv_step`: `(b − a)·f(b) ≤ F(b) − F(a) ≤ (b − a)·f(a)` for `x₀ ≤ a < b`;
* `antitoneDeriv_sum_le`, `antitoneDeriv_le_sum`:
  `t·Σ_{i<n} f(x₀ + (i+1)t) ≤ F(x₀ + nt) − F(x₀) ≤ t·Σ_{i<n} f(x₀ + it)`.
-/

@[expose] public section

namespace QSeries.Analytic

open Set Finset

variable {F f : ℝ → ℝ} {x₀ : ℝ}

/-- One step: `(b − a)·f(b) ≤ F(b) − F(a) ≤ (b − a)·f(a)`. -/
theorem antitoneDeriv_step (hF : ∀ x, x₀ < x → HasDerivAt F (f x) x)
    (hc : ContinuousOn F (Ici x₀)) (hf : AntitoneOn f (Ici x₀)) {a b : ℝ} (ha : x₀ ≤ a)
    (hab : a < b) : (b - a) * f b ≤ F b - F a ∧ F b - F a ≤ (b - a) * f a := by
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F f hab
    (hc.mono fun x hx ↦ le_trans ha hx.1) fun x hx ↦ hF x (lt_of_le_of_lt ha hx.1)
  have hba : 0 < b - a := sub_pos.2 hab
  have e : F b - F a = (b - a) * f c := by rw [hc2]; field_simp
  have h1 : f b ≤ f c := hf (show x₀ ≤ c by linarith [hc1.1]) (show x₀ ≤ b by linarith)
    hc1.2.le
  have h2 : f c ≤ f a := hf ha (show x₀ ≤ c by linarith [hc1.1]) hc1.1.le
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_left h1 hba.le, mul_le_mul_of_nonneg_left h2 hba.le⟩

/-- `F(x₀ + nt) − F(x₀) ≤ t·Σ_{i<n} f(x₀ + it)`. -/
theorem antitoneDeriv_sum_le (hF : ∀ x, x₀ < x → HasDerivAt F (f x) x)
    (hc : ContinuousOn F (Ici x₀)) (hf : AntitoneOn f (Ici x₀)) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    F (x₀ + n * t) - F x₀ ≤ t * ∑ i ∈ range n, f (x₀ + i * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (antitoneDeriv_step hF hc hf (a := x₀ + n * t) (b := x₀ + (n + 1 : ℕ) * t)
      (by have : (0 : ℝ) ≤ n * t := by positivity
          linarith) (by push_cast; linarith)).2
    rw [sum_range_succ, mul_add]
    have e : x₀ + (n + 1 : ℕ) * t - (x₀ + n * t) = t := by push_cast; ring
    rw [e] at h
    linarith

/-- `t·Σ_{i<n} f(x₀ + (i+1)t) ≤ F(x₀ + nt) − F(x₀)`. -/
theorem antitoneDeriv_le_sum (hF : ∀ x, x₀ < x → HasDerivAt F (f x) x)
    (hc : ContinuousOn F (Ici x₀)) (hf : AntitoneOn f (Ici x₀)) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t * ∑ i ∈ range n, f (x₀ + (i + 1) * t) ≤ F (x₀ + n * t) - F x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (antitoneDeriv_step hF hc hf (a := x₀ + n * t) (b := x₀ + (n + 1 : ℕ) * t)
      (by have : (0 : ℝ) ≤ n * t := by positivity
          linarith) (by push_cast; linarith)).1
    rw [sum_range_succ, mul_add]
    have e : x₀ + (n + 1 : ℕ) * t - (x₀ + n * t) = t := by push_cast; ring
    rw [e] at h
    push_cast at h ⊢
    linarith

end QSeries.Analytic
