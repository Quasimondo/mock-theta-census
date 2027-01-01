module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# v15 Lemma A (geometry of the paths), as stated

Notation of `docs/addendum-v15.md` §1.1 and §2.2: `t = |t|·e^{iθ}` with `Re t ≠ 0`,
`t₁ = t` for `Re t > 0` and `t₁ = −t` for `Re t < 0`, the contour `w = |t|·r·e^{iα}`
(`r ∈ ℝ`, `cos α > 0`), left half `r ≤ 0`, right half `r ≥ 0`. The hypotheses of Lemma 1′ for
the path `ζ(y) = ζ₀ − t₁y` (`y ≥ 0`) with the constant `η` are `n69_a_hyp η t₁ ζ₀`: every
`ζ(y)` has distance `≥ η` from every `iπ(2m + 1)` and `Re ζ(y) ≤ η/2`.

* `n69_a_dist_cone`: if `−Re z ≥ μ|z|` (`0 ≤ μ ≤ 1`), then `|z − iP| ≥ μ|P|` for real `P`;
* `n69_a_lemmaA`: **Lemma A**, all three clauses, with `η = π·min(cos α, |cos θ|)`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N69

open scoped Real

/-- The hypotheses of v15 Lemma 1′ for the path `ζ₀ − t₁y`, `y ≥ 0`, with the constant `η`:
distance `≥ η` from every point `iπ(2m + 1)` and real part `≤ η/2`. -/
def n69_a_hyp (η : ℝ) (t₁ ζ₀ : ℂ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → (∀ m : ℤ, η ≤ ‖ζ₀ - t₁ * y - π * I * (2 * m + 1)‖) ∧
    (ζ₀ - t₁ * y).re ≤ η / 2

/-- `t₁ = t` for `Re t > 0` and `t₁ = −t` otherwise. -/
def n69_a_t1 (t : ℂ) : ℂ := if 0 < t.re then t else -t

/-- **Distance from a cone**: if `−Re z ≥ μ|z|` with `0 ≤ μ ≤ 1`, then `|z − iP| ≥ μ|P|`. -/
theorem n69_a_dist_cone {z : ℂ} {μ P : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hz : μ * ‖z‖ ≤ -z.re) : μ * |P| ≤ ‖z - P * I‖ := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn2 : ‖z - P * I‖ ^ 2 = z.re ^ 2 + (z.im - P) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hr := norm_nonneg z
  have ha : μ ^ 2 * ‖z‖ ^ 2 ≤ z.re ^ 2 := by
    have : 0 ≤ μ * ‖z‖ := by positivity
    nlinarith
  -- `b² ≤ r²(1 − μ²)`
  have hb : z.im ^ 2 ≤ ‖z‖ ^ 2 * (1 - μ ^ 2) := by nlinarith
  have key : (μ * |P|) ^ 2 ≤ ‖z - P * I‖ ^ 2 := by
    rw [hn2, mul_pow, sq_abs]
    have hm : 0 ≤ 1 - μ ^ 2 := by nlinarith
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : z.im = 0 := by
        have : z.im ^ 2 ≤ 0 := by rw [← h0, mul_zero] at hb; exact hb
        nlinarith [sq_nonneg z.im]
      rw [this]; nlinarith [sq_nonneg z.re, sq_nonneg P]
    · -- `(r² + P²(1 − μ²) − 2bP)(1 − μ²) ≥ (b − P(1 − μ²))² ≥ 0`
      have h1 : 0 ≤ (‖z‖ ^ 2 + P ^ 2 * (1 - μ ^ 2) - 2 * z.im * P) * (1 - μ ^ 2) := by
        nlinarith [sq_nonneg (z.im - P * (1 - μ ^ 2))]
      have h2 : 0 ≤ ‖z‖ ^ 2 + P ^ 2 * (1 - μ ^ 2) - 2 * z.im * P :=
        nonneg_of_mul_nonneg_left h1 h0
      nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key

/-- `|π(2m + 1)| ≥ π`. -/
lemma n69_a_odd_ge (m : ℤ) : π ≤ |π * (2 * (m : ℝ) + 1)| := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have : (1 : ℝ) ≤ |2 * (m : ℝ) + 1| := by
    rcases le_or_gt 0 m with hk0 | hk0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hk0
      rw [abs_of_pos (by linarith)]; linarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
  nlinarith [Real.pi_pos]

lemma n69_a_pt (m : ℤ) : (π : ℂ) * I * (2 * m + 1) = ((π * (2 * (m : ℝ) + 1) : ℝ) : ℂ) * I := by
  push_cast; ring

/-- The cone of the paths: for `ρ, y ≥ 0`, `z = −ρe^{iα} − t₁y` satisfies `−Re z ≥ μ|z|` with
`μ = min(cos α, Re t₁/|t₁|)`. -/
lemma n69_a_cone {ρ α y : ℝ} (hρ : 0 ≤ ρ) (hy : 0 ≤ y) (hα : 0 < Real.cos α) {t₁ : ℂ}
    (ht : 0 < t₁.re) :
    min (Real.cos α) (t₁.re / ‖t₁‖) * ‖-(ρ : ℂ) * cexp (α * I) - t₁ * y‖ ≤
      -(-(ρ : ℂ) * cexp (α * I) - t₁ * y).re := by
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  set m := min (Real.cos α) (t₁.re / ‖t₁‖)
  have hm1 : m ≤ Real.cos α := min_le_left _ _
  have hm2 : m * ‖t₁‖ ≤ t₁.re := by
    have := min_le_right (Real.cos α) (t₁.re / ‖t₁‖); rwa [le_div_iff₀ ht0] at this
  have hm0 : 0 ≤ m := le_min hα.le (div_nonneg ht.le ht0.le)
  have hre : (-(ρ : ℂ) * cexp (α * I) - t₁ * y).re = -(ρ * Real.cos α) - t₁.re * y := by
    rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hn : ‖-(ρ : ℂ) * cexp (α * I) - t₁ * y‖ ≤ ρ + ‖t₁‖ * y := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hρ,
      abs_of_nonneg hy]; ring
  rw [hre]
  calc m * ‖-(ρ : ℂ) * cexp (α * I) - t₁ * y‖ ≤ m * (ρ + ‖t₁‖ * y) :=
        mul_le_mul_of_nonneg_left hn hm0
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hm1 hρ, mul_le_mul_of_nonneg_right hm2 hy]

/-- Lemma A for one path `−ρe^{iα} − t₁y`: the hypotheses of Lemma 1′ hold with
`η = π·min(cos α, Re t₁/|t₁|)`. -/
theorem n69_a_path {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < Real.cos α) {t₁ : ℂ} (ht : 0 < t₁.re) :
    n69_a_hyp (π * min (Real.cos α) (t₁.re / ‖t₁‖)) t₁ (-(ρ : ℂ) * cexp (α * I)) := by
  intro y hy
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  set m := min (Real.cos α) (t₁.re / ‖t₁‖)
  have hm0 : 0 ≤ m := le_min hα.le (div_nonneg ht.le ht0.le)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (Real.cos_le_one α)
  have hc := n69_a_cone hρ hy hα ht
  have hpi := Real.pi_pos
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [n69_a_pt]
    have := n69_a_dist_cone hm0 hm1 hc (P := π * (2 * (k : ℝ) + 1))
    have h2 := n69_a_odd_ge k
    calc π * m = m * π := by ring
      _ ≤ m * |π * (2 * (k : ℝ) + 1)| := mul_le_mul_of_nonneg_left h2 hm0
      _ ≤ _ := this
  · have : 0 ≤ m * ‖-(ρ : ℂ) * cexp (α * I) - t₁ * y‖ := by positivity
    have : 0 ≤ π * m := by positivity
    linarith

/-- The path from a small `w`: if `|w| ≤ η/4` and `η ≤ π·Re t₁/|t₁|`, then `w − t₁y` satisfies
the hypotheses of Lemma 1′ with `3η/4`. -/
theorem n69_a_path_small {η : ℝ} {t₁ w : ℂ} (ht : 0 < t₁.re) (hη : η ≤ π * (t₁.re / ‖t₁‖))
    (hw : ‖w‖ ≤ η / 4) : n69_a_hyp (3 * η / 4) t₁ w := by
  intro y hy
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  have hpi := Real.pi_pos
  have hw0 := norm_nonneg w
  set m := t₁.re / ‖t₁‖
  have hm0 : 0 ≤ m := div_nonneg ht.le ht0.le
  have hm1 : m ≤ 1 := (div_le_one ht0).2 (re_le_norm _)
  have hc : m * ‖-t₁ * (y : ℂ)‖ ≤ -(-t₁ * (y : ℂ)).re := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    simp only [neg_mul, neg_re, re_mul_ofReal, neg_neg]
    rw [show m * (‖t₁‖ * y) = (m * ‖t₁‖) * y by ring, div_mul_cancel₀ _ ht0.ne']
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [n69_a_pt]
    have h1 := n69_a_dist_cone hm0 hm1 hc (P := π * (2 * (k : ℝ) + 1))
    have h2 := n69_a_odd_ge k
    have h3 : ‖-t₁ * (y : ℂ) - ((π * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * I‖ ≤
        ‖w - t₁ * y - ((π * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * I‖ + ‖w‖ := by
      have := norm_sub_le (w - t₁ * y - ((π * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * I) w
      rw [show w - t₁ * y - ((π * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * I - w =
        -t₁ * (y : ℂ) - ((π * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * I by ring] at this
      exact this
    have h4 : η ≤ m * |π * (2 * (k : ℝ) + 1)| := by
      calc η ≤ π * m := hη
        _ = m * π := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm0
    linarith
  · have : (w - t₁ * y).re ≤ ‖w‖ := by
      simp only [sub_re, re_mul_ofReal]
      have := re_le_norm w
      nlinarith
    have hη0 : 0 ≤ η := by linarith
    linarith

/-- `π·|cos(arg t)| = π·Re t₁/|t₁|`. -/
lemma n69_a_cos_t1 {t : ℂ} (ht : t.re ≠ 0) :
    |Real.cos (arg t)| = (n69_a_t1 t).re / ‖n69_a_t1 t‖ := by
  have ht0 : t ≠ 0 := fun h ↦ ht (by rw [h, zero_re])
  rw [Complex.cos_arg ht0, abs_div, abs_norm, n69_a_t1]
  split_ifs with h
  · rw [abs_of_pos h]
  · rw [neg_re, norm_neg, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ht)]

lemma n69_a_t1_re {t : ℂ} (ht : t.re ≠ 0) : 0 < (n69_a_t1 t).re := by
  rw [n69_a_t1]
  split_ifs with h
  · exact h
  · rw [neg_re]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) ht)

/-- **v15 Lemma A (geometry of the paths).** Let `Re t ≠ 0`, `t₁ = ±t` with `Re t₁ > 0`,
`cos α > 0` and `η = π·min(cos α, |cos θ|)` (`θ = arg t`). For `w = |t|·r·e^{iα}` on the left half
(`r ≤ 0`) the path `w − t₁y` satisfies the hypotheses of Lemma 1′ with this `η`; for `w` on the
right half (`r ≥ 0`) so does `−w − t₁y`; and for any `w` with `|w| ≤ η/4` the path `w − t₁y`
satisfies them with `3η/4`. Moreover `η > 0`.

Scope: `θ` is taken as the principal `arg t` (only `|cos θ|` enters); the angle `α` is any angle
with `cos α > 0` (on the contour of §1, `α = β − δ ∈ (−90°, 90°)`). The hypotheses of Lemma 1′
are `n69_a_hyp`: `|ζ(y) − iπ(2m + 1)| ≥ η` for all integers `m` and `Re ζ(y) ≤ η/2`, `y ≥ 0`.
[formalises: v15 Lemma A] -/
theorem n69_a_lemmaA {t : ℂ} (ht : t.re ≠ 0) {α : ℝ} (hα : 0 < Real.cos α) :
    let η := π * min (Real.cos α) |Real.cos (arg t)|
    0 < η ∧
    (∀ r : ℝ, r ≤ 0 → n69_a_hyp η (n69_a_t1 t) ((‖t‖ * r : ℝ) * cexp (α * I))) ∧
    (∀ r : ℝ, 0 ≤ r → n69_a_hyp η (n69_a_t1 t) (-(((‖t‖ * r : ℝ) : ℂ) * cexp (α * I)))) ∧
    (∀ w : ℂ, ‖w‖ ≤ η / 4 → n69_a_hyp (3 * η / 4) (n69_a_t1 t) w) := by
  intro η
  have h1 := n69_a_t1_re ht
  have hc := n69_a_cos_t1 ht
  have ht0 : 0 < ‖n69_a_t1 t‖ := lt_of_lt_of_le h1 (re_le_norm _)
  simp only [η, hc]
  refine ⟨mul_pos Real.pi_pos (lt_min hα (div_pos h1 ht0)), fun r hr ↦ ?_, fun r hr ↦ ?_,
    fun w hw ↦ ?_⟩
  · have := n69_a_path (ρ := -(‖t‖ * r)) (by nlinarith [norm_nonneg t]) hα h1
    convert this using 2; push_cast; ring
  · have := n69_a_path (ρ := ‖t‖ * r) (by positivity) hα h1
    convert this using 2; push_cast; ring
  · exact n69_a_path_small h1 (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le) hw

end MockTheta.N69
