module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-!
# Midpoint sums against a primitive (Euler–Maclaurin to first order)

Let `Φ' = F` and `F' = F₁` on `[0, ∞)` with `‖F₁(y)‖ ≤ A·e^{−λy}`, `λ > 0`, and `Φ(y) → L`.

* `norm_midpoint_sub_le`: `‖Φ(a + 1) − Φ(a) − F(a + ½)‖ ≤ M/2` if `‖F₁‖ ≤ M` on `[a, a + 1]`;
* `tendsto_midpoint_sum`: `Σ_{n<N} F(n + ½) → L − Φ(0) + E` with
  `‖E‖ ≤ A/(2(1 − e^{−λ}))` (the midpoint rule summed, the error terms telescoping);
* `tendsto_midpoint_prod`: the same for the products `Π_{n<N} g(n + ½)` when `F = log g`
  (`e^{F} = g`): `Π_{n<N} g(n + ½) → e^{L − Φ(0) + E}`.
-/

@[expose] public section

open Filter Topology Set Finset

namespace QSeries.Analytic

/-- **The midpoint rule on one interval**: if `Φ' = F` and `F' = F₁` on `[a, a + 1]` with
`‖F₁‖ ≤ M` there, then `‖Φ(a + 1) − Φ(a) − F(a + ½)‖ ≤ M/2`. -/
theorem norm_midpoint_sub_le {Φ F F₁ : ℝ → ℂ} {a M : ℝ}
    (hΦ : ∀ y ∈ Icc a (a + 1), HasDerivAt Φ (F y) y)
    (hF : ∀ y ∈ Icc a (a + 1), HasDerivAt F (F₁ y) y)
    (hM : ∀ y ∈ Icc a (a + 1), ‖F₁ y‖ ≤ M) :
    ‖Φ (a + 1) - Φ a - F (a + 1 / 2)‖ ≤ M / 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, by linarith⟩)
  set m := a + 1 / 2 with hm
  -- `‖F y − F m‖ ≤ M/2` on `[a, a + 1]`
  have hFm : ∀ y ∈ Icc a (a + 1), ‖F y - F m‖ ≤ M / 2 := by
    intro y hy
    rcases le_total m y with h | h
    · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (C := M)
        (fun z hz ↦ (hF z ⟨by linarith [hz.1], hz.2.trans hy.2⟩).hasDerivWithinAt)
        (fun z hz ↦ hM z ⟨by linarith [hz.1], (le_of_lt hz.2).trans hy.2⟩) y ⟨h, le_rfl⟩
      have : y - m ≤ 1 / 2 := by linarith [hy.2]
      nlinarith
    · have := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (C := M)
        (fun z hz ↦ (hF z ⟨hy.1.trans hz.1, hz.2.trans (by linarith)⟩).hasDerivWithinAt)
        (fun z hz ↦ hM z ⟨hy.1.trans hz.1, by linarith [hz.2]⟩) m ⟨h, le_rfl⟩
      rw [norm_sub_rev] at this
      have : m - y ≤ 1 / 2 := by linarith [hy.1]
      nlinarith
  -- `g(y) = Φ(y) − y·F(m)` has `‖g'‖ ≤ M/2`
  set g : ℝ → ℂ := fun y ↦ Φ y - (y : ℂ) * F m
  have hg : ∀ y ∈ Icc a (a + 1), HasDerivWithinAt g (F y - F m) (Icc a (a + 1)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * F m) (1 * F m) y :=
      (HasDerivAt.ofReal_comp (hasDerivAt_id y)).mul_const _
    have h2 := ((hΦ y hy).sub h1).hasDerivWithinAt (s := Icc a (a + 1))
    rw [one_mul] at h2
    exact h2
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (C := M / 2) hg
    (fun y hy ↦ hFm y ⟨hy.1, hy.2.le⟩) (a + 1) ⟨by linarith, le_rfl⟩
  have e : g (a + 1) - g a = Φ (a + 1) - Φ a - F m := by
    simp only [g]; push_cast; ring
  rw [e] at this
  linarith

/-- **The midpoint sums**: if `Φ' = F`, `F' = F₁` on `[0, ∞)` with `‖F₁(y)‖ ≤ A·e^{−λy}`,
`λ > 0`, and `Φ(y) → L`, then `Σ_{n<N} F(n + ½) → L − Φ(0) + E` with
`‖E‖ ≤ A/(2(1 − e^{−λ}))`. -/
theorem tendsto_midpoint_sum {Φ F F₁ : ℝ → ℂ} {A lam : ℝ} {L : ℂ} (hlam : 0 < lam)
    (hΦ : ∀ y, 0 ≤ y → HasDerivAt Φ (F y) y) (hF : ∀ y, 0 ≤ y → HasDerivAt F (F₁ y) y)
    (hF₁ : ∀ y, 0 ≤ y → ‖F₁ y‖ ≤ A * Real.exp (-(lam * y)))
    (hL : Tendsto Φ atTop (𝓝 L)) :
    ∃ E : ℂ, ‖E‖ ≤ A / (2 * (1 - Real.exp (-lam))) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, F (n + 1 / 2)) atTop (𝓝 (L - Φ 0 + E)) := by
  have hA : 0 ≤ A := by
    have := (norm_nonneg _).trans (hF₁ 0 le_rfl)
    simpa using this
  set r := Real.exp (-lam)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set e : ℕ → ℂ := fun n ↦ F (n + 1 / 2) - (Φ (n + 1) - Φ n)
  have he : ∀ n : ℕ, ‖e n‖ ≤ A / 2 * r ^ n := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h := norm_midpoint_sub_le (Φ := Φ) (F := F) (F₁ := F₁) (a := n)
      (M := A * Real.exp (-(lam * n)))
      (fun y hy ↦ hΦ y (hn.trans hy.1)) (fun y hy ↦ hF y (hn.trans hy.1))
      (fun y hy ↦ (hF₁ y (hn.trans hy.1)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by nlinarith [hy.1])) hA))
    have hrn : Real.exp (-(lam * n)) = r ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hrn] at h
    simp only [e]
    rw [norm_sub_rev] at h
    calc ‖F (n + 1 / 2) - (Φ (n + 1) - Φ n)‖ = ‖Φ (n + 1) - Φ n - F (n + 1 / 2)‖ := by
          rw [norm_sub_rev]
      _ ≤ A * r ^ n / 2 := by rw [norm_sub_rev]; exact h
      _ = A / 2 * r ^ n := by ring
  have hs : Summable fun n ↦ ‖e n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) he
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
  set E := ∑' n, e n
  refine ⟨E, ?_, ?_⟩
  · refine (norm_tsum_le_tsum_norm hs).trans ?_
    calc ∑' n, ‖e n‖ ≤ ∑' n : ℕ, A / 2 * r ^ n :=
          hs.tsum_le_tsum he ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
      _ = A / (2 * (1 - r)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
          field_simp
  · have hsum : ∀ N : ℕ, ∑ n ∈ range N, F (n + 1 / 2) =
        Φ N - Φ 0 + ∑ n ∈ range N, e n := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih, sum_range_succ]
        simp only [e]; push_cast; ring
    simp_rw [hsum]
    refine ((hL.comp tendsto_natCast_atTop_atTop).sub_const _).add ?_
    exact (Summable.of_norm hs).hasSum.tendsto_sum_nat

/-- **The midpoint products**: under the hypotheses of `tendsto_midpoint_sum`, if moreover
`e^{F(y)} = g(y)` for `y ≥ 0`, then `Π_{n<N} g(n + ½) → e^{L − Φ(0) + E}` with
`‖E‖ ≤ A/(2(1 − e^{−λ}))`. -/
theorem tendsto_midpoint_prod {Φ F F₁ g : ℝ → ℂ} {A lam : ℝ} {L : ℂ} (hlam : 0 < lam)
    (hΦ : ∀ y, 0 ≤ y → HasDerivAt Φ (F y) y) (hF : ∀ y, 0 ≤ y → HasDerivAt F (F₁ y) y)
    (hF₁ : ∀ y, 0 ≤ y → ‖F₁ y‖ ≤ A * Real.exp (-(lam * y)))
    (hL : Tendsto Φ atTop (𝓝 L)) (hg : ∀ y, 0 ≤ y → Complex.exp (F y) = g y) :
    ∃ E : ℂ, ‖E‖ ≤ A / (2 * (1 - Real.exp (-lam))) ∧
      Tendsto (fun N : ℕ ↦ ∏ n ∈ range N, g (n + 1 / 2)) atTop
        (𝓝 (Complex.exp (L - Φ 0 + E))) := by
  obtain ⟨E, hE, hT⟩ := tendsto_midpoint_sum hlam hΦ hF hF₁ hL
  refine ⟨E, hE, ?_⟩
  have h := (Complex.continuous_exp.tendsto _).comp hT
  refine h.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.exp_sum]
  refine prod_congr rfl fun n _ ↦ hg _ (by positivity)

end QSeries.Analytic
