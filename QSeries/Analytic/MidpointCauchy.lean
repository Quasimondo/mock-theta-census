module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Sums against integrals for holomorphic functions: the midpoint rule with Cauchy estimates

For a function `f` holomorphic near a closed disc about a real point `c` with `|f| ≤ M` on the
disc of radius `r + ½`, the midpoint rule on `[c − ½, c + ½]` has error at most `M/r²`
(`norm_integral_sub_le_midpoint`): `|f″| ≤ 4M/r²` on the segment by Cauchy's estimate applied
twice (`norm_deriv_deriv_le`), and the first-order Taylor polynomial integrates exactly. Summed
over `j`, this compares `Σ f(j)` with `∫ f` when `f` varies on a scale `r` (Euler–Maclaurin to
second order, with the derivatives bounded by Cauchy's estimate instead of on the line).

Also two elementary bounds used with it: `Σ_{j<N} e^{−s|j − c|} ≤ (1 + e^s)/(1 − e^{−s})`
(`sum_exp_neg_abs_le`) and `e^{−a/T} ≤ 2T²/a²` (`exp_neg_div_le`).

Source: `MockTheta/Z8Sum.lean` (v231 Theorem 241 at `z = 1`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Metric Set

/-- Cauchy's estimate twice: `|f″(x)| ≤ 4M/r²` if `f` is holomorphic on an open set containing
the closed disc of radius `r` about `x` and `|f| ≤ M` there. -/
theorem norm_deriv_deriv_le {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {x : ℂ} {r M : ℝ} (hr : 0 < r) (hsub : closedBall x r ⊆ U)
    (hM : ∀ w ∈ closedBall x r, ‖f w‖ ≤ M) : ‖deriv (deriv f) x‖ ≤ 4 * M / r ^ 2 := by
  have hr2 : 0 < r / 2 := by positivity
  have h1 : ∀ z ∈ closedBall x (r / 2), ‖deriv f z‖ ≤ M / (r / 2) := by
    intro z hz
    have hb : closedBall z (r / 2) ⊆ closedBall x r := by
      intro w hw
      rw [mem_closedBall] at hz hw ⊢
      linarith [dist_triangle w z x]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      (hf.diffContOnCl_ball (hb.trans hsub)) fun w hw ↦ hM w (hb (sphere_subset_closedBall hw))
  have hd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hsub2 : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have := norm_deriv_le_of_forall_mem_sphere_norm_le hr2 (hd.diffContOnCl_ball hsub2)
    fun w hw ↦ h1 w (sphere_subset_closedBall hw)
  refine this.trans_eq ?_
  field_simp
  ring

/-- **The midpoint rule with a Cauchy estimate.** If `f` is holomorphic on an open set
containing the closed disc of radius `r + ½` about the real point `c`, and `|f| ≤ M` there, then
`|∫_{c−½}^{c+½} f(x) dx − f(c)| ≤ M/r²`. -/
theorem norm_integral_sub_le_midpoint {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {c r M : ℝ} (hr : 0 < r)
    (hsub : closedBall (c : ℂ) (r + 1 / 2) ⊆ U)
    (hM : ∀ w ∈ closedBall (c : ℂ) (r + 1 / 2), ‖f w‖ ≤ M) :
    ‖(∫ x in (c - 1 / 2)..(c + 1 / 2), f x) - f c‖ ≤ M / r ^ 2 := by
  set K := 4 * M / r ^ 2 with hK
  set S : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Icc (c - 1 / 2) (c + 1 / 2) with hS
  have hSball : ∀ z ∈ S, closedBall z r ⊆ closedBall (c : ℂ) (r + 1 / 2) := by
    rintro _ ⟨x, hx, rfl⟩ w hw
    rw [mem_closedBall] at hw ⊢
    have : dist (x : ℂ) (c : ℂ) ≤ 1 / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    linarith [dist_triangle w (x : ℂ) (c : ℂ)]
  have hSU : ∀ z ∈ S, z ∈ U := fun z hz ↦
    hsub (hSball z hz (mem_closedBall_self hr.le))
  have hconv : Convex ℝ S := by
    rw [hS]
    exact (convex_Icc _ _).linear_image Complex.ofRealLI.toLinearMap
  have hcS : (c : ℂ) ∈ S := ⟨c, ⟨by linarith, by linarith⟩, rfl⟩
  have hd : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hf2 : ∀ z ∈ S, ‖deriv (deriv f) z‖ ≤ K := fun z hz ↦
    norm_deriv_deriv_le hU hf hr ((hSball z hz).trans hsub)
      fun w hw ↦ hM w (hSball z hz hw)
  -- `|f′(z) − f′(c)| ≤ K/2` on the segment
  have h1 : ∀ z ∈ S, ‖deriv f z - deriv f c‖ ≤ K * ‖z - c‖ := fun z hz ↦
    hconv.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ (hd.differentiableAt (hU.mem_nhds (hSU w hw))))
      hf2 hcS hz
  have hzc : ∀ z ∈ S, ‖z - c‖ ≤ 1 / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hM c (mem_closedBall_self (by linarith)))
    positivity
  set G : ℂ → ℂ := fun z ↦ f z - f c - (z - c) * deriv f c with hG
  have hGd : ∀ z ∈ S, HasDerivAt G (deriv f z - deriv f c) z := fun z hz ↦ by
    have h := (hf.differentiableAt (hU.mem_nhds (hSU z hz))).hasDerivAt
    have := (h.sub_const (f c)).fun_sub
      (((hasDerivAt_id z).sub_const (c : ℂ)).mul_const (deriv f c))
    simpa using this
  have h2 : ∀ z ∈ S, ‖G z‖ ≤ K / 4 := by
    intro z hz
    have := hconv.norm_image_sub_le_of_norm_deriv_le (f := G) (C := K / 2)
      (fun w hw ↦ (hGd w hw).differentiableAt)
      (fun w hw ↦ by
        rw [(hGd w hw).deriv]
        refine (h1 w hw).trans ?_
        have := hzc w hw
        nlinarith) hcS hz
    have hG0 : G c = 0 := by simp [hG]
    rw [hG0, sub_zero] at this
    refine this.trans ?_
    have := hzc z hz
    nlinarith
  -- the integral of the Taylor polynomial
  have hcont : ContinuousOn (fun x : ℝ ↦ f x) (uIcc (c - 1 / 2) (c + 1 / 2)) := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact ((hf.differentiableAt (hU.mem_nhds (hSU _ ⟨x, hx, rfl⟩))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (fun x : ℝ ↦ f x) MeasureTheory.volume (c - 1 / 2) (c + 1 / 2) :=
    hcont.intervalIntegrable
  have hlin : ∫ x in (c - 1 / 2)..(c + 1 / 2), ((x : ℂ) - c) * deriv f c = 0 := by
    rw [intervalIntegral.integral_mul_const]
    have : ∫ x in (c - 1 / 2)..(c + 1 / 2), ((x : ℂ) - c) =
        ((∫ x in (c - 1 / 2)..(c + 1 / 2), (x - c)) : ℝ) := by
      simp_rw [← Complex.ofReal_sub]; exact intervalIntegral.integral_ofReal
    rw [this, intervalIntegral.integral_comp_sub_right (fun x ↦ x), integral_id]
    simp
  have heq : (∫ x in (c - 1 / 2)..(c + 1 / 2), f x) - f c =
      ∫ x in (c - 1 / 2)..(c + 1 / 2), G x := by
    simp only [hG]
    rw [intervalIntegral.integral_sub (hint.sub intervalIntegrable_const)
      (by exact (Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_sub hint intervalIntegrable_const, hlin]
    simp; ring
  rw [heq]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := c - 1 / 2) (b := c + 1 / 2)
    (C := K / 4) (f := fun x : ℝ ↦ G x) fun x hx ↦ by
      rw [uIoc_of_le (by linarith)] at hx
      exact h2 _ ⟨x, Ioc_subset_Icc_self hx, rfl⟩
  refine this.trans_eq ?_
  rw [hK, abs_of_pos (by linarith)]
  ring

/-- `Σ_{j<N} e^{−s|j − c|} ≤ (1 + e^s)/(1 − e^{−s})` for `s > 0`, `c ≥ 0`. -/
theorem sum_exp_neg_abs_le {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-(s * |(j : ℝ) - c|)) ≤
      (1 + Real.exp s) / (1 - Real.exp (-s)) := by
  set k := ⌊c⌋₊
  have hk : (k : ℝ) ≤ c := Nat.floor_le hc
  have hk1 : c < k + 1 := Nat.lt_floor_add_one c
  set ρ := Real.exp (-s)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeo : ∀ n : ℕ, ∑ i ∈ Finset.range n, ρ ^ i ≤ 1 / (1 - ρ) := fun n ↦ by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hρ0 hρ1
    simpa using this
  have hmono : ∑ j ∈ Finset.range N, Real.exp (-(s * |(j : ℝ) - c|)) ≤
      ∑ j ∈ Finset.range (k + N), Real.exp (-(s * |(j : ℝ) - c|)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun _ _ _ ↦ (Real.exp_pos _).le
  refine hmono.trans ?_
  rw [Finset.sum_range_add]
  have hA : ∑ j ∈ Finset.range k, Real.exp (-(s * |(j : ℝ) - c|)) ≤ 1 / (1 - ρ) := by
    refine le_trans ?_ (hgeo k)
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj := Finset.mem_range.1 hj
    rw [← Real.exp_nat_mul]
    gcongr
    have : ((k - 1 - j : ℕ) : ℝ) = k - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this, abs_of_nonpos (by linarith)]
    nlinarith
  have hB : ∑ i ∈ Finset.range N, Real.exp (-(s * |((k + i : ℕ) : ℝ) - c|)) ≤
      Real.exp s * (1 / (1 - ρ)) := by
    refine le_trans (Finset.sum_le_sum (g := fun i ↦ Real.exp s * ρ ^ i) fun i _ ↦ ?_) ?_
    · simp only [ρ]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      gcongr
      have h1 : ((k + i : ℕ) : ℝ) - c ≤ |((k + i : ℕ) : ℝ) - c| := le_abs_self _
      push_cast at h1 ⊢
      nlinarith
    · rw [← Finset.mul_sum]; gcongr; exact hgeo N
  calc _ ≤ 1 / (1 - ρ) + Real.exp s * (1 / (1 - ρ)) := add_le_add hA hB
    _ = _ := by ring

/-- `e^{−a/T} ≤ 2T²/a²` for `a, T > 0`. -/
theorem exp_neg_div_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    Real.exp (-(a / T)) ≤ 2 * T ^ 2 / a ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := a / T) (by positivity)
  have hpos : 0 < (a / T) ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) = 2 * T ^ 2 / a ^ 2 * ((a / T) ^ 2 / 2) := by field_simp
    _ ≤ 2 * T ^ 2 / a ^ 2 * Real.exp (a / T) := by
        gcongr; nlinarith [div_pos ha hT]

end QSeries.Analytic
