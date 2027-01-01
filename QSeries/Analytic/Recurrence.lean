module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Second-order recurrences on `ℤ` and slowly perturbed recurrences

* Over a field `F`, the solutions of `Y_i − Y_{i+1} + c_iY_{i+2} = 0` (`i ∈ ℤ`, all `c_i ≠ 0`) are
  determined by `Y₀, Y₁` (`rec2_eq_zero`); the Casoratian `W_i = Y_iZ_{i+1} − Y_{i+1}Z_i` of two
  solutions satisfies `c_iW_{i+1} = W_i` (`rec2_casoratian_step`); two solutions with `W₀ ≠ 0`
  span all solutions (`rec2_exists_eq_add`).
* A real sequence with `a_{i+2} ≤ max(1, a_{i+1}) + rⁱ(a_{i+1} + a_i + 1)`, `0 ≤ r < 1`, is
  bounded (`bounded_of_rec_le`): the perturbation factors `1 + 3rⁱ` have a convergent product.
  Typical use: every solution of `G_{i+2} + q^{i+1}G_{i+1} + qⁱG_i = 1` (`|q| < 1`) is bounded as
  `i → +∞`.
-/

@[expose] public section

open Finset

namespace QSeries.Analytic

/-! ### Second-order recurrences on `ℤ` -/

section Rec

variable {F : Type*} [Field F]

/-- A solution of `D_i − D_{i+1} + c_iD_{i+2} = 0` (`c_i ≠ 0`) with `D₀ = D₁ = 0` is `0`. -/
theorem rec2_eq_zero {c : ℤ → F} (hc : ∀ i, c i ≠ 0) {D : ℤ → F}
    (hD : ∀ i, D i - D (i + 1) + c i * D (i + 2) = 0) (h0 : D 0 = 0) (h1 : D 1 = 0) (i : ℤ) :
    D i = 0 := by
  have hf : ∀ n : ℕ, D n = 0 ∧ D (n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := hD n
      rw [ih.1, ih.2, show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at this
      simpa [hc n] using this
  have hb : ∀ n : ℕ, D (-n) = 0 ∧ D (-n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have := hD (-(n : ℤ) - 1)
      rw [show -(n : ℤ) - 1 + 1 = -n by ring, show -(n : ℤ) - 1 + 2 = -n + 1 by ring, ih.1,
        ih.2] at this
      refine ⟨?_, ?_⟩
      · push_cast; rw [show -((n : ℤ) + 1) = -n - 1 by ring]; simpa using this
      · push_cast; rw [show -((n : ℤ) + 1) + 1 = -n by ring]; exact ih.1
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact (hf n).1
  · exact (hb n).1

/-- The Casoratian of two solutions: `c_i·W_{i+1} = W_i`. -/
theorem rec2_casoratian_step {c : ℤ → F} {Y Z : ℤ → F}
    (hY : ∀ i, Y i - Y (i + 1) + c i * Y (i + 2) = 0)
    (hZ : ∀ i, Z i - Z (i + 1) + c i * Z (i + 2) = 0) (i : ℤ) :
    c i * (Y (i + 1) * Z (i + 1 + 1) - Y (i + 1 + 1) * Z (i + 1)) =
      Y i * Z (i + 1) - Y (i + 1) * Z i := by
  rw [show i + 1 + 1 = i + 2 by ring]
  linear_combination (-Z (i + 1)) * hY i + Y (i + 1) * hZ i

/-- Two solutions with `Y₀Z₁ − Y₁Z₀ ≠ 0` span the solutions. -/
theorem rec2_exists_eq_add {c : ℤ → F} (hc : ∀ i, c i ≠ 0) {Y Z S : ℤ → F}
    (hY : ∀ i, Y i - Y (i + 1) + c i * Y (i + 2) = 0)
    (hZ : ∀ i, Z i - Z (i + 1) + c i * Z (i + 2) = 0)
    (hS : ∀ i, S i - S (i + 1) + c i * S (i + 2) = 0) (hW : Y 0 * Z 1 - Y 1 * Z 0 ≠ 0) :
    ∃ a b : F, ∀ i, S i = a * Y i + b * Z i := by
  set W := Y 0 * Z 1 - Y 1 * Z 0
  refine ⟨(S 0 * Z 1 - S 1 * Z 0) / W, (Y 0 * S 1 - Y 1 * S 0) / W, fun i ↦ ?_⟩
  set a := (S 0 * Z 1 - S 1 * Z 0) / W
  set b := (Y 0 * S 1 - Y 1 * S 0) / W
  have h := rec2_eq_zero hc (D := fun i ↦ S i - (a * Y i + b * Z i))
    (fun i ↦ by linear_combination hS i - a * hY i - b * hZ i) ?_ ?_ i
  · exact sub_eq_zero.mp h
  · simp only [a, b]; field_simp; ring
  · simp only [a, b]; field_simp; ring

end Rec

/-! ### A bound for slowly perturbed recurrences -/

theorem sum_range_geometric_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (i : ℕ) :
    ∑ k ∈ range i, r ^ k ≤ 1 / (1 - r) := by
  rw [one_div, ← tsum_geometric_of_lt_one hr0 hr]
  exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ (fun k _ ↦ pow_nonneg hr0 k)

/-- If `0 ≤ a_{i+2} ≤ max(1, a_{i+1}) + rⁱ(a_{i+1} + a_i + 1)` with `0 ≤ r < 1`, then `a` is
bounded. -/
theorem bounded_of_rec_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (a : ℕ → ℝ)
    (h : ∀ i, a (i + 2) ≤ max 1 (a (i + 1)) + r ^ i * (a (i + 1) + a i + 1)) :
    ∃ C, ∀ i, a i ≤ C := by
  set M : ℕ → ℝ := fun i ↦ max 1 (max (a i) (a (i + 1)))
  have hM1 : ∀ i, 1 ≤ M i := fun i ↦ le_max_left _ _
  have step : ∀ i, M (i + 1) ≤ (1 + 3 * r ^ i) * M i := fun i ↦ by
    have hri : 0 ≤ r ^ i := pow_nonneg hr0 i
    have ha0 : a i ≤ M i := (le_max_left _ _).trans (le_max_right _ _)
    have ha1 : a (i + 1) ≤ M i := (le_max_right _ _).trans (le_max_right _ _)
    have h1 := hM1 i
    have hx : M i ≤ (1 + 3 * r ^ i) * M i := by nlinarith
    refine max_le (h1.trans hx) (max_le (ha1.trans hx) ((h i).trans ?_))
    have : max 1 (a (i + 1)) ≤ M i := max_le h1 ha1
    have : a (i + 1) + a i + 1 ≤ 3 * M i := by linarith
    nlinarith
  have hexp : ∀ i, M i ≤ M 0 * Real.exp (3 * ∑ k ∈ range i, r ^ k) := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (step i).trans ?_
      rw [sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      have h3 : 1 + 3 * r ^ i ≤ Real.exp (3 * r ^ i) := by
        linarith [Real.add_one_le_exp (3 * r ^ i)]
      have h0 : 0 ≤ M i := (zero_le_one).trans (hM1 i)
      have hp : 0 < 1 + 3 * r ^ i := by positivity
      calc (1 + 3 * r ^ i) * M i ≤ (1 + 3 * r ^ i) * (M 0 * Real.exp (3 * ∑ k ∈ range i, r ^ k)) :=
            mul_le_mul_of_nonneg_left ih hp.le
        _ ≤ Real.exp (3 * r ^ i) * (M 0 * Real.exp (3 * ∑ k ∈ range i, r ^ k)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
  refine ⟨M 0 * Real.exp (3 * (1 / (1 - r))), fun i ↦ ?_⟩
  refine ((le_max_left _ _).trans (le_max_right _ _) : a i ≤ M i).trans ((hexp i).trans ?_)
  have h0 : 0 ≤ M 0 := (zero_le_one).trans (hM1 0)
  gcongr
  exact sum_range_geometric_le hr0 hr i


end QSeries.Analytic
