module

public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.InvQPochhammerPF
import Mathlib.Tactic

/-!
# The derivative of `(a; q)_∞` in `a`

For `q ∈ ℂ` with `‖q‖ < 1` and `a ∉ {q^{−i} : i ≥ 0}`:

`d/da (a; q)_∞ = −(a; q)_∞·Σ_{i ≥ 0} qⁱ/(1 − aqⁱ)` (`hasDerivAt_qPochhammerInf`),

the logarithmic derivative of the product, term by term. The proof does not differentiate the
product: `P(a) = (a; q)_∞` is entire (`differentiable_qPochhammerInf`) with
`P(a) = (1 − a)·P(aq)`, so `P′(a) = −P(aq) + (1 − a)·q·P′(aq)`, and `n` steps give
`P′(a) = −P(a)·Σ_{i<n} qⁱ/(1 − aqⁱ) + (a; q)_n·qⁿ·P′(aqⁿ)`; the last term tends to `0`.

Not covered: the derivative at the zeros `a = q^{−i}` (for it see
`hasDerivAt_qPochhammerInf_zero` in `QSeries.Analytic.QPochhammerLower`), and the derivative
in `q`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset

variable {q : ℂ}

/-- `Σ_{i ≥ 0} qⁱ/(1 − aqⁱ)` converges absolutely for `‖q‖ < 1` and `aqⁱ ≠ 1` for all `i`. -/
theorem summable_pow_div_one_sub_mul_pow (hq : ‖q‖ < 1) {a : ℂ} (ha : ∀ i : ℕ, a * q ^ i ≠ 1) :
    Summable fun i : ℕ ↦ q ^ i / (1 - a * q ^ i) := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_mul_pow hq ha
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const c) fun i ↦ ?_
  rw [norm_div, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) hc (h i)

/-- **The derivative of `(a; q)_∞` in `a`**: for `‖q‖ < 1` and `a ∉ {q^{−i} : i ≥ 0}`,
`d/da (a; q)_∞ = −(a; q)_∞·Σ_{i ≥ 0} qⁱ/(1 − aqⁱ)`. -/
theorem hasDerivAt_qPochhammerInf (hq : ‖q‖ < 1) {a : ℂ} (ha : ∀ i : ℕ, a * q ^ i ≠ 1) :
    HasDerivAt (fun a ↦ qPochhammerInf a q)
      (-(qPochhammerInf a q * ∑' i : ℕ, q ^ i / (1 - a * q ^ i))) a := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ → ℂ, P = fun a ↦ qPochhammerInf a q := ⟨_, rfl⟩
  have hP : Differentiable ℂ P := hPdef ▸ differentiable_qPochhammerInf hq
  have hfe : ∀ y : ℂ, P y = (1 - y) * P (y * q) := fun y ↦ by
    rw [hPdef]; exact qPochhammerInf_eq_one_sub_mul y hq
  have hsplit : ∀ n : ℕ, P a = qPochhammer a q n * P (a * q ^ n) := fun n ↦ by
    rw [hPdef]; exact qPochhammerInf_eq_qPochhammer_mul a hq n
  have t2 : Tendsto (fun n ↦ qPochhammer a q n) atTop (𝓝 (P a)) := by
    rw [hPdef]; exact tendsto_qPochhammer_qPochhammerInf a hq
  have hPa : qPochhammerInf a q = P a := by rw [hPdef]
  rw [← hPdef, hPa]
  clear hPdef hPa
  have hstep : ∀ x : ℂ, deriv P x = -P (x * q) + (1 - x) * (q * deriv P (x * q)) := fun x ↦ by
    have h0 : HasDerivAt (fun y : ℂ ↦ P (y * q)) (deriv P (x * q) * (1 * q)) x := by
      have := (hP (x * q)).hasDerivAt.comp x ((hasDerivAt_id' x).mul_const q)
      simpa [Function.comp_def] using this
    have h1 := ((hasDerivAt_id' x).const_sub 1).fun_mul h0
    have h3 : HasDerivAt P _ x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hfe y)
    rw [h3.deriv]
    ring
  have hind : ∀ n : ℕ, deriv P a = -(P a * ∑ i ∈ range n, q ^ i / (1 - a * q ^ i)) +
      qPochhammer a q n * q ^ n * deriv P (a * q ^ n) := by
    intro n
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      have hne : 1 - a * q ^ n ≠ 0 := sub_ne_zero.mpr (ha n).symm
      have hQ : qPochhammer a q (n + 1) = qPochhammer a q n * (1 - a * q ^ n) := by
        rw [qPochhammer, prod_range_succ, ← qPochhammer]
      have h1 := hsplit (n + 1)
      rw [hQ] at h1
      rw [ih, hstep (a * q ^ n), sum_range_succ, hQ, show a * q ^ n * q = a * q ^ (n + 1) by ring,
        h1]
      generalize P (a * q ^ (n + 1)) = p1
      generalize deriv P (a * q ^ (n + 1)) = d1
      generalize qPochhammer a q n = Qn
      generalize ∑ i ∈ range n, q ^ i / (1 - a * q ^ i) = S
      field_simp
      ring
  have hsum := summable_pow_div_one_sub_mul_pow hq ha
  have t1 := hsum.hasSum.tendsto_sum_nat
  have t3 : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hcont : Continuous (deriv P) := (hP.contDiff (n := 1)).continuous_deriv le_rfl
  have t4 : Tendsto (fun n : ℕ ↦ deriv P (a * q ^ n)) atTop (𝓝 (deriv P (a * 0))) :=
    (hcont.tendsto _).comp (t3.const_mul a)
  have t5 := ((t1.const_mul (P a)).neg).add ((t2.mul t3).mul t4)
  have key : deriv P a = -(P a * ∑' i : ℕ, q ^ i / (1 - a * q ^ i)) +
      P a * 0 * deriv P (a * 0) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr hind) t5
  have := (hP a).hasDerivAt
  rw [key, mul_zero, zero_mul, add_zero] at this
  exact this

end QSeries.Analytic
