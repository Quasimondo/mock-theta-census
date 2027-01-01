module

public import QSeries.Analytic.ConvExp
import Mathlib.Tactic

/-!
# Absolute convergence of the Laplace transform of a convolution exponential

For a kernel `K` with `x ↦ K(u, x)` continuous on `ℝ` and `‖K(u, x)‖ ≤ c`, and `Re ξ > 0`, the
integrand `e^{−ξx}·convExp K (u, x)` of `laplace_convExp` is integrable on `(0, ∞)`
(`integrableOn_laplace_convExp`): it is the pointwise sum of the continuous terms
`e^{−ξx}K^{∗(n+1)}(u, x)/(n + 1)!` and is bounded by `c·e^{2c/Re ξ}·e^{−Re ξ·x/2}`
(`norm_convExp_le` and `2√(cx) ≤ Re ξ·x/2 + 2c/Re ξ`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

lemma hasSum_convExp_real {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c) (x : ℝ) :
    HasSum (fun n : ℕ ↦ convPowR K u n x / ((n + 1).factorial : ℂ)) (convExp K (u, (x : ℂ))) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb 0)
  have hs : Summable fun n : ℕ ↦ c * ((c * |x|) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial (c * |x|)).mul_left c
  have hsum : Summable fun n : ℕ ↦ convPowR K u n x / ((n + 1).factorial : ℂ) := by
    refine Summable.of_norm_bounded hs fun n ↦ ?_
    rw [norm_div, norm_natCast]
    have h := norm_convPowR_le hb n x
    have hf : (1 : ℝ) ≤ (n + 1).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    calc ‖convPowR K u n x‖ / ((n + 1).factorial : ℝ) ≤ ‖convPowR K u n x‖ :=
          div_le_self (norm_nonneg _) hf
      _ ≤ c ^ (n + 1) * |x| ^ n / n.factorial := h
      _ = c * ((c * |x|) ^ n / n.factorial) := by rw [mul_pow, pow_succ]; ring
  have e : convExp K (u, (x : ℂ)) = ∑' n : ℕ, convPowR K u n x / ((n + 1).factorial : ℂ) := rfl
  rw [e]
  exact hsum.hasSum

/-- **Absolute convergence** of `∫₀^∞ e^{−ξx}·convExp K (u, x) dx` for `Re ξ > 0`. -/
theorem integrableOn_laplace_convExp {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hK : Continuous fun x : ℝ ↦ K (u, (x : ℂ))) (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c)
    {ξ : ℂ} (hξ : 0 < ξ.re) :
    IntegrableOn (fun x : ℝ ↦ cexp (-ξ * x) * convExp K (u, (x : ℂ))) (Ioi 0) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb 0)
  set κ := ξ.re
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ convExp K (u, (x : ℂ)))
      (volume.restrict (Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N x ↦ ∑ n ∈ Finset.range N, convPowR K u n x / ((n + 1).factorial : ℂ))
      (fun N ↦ ?_) (ae_of_all _ fun x ↦ (hasSum_convExp_real hb x).tendsto_sum_nat)
    exact (continuous_finsetSum _ fun n _ ↦
      (continuous_convPowR hK n).div_const _).aestronglyMeasurable
  have hint : IntegrableOn (fun x : ℝ ↦ c * Real.exp (2 * c / κ) * Real.exp (-(κ / 2) * x))
      (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
  refine hint.mono' (((by fun_prop : Continuous fun x : ℝ ↦ cexp (-ξ * x)).aestronglyMeasurable).mul
    hmeas) ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_))
  have hx : 0 < x := hx
  rw [norm_mul, convExp_norm_cexp_neg_mul]
  have hE : ‖convExp K (u, (x : ℂ))‖ ≤ c * Real.exp (2 * √(c * ‖(x : ℂ)‖)) := by
    refine norm_convExp_le fun t _ ↦ ?_
    rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; rfl]
    exact hb _
  rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at hE
  have hsq : 2 * √(c * x) ≤ κ / 2 * x + 2 * c / κ := by
    have h1 : 0 ≤ (√(κ / 2 * x) - √(2 * c / κ)) ^ 2 := sq_nonneg _
    have h2 : √(κ / 2 * x) * √(2 * c / κ) = √(c * x) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    have h3 := Real.sq_sqrt (show 0 ≤ κ / 2 * x by positivity)
    have h4 := Real.sq_sqrt (show 0 ≤ 2 * c / κ by positivity)
    nlinarith
  calc Real.exp (-κ * x) * ‖convExp K (u, (x : ℂ))‖
      ≤ Real.exp (-κ * x) * (c * Real.exp (2 * √(c * x))) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ ≤ Real.exp (-κ * x) * (c * Real.exp (κ / 2 * x + 2 * c / κ)) := by gcongr
    _ = c * Real.exp (2 * c / κ) * Real.exp (-(κ / 2) * x) := by
        rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf

end QSeries.Analytic
