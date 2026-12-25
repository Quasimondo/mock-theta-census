module

public import QSeries.Analytic.TaylorExp
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Rationality of the Taylor coefficients of polynomials in `e^{cw}`

For `c ∈ ℂ`, `ratSer c : ℚ⟦X⟧ →+* ℂ⟦X⟧` sends `Σ rₘXᵐ` to `Σ cᵐrₘXᵐ`; its range is the subring
of series whose `m`-th coefficient lies in `cᵐ·ℚ` (`mem_range_ratSer_iff`). The Taylor series at
`0` of `e^{crw}` (`r ∈ ℚ`, `taylorSer_cexp_rat_mem`) and of `P(e^{cw})` for `P ∈ ℤ[X]`
(`taylorSer_aeval_cexp_mem`) lie in it. For `P = Σ_{(a,m) ∈ l} a·Xᵐ` (`intMonoSum l`) the
coefficient of `wᵏ` in `T(e^{cκw})·T(P(e^{cw}))` is `cᵏ/k!·Σ a·(κ + m)ᵏ`
(`coeff_cexp_mul_taylorSer_intMonoSum`).
-/

@[expose] public section

namespace QSeries.Analytic

open PowerSeries

noncomputable section

/-- `Σ rₘXᵐ ↦ Σ cᵐrₘXᵐ`. -/
def ratSer (c : ℂ) : PowerSeries ℚ →+* PowerSeries ℂ :=
  (rescale c).comp (map (algebraMap ℚ ℂ))

lemma coeff_ratSer (c : ℂ) (s : PowerSeries ℚ) (m : ℕ) :
    coeff m (ratSer c s) = c ^ m * ((coeff m s : ℚ) : ℂ) := by
  simp [ratSer, coeff_rescale, coeff_map]

/-- The range of `ratSer c`: series whose `m`-th coefficient lies in `cᵐ·ℚ`. -/
lemma mem_range_ratSer_iff (c : ℂ) (s : PowerSeries ℂ) :
    s ∈ (ratSer c).range ↔ ∀ m, ∃ r : ℚ, coeff m s = c ^ m * r := by
  constructor
  · rintro ⟨t, rfl⟩ m
    exact ⟨(coeff m t : ℚ), coeff_ratSer c t m⟩
  · intro h
    choose r hr using h
    refine ⟨PowerSeries.mk r, ?_⟩
    ext m
    rw [coeff_ratSer, coeff_mk, hr]

/-- `T(e^{crw}) ∈ ratSer c` for `r ∈ ℚ`. -/
lemma taylorSer_cexp_rat_mem (c : ℂ) (r : ℚ) :
    taylorSer (fun w ↦ Complex.exp (c * r * w)) ∈ (ratSer c).range := by
  rw [mem_range_ratSer_iff]
  intro m
  refine ⟨r ^ m / m.factorial, ?_⟩
  rw [coeff_taylorSer, taylorCoeff_cexp_const_mul]
  push_cast
  ring

/-- `T(P(e^{cw})) ∈ ratSer c` for `P ∈ ℤ[X]`. -/
lemma taylorSer_aeval_cexp_mem (c : ℂ) (P : Polynomial ℤ) :
    taylorSer (fun w ↦ Polynomial.aeval (Complex.exp (c * w)) P) ∈ (ratSer c).range := by
  have h : (fun w ↦ Polynomial.aeval (Complex.exp (c * w)) P) =
      fun w ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i : ℂ) * Complex.exp (c * ((i : ℕ) : ℚ) * w) := by
    funext w
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h, taylorSer_sum (F := fun i w ↦ (P.coeff i : ℂ) * Complex.exp (c * ((i : ℕ) : ℚ) * w))
    _ fun i _ ↦ (analyticAt_const.mul (by fun_prop))]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  rw [taylorSer_const_mul _ (by fun_prop)]
  refine Subring.mul_mem _ ⟨C (P.coeff i : ℚ), ?_⟩ (taylorSer_cexp_rat_mem c i)
  ext m
  rw [coeff_ratSer, coeff_C, coeff_C]
  split_ifs with hm
  · subst hm; simp
  · simp

/-- `Σ_{(a,m) ∈ l} a·Xᵐ`. -/
def intMonoSum (l : List (ℤ × ℕ)) : Polynomial ℤ :=
  (l.map fun p ↦ Polynomial.C p.1 * Polynomial.X ^ p.2).sum

lemma intMonoSum_append (l₁ l₂ : List (ℤ × ℕ)) :
    intMonoSum (l₁ ++ l₂) = intMonoSum l₁ + intMonoSum l₂ := by
  simp [intMonoSum]

/-- `[wᵏ] T(e^{cκw})·T(P(e^{cw})) = cᵏ/k!·Σ_{(a,m)} a·(κ + m)ᵏ` for `P = intMonoSum l`. -/
lemma coeff_cexp_mul_taylorSer_intMonoSum (c κ : ℂ) (l : List (ℤ × ℕ)) (k : ℕ) :
    coeff k (taylorSer (fun w ↦ Complex.exp (c * κ * w)) *
        taylorSer (fun w ↦ Polynomial.aeval (Complex.exp (c * w)) (intMonoSum l))) =
      c ^ k / k.factorial * (l.map fun p ↦ (p.1 : ℂ) * (κ + p.2) ^ k).sum := by
  induction l with
  | nil =>
    simp [intMonoSum, taylorSer_const]
  | cons p l ih =>
    have he : (fun w ↦ Polynomial.aeval (Complex.exp (c * w)) (intMonoSum (p :: l))) =
        fun w ↦ (p.1 : ℂ) * Complex.exp (c * p.2 * w) +
          Polynomial.aeval (Complex.exp (c * w)) (intMonoSum l) := by
      funext w
      change Polynomial.aeval _ (Polynomial.C p.1 * Polynomial.X ^ p.2 + intMonoSum l) = _
      rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, algebraMap_int_eq,
        eq_intCast, ← Complex.exp_nat_mul]
      ring_nf
    have hP : AnalyticAt ℂ (fun w ↦ Polynomial.aeval (Complex.exp (c * w)) (intMonoSum l)) 0 := by
      exact (((intMonoSum l).differentiable_aeval (𝕜 := ℂ)).comp (by fun_prop :
        Differentiable ℂ fun w : ℂ ↦ Complex.exp (c * w))).analyticAt 0
    rw [he, taylorSer_add (f := fun w ↦ (p.1 : ℂ) * Complex.exp (c * p.2 * w))
      (analyticAt_const.mul (by fun_prop)) hP, mul_add, map_add, ih,
      taylorSer_const_mul _ (by fun_prop), ← mul_assoc, mul_comm _ (C _), mul_assoc,
      ← taylorSer_mul (by fun_prop) (by fun_prop)]
    have hx : (fun w ↦ Complex.exp (c * κ * w) * Complex.exp (c * p.2 * w)) =
        fun w ↦ Complex.exp (c * (κ + p.2) * w) := by
      funext w; rw [← Complex.exp_add]; ring_nf
    rw [hx, coeff_C_mul, coeff_taylorSer, taylorCoeff_cexp_const_mul, List.map_cons,
      List.sum_cons, mul_pow]
    ring

end

end QSeries.Analytic
