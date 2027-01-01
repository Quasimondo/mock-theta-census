module

public import QSeries.Analytic.OddRootRadial
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# The logarithmic derivative of `Π_{l<m}(1 + xη^l) = 1 + x^m`

For a primitive `m`-th root of unity `η`, `m` odd, and `1 + xη^l ≠ 0` for all `l`:
`Σ_{l<m} xη^l/(1 + xη^l) = m·x^m/(1 + x^m)` (`sum_mul_div_one_add_mul_pow`), the logarithmic
derivative of `prod_one_add_mul_pow`.
-/

@[expose] public section

open Finset

namespace QSeries.Analytic

/-- `Σ_{l<m} xη^l/(1 + xη^l) = m·x^m/(1 + x^m)` for a primitive `m`-th root `η`, `m` odd. -/
theorem sum_mul_div_one_add_mul_pow {η : ℂ} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm : Odd m)
    {x : ℂ} (hx : ∀ l : ℕ, 1 + x * η ^ l ≠ 0) :
    ∑ l ∈ range m, x * η ^ l / (1 + x * η ^ l) = m * x ^ m / (1 + x ^ m) := by
  classical
  have hm0 := hm.pos
  have hp : ∀ y : ℂ, ∏ l ∈ range m, (1 + y * η ^ l) = 1 + y ^ m := prod_one_add_mul_pow hη hm
  have hd1 := HasDerivAt.fun_finsetProd (u := range m) (f := fun l y ↦ 1 + y * η ^ l)
    (f' := fun l ↦ η ^ l) (x := x) fun l _ ↦ by
      simpa using ((hasDerivAt_id x).mul_const (η ^ l)).const_add 1
  have hd2 : HasDerivAt (fun y : ℂ ↦ 1 + y ^ m) (m * x ^ (m - 1)) x := by
    simpa using (hasDerivAt_pow m x).const_add 1
  have heq : (fun y : ℂ ↦ ∏ l ∈ range m, (1 + y * η ^ l)) = fun y ↦ 1 + y ^ m := funext hp
  rw [heq] at hd1
  have hu := hd1.unique hd2
  have hP : 1 + x ^ m ≠ 0 := by rw [← hp]; exact prod_ne_zero_iff.2 fun l _ ↦ hx l
  have hterm : ∀ l ∈ range m, x * η ^ l / (1 + x * η ^ l) =
      x * ((∏ j ∈ (range m).erase l, (1 + x * η ^ j)) • η ^ l) / (1 + x ^ m) := by
    intro l hl
    rw [← hp, ← Finset.mul_prod_erase _ _ hl, smul_eq_mul]
    have h1 := hx l
    have h2 : ∏ j ∈ (range m).erase l, (1 + x * η ^ j) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ ↦ hx j
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum, hu]
  congr 1
  rw [← mul_assoc, mul_comm x, mul_assoc, ← pow_succ', Nat.sub_add_cancel hm0]

end QSeries.Analytic
