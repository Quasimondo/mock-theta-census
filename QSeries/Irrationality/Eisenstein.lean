module

public import QSeries.Irrationality.Pade
import Mathlib.Tactic

/-!
# The Eisenstein integers as a subring of `ℂ`

`eisensteinIntegers = ℤ[ω]` with `ω = (−1 + √3 i)/2`, as a `Subring ℂ`, and the fact that its
nonzero elements have norm at least `1` (`norm_ge_one`; the norm form `a² − ab + b²` is a positive
integer). This is the hypothesis `hO` of the criteria in `QSeries.Irrationality.Basic` and
`QSeries.Irrationality.Pade`, so for instance

  `irrational_and_exponentLE_of_pade eisensteinIntegers norm_ge_one …`

bounds the irrationality exponent of a real number approximated by Padé-type approximants with
coefficients in `ℤ[ω]` (as for the mock theta functions `χ`, `ρ` of order 3 at `q = 1/b`).

Source: the mock theta census formalisation (`MockTheta/IrrV243Crit.lean`).
-/

@[expose] public section

namespace QSeries.Irrationality.Eisenstein

/-- `ω = (−1 + √3 i)/2`. -/
noncomputable def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- `ω² = −1 − ω`. -/
lemma omega_sq : omega ^ 2 = -1 - omega := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega, pow_two] <;> nlinarith

/-- The Eisenstein integers `ℤ[ω] = {a + bω : a, b ∈ ℤ}` as a subring of `ℂ`. -/
noncomputable def eisensteinIntegers : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * omega}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast; linear_combination ((b : ℂ) * d) * omega_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

/-- Membership in `ℤ[ω]`. -/
lemma mem_eisensteinIntegers {z : ℂ} :
    z ∈ eisensteinIntegers ↔ ∃ a b : ℤ, z = a + b * omega := Iff.rfl

/-- `‖a + bω‖² = a² − ab + b²`. -/
lemma norm_sq (a b : ℤ) :
    ‖(a : ℂ) + b * omega‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [omega]
  nlinarith

/-- Nonzero Eisenstein integers have norm `≥ 1`. -/
lemma norm_ge_one : ∀ x ∈ eisensteinIntegers, x ≠ 0 → 1 ≤ ‖x‖ := by
  rintro _ ⟨a, b, rfl⟩ hx0
  have hn : 1 ≤ a ^ 2 - a * b + b ^ 2 := by
    by_contra h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 ≤ 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have ha : a = 0 := by subst hb; nlinarith
    exact hx0 (by simp [ha, hb])
  have h := norm_sq a b
  have h1 : (1 : ℝ) ≤ ‖(a : ℂ) + b * omega‖ ^ 2 := by rw [h]; exact_mod_cast hn
  nlinarith [norm_nonneg ((a : ℂ) + b * omega)]

end QSeries.Irrationality.Eisenstein
