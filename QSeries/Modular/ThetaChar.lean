module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic

/-!
# The odd Jacobi theta function and theta functions with characteristics

`oddTheta z τ = ϑ(z, τ) = Σ_{n∈ℤ} exp(πi(n + ½)²τ + 2πi(n + ½)(z + ½))` is the odd Jacobi theta
function (`ϑ = −θ₁` in the notation of Whittaker–Watson), written through Mathlib's
`jacobiTheta₂`. We prove

* `oddTheta_neg`, `oddTheta_add_one`, `oddTheta_add_tau`: `ϑ(−z) = −ϑ(z)`, `ϑ(z + 1) = −ϑ(z)`,
  `ϑ(z + τ) = −e^{−πiτ − 2πiz}ϑ(z)`;
* `oddTheta_T`, `oddTheta_S`: `ϑ(z, τ + 1) = e^{πi/4}ϑ(z, τ)` and
  `ϑ(z/τ, −1/τ) = −i(−iτ)^{1/2} e^{πiz²/τ} ϑ(z, τ)` (from Mathlib's functional equation of
  `jacobiTheta₂`, i.e. Poisson summation).

`thetaChar a b τ = e^{πi(ab + a²τ)} ϑ(aτ + b, τ)` is the theta function with characteristic
`(a, b)` in the normalisation in which `SL₂(ℤ)` acts on characteristics by `(a, b) ↦ (a, b)γ`
without phases (`QSeries.Modular.ThetaTransform`); up to an explicit factor it is
`Σ_n exp(πi(n + a + ½)²τ + 2πi(n + a + ½)(b + ½))`. Its integer shifts are
`thetaChar_add_int`.
-/

@[expose] public section

open Complex Real

noncomputable section

namespace QSeries.Modular

/-- The odd Jacobi theta function `ϑ(z, τ) = Σ_n exp(πi(n + ½)²τ + 2πi(n + ½)(z + ½))`,
written as `e^{πiτ/4 + πi(z + ½)} · jacobiTheta₂(z + ½ + τ/2, τ)`. -/
def oddTheta (z τ : ℂ) : ℂ :=
  cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ

/-- The theta function with characteristic `(a, b)`: `e^{πi(ab + a²τ)} ϑ(aτ + b, τ)`. -/
def thetaChar (a b τ : ℂ) : ℂ := cexp (π * I * (a * b + a ^ 2 * τ)) * oddTheta (a * τ + b) τ

lemma cexp_pi_I : cexp (π * I) = -1 := by simp

lemma neg_cexp (x : ℂ) : -cexp x = cexp (x + π * I) := by rw [Complex.exp_add, cexp_pi_I]; ring

lemma neg_cexp' (x : ℂ) : -cexp x = cexp (x - π * I) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, cexp_pi_I]; ring

lemma cexp_add_int_mul (x : ℂ) (k : ℤ) : cexp (x + k * (2 * π * I)) = cexp x := by
  rw [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma neg_I_eq : -I = cexp (-(π * I / 2)) := by
  rw [Complex.exp_neg, show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `θ(u, τ + 1) = θ(u + ½, τ)` for Mathlib's `jacobiTheta₂`. -/
lemma jacobiTheta₂_add_one_right (u τ : ℂ) :
    jacobiTheta₂ u (τ + 1) = jacobiTheta₂ (u + 1 / 2) τ := by
  refine tsum_congr fun n ↦ ?_
  simp only [jacobiTheta₂_term]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, n ^ 2 = n + 2 * k :=
    ⟨n * (n - 1) / 2, by
      have := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
      linarith⟩
  have e : (2 * π * I * n * u + π * I * n ^ 2 * (τ + 1) : ℂ) =
      2 * π * I * n * (u + 1 / 2) + π * I * n ^ 2 * τ + k * (2 * π * I) := by
    have : ((n : ℂ)) ^ 2 = n + 2 * k := by exact_mod_cast hk
    linear_combination (π * I) * this
  rw [e, cexp_add_int_mul]

lemma oddTheta_add_one (z τ : ℂ) : oddTheta (z + 1) τ = -oddTheta z τ := by
  rw [oddTheta, oddTheta, show z + 1 + 1 / 2 + τ / 2 = z + 1 / 2 + τ / 2 + 1 by ring,
    jacobiTheta₂_add_left, neg_mul_eq_neg_mul, neg_cexp]
  congr 2; ring

lemma oddTheta_add_tau (z τ : ℂ) :
    oddTheta (z + τ) τ = -cexp (-π * I * τ - 2 * π * I * z) * oddTheta z τ := by
  rw [oddTheta, oddTheta, show z + τ + 1 / 2 + τ / 2 = z + 1 / 2 + τ / 2 + τ by ring,
    jacobiTheta₂_add_left', ← mul_assoc, ← mul_assoc, ← Complex.exp_add, neg_cexp',
    ← Complex.exp_add]
  congr 2; ring

lemma oddTheta_neg (z τ : ℂ) : oddTheta (-z) τ = -oddTheta z τ := by
  have h := jacobiTheta₂_add_left' (z + 1 / 2 + τ / 2 - τ) τ
  rw [show z + 1 / 2 + τ / 2 - τ + τ = z + 1 / 2 + τ / 2 by ring] at h
  have h2 : jacobiTheta₂ (-z + 1 / 2 + τ / 2) τ = jacobiTheta₂ (z + 1 / 2 + τ / 2 - τ) τ := by
    rw [← jacobiTheta₂_neg_left, show -(-z + 1 / 2 + τ / 2) = z + 1 / 2 + τ / 2 - τ - 1 by ring,
      ← jacobiTheta₂_add_left, sub_add_cancel]
  rw [oddTheta, oddTheta, h2, h, ← mul_assoc, ← Complex.exp_add, neg_mul_eq_neg_mul, neg_cexp]
  congr 2; ring

lemma oddTheta_zero (τ : ℂ) : oddTheta 0 τ = 0 := by
  have := oddTheta_neg 0 τ
  rw [neg_zero] at this
  linear_combination this / 2

/-- `ϑ(z, τ + 1) = e^{πi/4} ϑ(z, τ)`. -/
lemma oddTheta_T (z τ : ℂ) : oddTheta z (τ + 1) = cexp (π * I / 4) * oddTheta z τ := by
  rw [oddTheta, oddTheta, jacobiTheta₂_add_one_right,
    show z + 1 / 2 + (τ + 1) / 2 + 1 / 2 = z + 1 / 2 + τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- `ϑ(z/τ, −1/τ) = −i(−iτ)^{1/2} e^{πiz²/τ} ϑ(z, τ)` (`τ ≠ 0`). -/
lemma oddTheta_S (z : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    oddTheta (z / τ) (-1 / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * oddTheta z τ := by
  set u := z + τ / 2 - 1 / 2 with hu
  have hFE := jacobiTheta₂_functional_equation u τ
  have hu1 : jacobiTheta₂ u τ = jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by
    rw [← jacobiTheta₂_add_left, hu]; ring_nf
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hτ (by simpa using h.1)
  have harg : z / τ + 1 / 2 + -1 / τ / 2 = u / τ := by rw [hu]; field_simp; ring
  rw [oddTheta, oddTheta, harg]
  have hE : cexp (π * I * u ^ 2 / τ) * cexp (-π * I * u ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have key : jacobiTheta₂ (u / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * jacobiTheta₂ u τ := by
    rw [hFE, show (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) *
        (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * u ^ 2 / τ) * jacobiTheta₂ (u / τ) (-1 / τ)) =
        ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
          (cexp (π * I * u ^ 2 / τ) * cexp (-π * I * u ^ 2 / τ)) *
          jacobiTheta₂ (u / τ) (-1 / τ) by ring, mul_one_div_cancel hs, hE, one_mul, one_mul]
  rw [key, hu1]
  have hexp : cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) * cexp (π * I * u ^ 2 / τ) =
      -I * cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
    rw [neg_I_eq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [hu]; field_simp; ring
  linear_combination ((-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) * hexp

/-- `ϑ(z + k, τ) = e^{πik} ϑ(z, τ)` for `k ∈ ℤ`. -/
lemma oddTheta_add_intCast (z τ : ℂ) (k : ℤ) :
    oddTheta (z + k) τ = cexp (π * I * k) * oddTheta z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, oddTheta_add_one, ih, ← neg_mul, neg_cexp]
    congr 2; ring
  | pred k ih =>
    have h := oddTheta_add_one (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) τ
    rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by push_cast; ring,
      ih] at h
    rw [show oddTheta (z + ((-(k : ℤ) - 1 : ℤ) : ℂ)) τ =
      -(cexp (π * I * ((-(k : ℤ) : ℤ) : ℂ)) * oddTheta z τ) by rw [h]; ring, ← neg_mul, neg_cexp']
    congr 2; push_cast; ring

/-- `ϑ(z + kτ, τ) = e^{πik − πik²τ − 2πikz} ϑ(z, τ)` for `k ∈ ℤ`. -/
lemma oddTheta_add_intCast_mul (z τ : ℂ) (k : ℤ) :
    oddTheta (z + k * τ) τ = cexp (π * I * k - π * I * k ^ 2 * τ - 2 * π * I * k * z) *
      oddTheta z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show z + (k + 1) * τ = z + k * τ + τ by ring, oddTheta_add_tau, ih, ← mul_assoc,
      neg_mul, ← Complex.exp_add, neg_cexp]
    congr 2; ring
  | pred k ih =>
    have h := oddTheta_add_tau (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
    rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ + τ = z + ((-(k : ℤ) : ℤ) : ℂ) * τ by push_cast; ring,
      ih] at h
    have hne := Complex.exp_ne_zero (-π * I * τ - 2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ))
    have h' : oddTheta (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ =
        -(cexp (-π * I * τ - 2 * π * I * (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ)))⁻¹ *
        (cexp (π * I * ((-(k : ℤ) : ℤ) : ℂ) - π * I * ((-(k : ℤ) : ℤ) : ℂ) ^ 2 * τ -
          2 * π * I * ((-(k : ℤ) : ℤ) : ℂ) * z) * oddTheta z τ) := by
      rw [h]; field_simp
    rw [h', ← Complex.exp_neg, show ∀ a b c : ℂ, -a * (b * c) = -(a * b) * c from
      fun _ _ _ ↦ by ring, ← Complex.exp_add, neg_cexp']
    congr 2; push_cast; ring

/-- Integer shifts of the characteristic:
`Θ_{(a + λ, b + μ)} = e^{πi(μa − λb − λμ + λ + μ)} Θ_{(a, b)}`. -/
lemma thetaChar_add_int (a b τ : ℂ) (l m : ℤ) :
    thetaChar (a + l) (b + m) τ =
      cexp (π * I * (m * a - l * b - l * m + l + m)) * thetaChar a b τ := by
  rw [thetaChar, thetaChar, show (a + l) * τ + (b + m) = a * τ + b + m + l * τ by ring,
    oddTheta_add_intCast_mul, oddTheta_add_intCast, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← mul_assoc (cexp _), ← Complex.exp_add]
  congr 2; ring

end QSeries.Modular
