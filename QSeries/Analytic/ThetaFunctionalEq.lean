module

public import QSeries.Analytic.PeriodicLaurent
public import QSeries.Analytic.LaurentUnique
public import QSeries.Analytic.JacobiTripleProduct
import Mathlib.Tactic

/-!
# Holomorphic solutions of `D(y) = qy·D(qy)` on `ℂ ∖ {0}` are multiples of a theta function

For `q ∈ ℂ` with `0 < ‖q‖ < 1`: a function `D` holomorphic on `ℂ ∖ {0}` with `D(y) = qy·D(qy)`
for all `y ≠ 0` is `c·(q; q)∞(−qy; q)∞(−1/y; q)∞` for a constant `c`
(`eq_mul_jacobi_of_functionalEq`).

Proof: `w ↦ D(e^{2πiw})` is entire and `1`-periodic, so `D` is an absolutely convergent Laurent
series `Σ_{n∈ℤ} c_n yⁿ` on `ℂ ∖ {0}` (`periodicLaurent_hasSum`); the equation gives
`c_n = qⁿc_{n−1}` (uniqueness of Laurent coefficients on `|y| = 1`), so
`c_n = q^{n(n+1)/2}c₀`, and `Σ_n q^{n(n+1)/2}yⁿ` is Jacobi's triple product at `t = −qy`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Filter Topology QSeries.Identities
open scoped Real

lemma zChoose2_add_one_eq (m : ℤ) : zChoose2 (m + 1) = zChoose2 m + m := by
  have h1 := zChoose2_mul_two (m + 1)
  have h2 := zChoose2_mul_two m
  have : zChoose2 (m + 1) * 2 = (zChoose2 m + m) * 2 := by linear_combination h1 - h2
  linarith

/-- The Laurent coefficients of a function on `ℂ ∖ {0}` that is holomorphic there. -/
def laurentCoeffPunct (D : ℂ → ℂ) (n : ℤ) : ℂ :=
  periodicFourierCoeff 1 (fun w ↦ D (cexp (2 * π * I * w))) n

lemma differentiable_comp_exp {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D {0}ᶜ) :
    Differentiable ℂ (fun w ↦ D (cexp (2 * π * I * w))) := fun w ↦ by
  have h0 : cexp (2 * π * I * w) ∈ ({0}ᶜ : Set ℂ) := Complex.exp_ne_zero _
  exact ((hD _ h0).differentiableAt (isOpen_compl_singleton.mem_nhds h0)).comp w
    ((differentiableAt_id.const_mul _).cexp)

lemma periodic_comp_exp (D : ℂ → ℂ) (w : ℂ) :
    D (cexp (2 * π * I * (w + 1))) = D (cexp (2 * π * I * w)) := by
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A function holomorphic on `ℂ ∖ {0}` is the sum of its Laurent series there. -/
theorem hasSum_laurentCoeffPunct {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D {0}ᶜ) {y : ℂ}
    (hy : y ≠ 0) : HasSum (fun n : ℤ ↦ laurentCoeffPunct D n * y ^ n) (D y) := by
  have h := periodicLaurent_hasSum (differentiable_comp_exp hD) (periodic_comp_exp D)
    (Complex.log y / (2 * π * I))
  have e : 2 * π * I * (Complex.log y / (2 * π * I)) = Complex.log y := by
    field_simp
  simp only [e, Complex.exp_log hy] at h
  exact h

/-- The Laurent series converges absolutely on every circle. -/
theorem summable_laurentCoeffPunct {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D {0}ᶜ) {r : ℝ}
    (hr : 0 < r) : Summable fun n : ℤ ↦ ‖laurentCoeffPunct D n‖ * r ^ n :=
  periodicLaurent_summable (differentiable_comp_exp hD) (periodic_comp_exp D) hr

/-- **The functional equation of a theta function.** For `0 < ‖q‖ < 1`, a function `D`
holomorphic on `ℂ ∖ {0}` with `D(y) = qy·D(qy)` for all `y ≠ 0` is
`D(y) = c·(q; q)∞(−qy; q)∞(−1/y; q)∞`, with `c` the constant Laurent coefficient of `D`. -/
theorem eq_mul_jacobi_of_functionalEq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D {0}ᶜ) (hfe : ∀ y : ℂ, y ≠ 0 → D y = q * y * D (q * y))
    {y : ℂ} (hy : y ≠ 0) :
    D y = laurentCoeffPunct D 0 *
      (qPochhammerInf q q * qPochhammerInf (-q * y) q * qPochhammerInf (-1 / y) q) := by
  set c := laurentCoeffPunct D with hc
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  -- the recursion of the coefficients
  have hrec : ∀ n : ℤ, c n = c (n - 1) * q ^ n := by
    intro n
    refine laurent_coeff_eq (a := c) (b := fun n ↦ c (n - 1) * q ^ n) one_pos ?_ ?_ ?_ n
    · exact summable_laurentCoeffPunct hD one_pos
    · have hs := (summable_laurentCoeffPunct hD hqn).mul_left ‖q‖
      have hs' := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs
      refine hs'.congr fun i ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply, one_zpow, mul_one, norm_mul,
        norm_zpow]
      rw [show i = (i - 1) + 1 by ring, zpow_add₀ hqn.ne', zpow_one]
      simp only [sub_add_cancel]; ring
    · intro z hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hz
      refine ⟨D z, hasSum_laurentCoeffPunct hD hz0, ?_⟩
      have h1 := hasSum_laurentCoeffPunct hD (mul_ne_zero hq0 hz0)
      have h2 := (h1.mul_left (q * z)).congr_fun (fun n ↦ by rfl)
      rw [← hfe z hz0] at h2
      have h3 := (Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h2
      refine h3.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [show n = (n - 1) + 1 by ring, zpow_add₀ hq0, zpow_add₀ hz0, mul_zpow]
      simp only [sub_add_cancel, zpow_one]; ring
  -- closed form of the coefficients
  have hcl : ∀ n : ℤ, c n = c 0 * q ^ zChoose2 (n + 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [zChoose2]
    | succ m ih =>
      rw [hrec (m + 1), add_sub_cancel_right, ih, zChoose2_add_one_eq ((m : ℤ) + 1),
        zpow_add₀ hq0 (zChoose2 ((m : ℤ) + 1)), mul_assoc]
    | pred m ih =>
      have h := hrec (-(m : ℤ))
      rw [ih, zChoose2_add_one_eq (-(m : ℤ)), zpow_add₀ hq0 (zChoose2 (-(m : ℤ)))] at h
      have hqm : q ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
      have : c (-(m : ℤ) - 1) * q ^ (-(m : ℤ)) =
          c 0 * q ^ zChoose2 (-(m : ℤ)) * q ^ (-(m : ℤ)) := by
        rw [← h]; ring
      exact mul_right_cancel₀ hqm this
  -- Jacobi's triple product
  have hty : -q * y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) hy
  have hJ := (hasSum_jacobi_triple hq0 hq hty).mul_left (c 0)
  have e : q / (-q * y) = -1 / y := by field_simp
  rw [e] at hJ
  refine (hasSum_laurentCoeffPunct hD hy).unique (hJ.congr_fun fun n ↦ ?_)
  change c n * y ^ n = _
  rw [hcl n, zChoose2_add_one_eq, zpow_add₀ hq0, mul_zpow]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    exact Even.neg_one_zpow ⟨n, rfl⟩
  rw [show -q = (-1) * q by ring, mul_zpow]
  linear_combination (-(c 0 * q ^ zChoose2 n * q ^ n * y ^ n)) * h1

end QSeries.Analytic
