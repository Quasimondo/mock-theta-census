module

public import MockTheta.N27Defs
import Mathlib.Tactic

/-!
# The rules (M1), (M2) of the Mordell integral `μ(c)` (v55 §1)

For `Im x < 0`, `μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds = ½·h(½ − c; −x)` (`n27_mu`),
`γ(c) = (ix)^{−1/2}e^{−πic²/x}` (`n27_gam`):

* `n27_mu_add_one` (M1): `μ(c) + μ(c + 1) = γ(c)`;
* `n27_mu_add_x` (M2): `μ(c + x) = Q^{1/2}·e^{−2πic}·μ(c) + i·Q^{3/8}·e^{−πic}`;
* `n27_mu_zero`, `n27_mu_one`: `μ(0) = μ(1) = ½·γ(0)`;
* `n27_differentiable_mu`: `μ` is entire.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch

variable {x : ℂ}

lemma n27_neg_im (hx : x.im < 0) : 0 < (-x).im := by simpa using hx

lemma n27_x_ne_zero (hx : x.im < 0) : x ≠ 0 := fun h ↦ by simp [h] at hx

/-- **(M1)** of v55 §1: `μ(c) + μ(c + 1) = γ(c)`. -/
theorem n27_mu_add_one (hx : x.im < 0) (c : ℂ) :
    n27_mu x c + n27_mu x (c + 1) = n27_gam x c := by
  have hx0 := n27_x_ne_zero hx
  have h := mordellH_add_one (-(1 / 2) - c) (n27_neg_im hx)
  have e1 : (-(1 / 2) - c + 1 : ℂ) = 1 / 2 - c := by ring
  have e2 : (1 / 2 - (c + 1) : ℂ) = -(1 / 2) - c := by ring
  have e3 : (-I * -x : ℂ) = I * x := by ring
  have e4 : π * I * (-(1 / 2) - c + 1 / 2) ^ 2 / -x = -(π * I * c ^ 2 / x) := by
    field_simp
    ring
  rw [e1, e3, e4] at h
  rw [n27_mu, n27_mu, e2, n27_gam, cpow_neg, ← mul_add, add_comm, h]
  ring

/-- **(M2)** of v55 §1: `μ(c + x) = Q^{1/2}·e^{−2πic}·μ(c) + i·Q^{3/8}·e^{−πic}`. -/
theorem n27_mu_add_x (hx : x.im < 0) (c : ℂ) :
    n27_mu x (c + x) =
      n27_Qp x (1 / 2) * cexp (-(2 * π * I * c)) * n27_mu x c +
        I * n27_Qp x (3 / 8) * cexp (-(π * I * c)) := by
  have h := mordellH_add_tau (1 / 2 - c) (n27_neg_im hx)
  have e1 : (1 / 2 - c + -x : ℂ) = 1 / 2 - (c + x) := by ring
  rw [e1] at h
  have hE : cexp (-(2 * π * I * (1 / 2 - c)) - π * I * -x) *
      (n27_Qp x (1 / 2) * cexp (-(2 * π * I * c))) = -1 := by
    rw [n27_Qp, ← Complex.exp_add, ← Complex.exp_add]
    have : -(2 * π * I * (1 / 2 - c)) - π * I * -x + (-(2 * π * I * (1 / 2) * x) +
        -(2 * π * I * c)) = -(π * I) := by ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hF : 2 * cexp (-(π * I * (1 / 2 - c)) - π * I * -x / 4) *
      (n27_Qp x (1 / 2) * cexp (-(2 * π * I * c))) =
      2 * (-I) * (n27_Qp x (3 / 8) * cexp (-(π * I * c))) := by
    have hI : cexp (-(π * I / 2)) = -I := by
      rw [Complex.exp_neg, cexp_pi_I_div_two]
      simp
    rw [n27_Qp, n27_Qp, ← hI]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  set A := cexp (-(2 * π * I * (1 / 2 - c)) - π * I * -x) with hA
  set B := n27_Qp x (1 / 2) * cexp (-(2 * π * I * c)) with hB
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have key : mordellH (1 / 2 - (c + x)) (-x) =
      B * mordellH (1 / 2 - c) (-x) + 2 * I * (n27_Qp x (3 / 8) * cexp (-(π * I * c))) := by
    have h2 : mordellH (1 / 2 - c) (-x) * B + A * B * mordellH (1 / 2 - (c + x)) (-x) =
        2 * (-I) * (n27_Qp x (3 / 8) * cexp (-(π * I * c))) := by
      rw [← hF, ← h]
      ring
    rw [hE] at h2
    linear_combination -h2
  rw [n27_mu, n27_mu, key]
  ring

/-- `μ(1) = μ(0)`. -/
theorem n27_mu_one (x : ℂ) : n27_mu x 1 = n27_mu x 0 := by
  rw [n27_mu, n27_mu]
  have e : (1 / 2 - 1 : ℂ) = -(1 / 2 - 0) := by ring
  rw [e, mordellH_neg]

/-- `μ(0) = ½·γ(0)` (v55 §1). -/
theorem n27_mu_zero (hx : x.im < 0) : n27_mu x 0 = 1 / 2 * n27_gam x 0 := by
  have h := n27_mu_add_one hx 0
  rw [zero_add, n27_mu_one] at h
  rw [← h]
  ring

/-- `μ` is entire. -/
theorem n27_differentiable_mu (hx : x.im < 0) : Differentiable ℂ (n27_mu x) := by
  unfold n27_mu
  have h := differentiable_mordellH (n27_neg_im hx)
  exact (h.comp ((differentiable_const _).sub differentiable_id)).const_mul _

end MockTheta.N27
