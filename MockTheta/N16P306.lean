module

public import MockTheta.N15T244
public import QSeries.Analytic.MordellBound
import Mathlib.Tactic

/-!
# v233 Lemma P306: the law of `ψ₁`, `ψ₀` with Mordell integrals, and the action of `Γ₀(2)`

With `q = e(x)`, `t = −2πix` (`n16_t`), `y = −1/x`, `p = e(y/2)` and

  `Ψ̃(x) = (q^{11/60}ψ₁(q), q^{−1/60}ψ₀(q))` (`N15.n15_Psi`),
  `Φ̃(y) = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))` (`n16_Phi`),
  `M(x) = (M₁, M₀)`, `M₁ = (60t/π)^{1/2}L(2/5, 10t)`, `M₀ = (60t/π)^{1/2}L(1/5, 10t)` (`n16_M`),
  `L(r, α) = ∫₀^∞ e^{−3αu²/2}·2cosh(3(r − ½)αu)/(2cosh(αu) − 1) du` (`n16_L`):

* `n16_p306_bc`: (b) the two periods `Ψ̃(x + l) = e(l/6)ϱ(T^{−l})Ψ̃(x)`,
  `Φ̃(y + 2k) = e(−k/24)ϱ(T^{−2k})Φ̃(y)`, and (c) `|M₁(x)|, |M₀(x)| ≤ 30` on the whole upper
  half-plane (`QSeries.Analytic.norm_mordellInt_le`: the turned ray and the lower bound of the
  kernel). Both without hypotheses.
* `n16_p306`: the whole lemma, given the laws of Theorems 16, 17 of v24 for `ψ₁`, `ψ₀`
  (`n16_Hyp1617`, a hypothesis here; it is proved as `MockTheta.N19.n19_hyp1617`, and
  the lemma without it is `MockTheta.N19.n19_p306`):
  (a) `Ψ̃(x) = (π/t)^{1/2}𝒮Φ̃(−1/x) − ½M(x)`, and (d) the moves (T), (E).
* `n16_hyp_iff`: by the exact `S`-law of the bilateral vector (Lemma P315 (a) of v236,
  `N11.n11_p315_a`) the hypothesis is equivalent to the two laws of Theorem 16 for `f₁`, `f₀`
  (`n16_Hyp1617f`): of the four laws of Theorem 16, two imply the other two.
* `n16_kernel_eq`: the two forms of the kernel of `L(r, α)` in v24.
-/

@[expose] public section

open Complex Finset Filter Topology Matrix ModularGroup
open scoped QTheory Real MatrixGroups UpperHalfPlane

noncomputable section

namespace MockTheta.N16

open N6 N11 N15 QSeries.Analytic QSeries.Modular

/-! ### The objects -/

/-- `t = −2πix`. -/
def n16_t (x : ℂ) : ℂ := -(2 * π * I * x)

/-- `Φ̃(y) = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))`, `p = e(y/2)`. -/
def n16_Phi (y : ℂ) : Fin 2 → ℂ :=
  ![qOf (-y / 240) * n6_c101_phi0 (-qOf (y / 2)),
    qOf (-49 * y / 240) * n6_c101_phi1 (-qOf (y / 2))]

/-- The Mordell integral `L(r, α) = ∫₀^∞ e^{−3αu²/2}·2cosh(3(r − ½)αu)/(2cosh(αu) − 1) du`
of Theorem 17 of v24 (`Re α > 0`). -/
def n16_L (r : ℝ) (α : ℂ) : ℂ := mordellInt (3 * (r - 1 / 2)) α

lemma n16_L_eq (r : ℝ) (α : ℂ) : n16_L r α = ∫ u in Set.Ioi (0 : ℝ),
    cexp (-(3 * α * (u : ℂ) ^ 2 / 2)) *
      (2 * cosh (((3 * (r - 1 / 2) : ℝ) : ℂ) * (α * u)) / (2 * cosh (α * u) - 1)) := rfl

/-- `M(x) = (M₁, M₀)`: `M₁ = (60t/π)^{1/2}L(2/5, 10t)`, `M₀ = (60t/π)^{1/2}L(1/5, 10t)`,
`t = −2πix` (the Mordell integrals of Theorem 17 of v24). -/
def n16_M (x : ℂ) : Fin 2 → ℂ :=
  ![(60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x),
    (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x)]

/-- `c₊ = (π(5 + √5)/(10t))^{1/2}`. -/
def n16_cP (x : ℂ) : ℂ := (π * (5 + √5) / (10 * n16_t x)) ^ (1 / 2 : ℂ)

/-- `c₋ = (π(5 − √5)/(10t))^{1/2}`. -/
def n16_cM (x : ℂ) : ℂ := (π * (5 - √5) / (10 * n16_t x)) ^ (1 / 2 : ℂ)

/-- **Theorems 16, 17 of v24** for `ψ₁`, `ψ₀` (a hypothesis; not formalised): for `x` in the
upper half-plane, `q = e(x)`, `t = −2πix`, `p = e(−1/(2x))`,

  `2q^{11/60}ψ₁(q) = −M₁ + 2c₊p^{−1/120}φ₀(−p) + 2c₋p^{−49/120}φ₁(−p)`,
  `2q^{−1/60}ψ₀(q) = −M₀ + 2c₋p^{−1/120}φ₀(−p) − 2c₊p^{−49/120}φ₁(−p)`,

`c_± = (π(5 ± √5)/(10t))^{1/2}` (principal roots), where `M₁ = (60t/π)^{1/2}L(2/5, 10t)`,
`M₀ = (60t/π)^{1/2}L(1/5, 10t)` are the Mordell integrals (`n16_M`): the second and the fourth
law of Theorem 16 of v24 with the kernel integrals in the form of Theorem 17. These are the
transformation laws of the fifth-order mock theta functions `ψ₁`, `ψ₀`. -/
def n16_Hyp1617 : Prop := ∀ x : ℂ, 0 < x.im →
  2 * n15_Psi x 0 = -n16_M x 0 + 2 * n16_cP x * n16_Phi (-1 / x) 0 +
    2 * n16_cM x * n16_Phi (-1 / x) 1 ∧
  2 * n15_Psi x 1 = -n16_M x 1 + 2 * n16_cM x * n16_Phi (-1 / x) 0 -
    2 * n16_cP x * n16_Phi (-1 / x) 1

/-- `γ₂ = (1 0; 2 1)`. -/
def n16_gamma2 : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- `ι(g) = (a −b; −c d)` for `g = (a b; c d)` (conjugation by `diag(1, −1)`). -/
def n16_iota (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    simp only [Matrix.det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one]
    linarith⟩

/-! ### Principal roots -/

lemma n16_sqrt_real_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (√r : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hz), Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add]
  congr 1
  rw [show (↑(Real.log r) : ℂ) * (1 / 2) = ((Real.log r * (1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow]

lemma n16_sqrt_mul {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    (z * w) ^ (1 / 2 : ℂ) = z ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  have hlog : Complex.log (z * w) = Complex.log z + Complex.log w :=
    (Complex.log_mul_eq_add_log_iff hz0 hw0).2 ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hz0 hw0), Complex.cpow_def_of_ne_zero hz0,
    Complex.cpow_def_of_ne_zero hw0, hlog, add_mul, Complex.exp_add]

lemma n16_t_re (x : ℂ) : (n16_t x).re = 2 * π * x.im := by
  simp [n16_t]

lemma n16_t_ne {x : ℂ} (hx : 0 < x.im) : n16_t x ≠ 0 := fun h ↦ by
  have := n16_t_re x
  rw [h, Complex.zero_re] at this
  nlinarith [Real.pi_pos]

lemma n16_re_div_pos {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : 0 < t.re) : 0 < ((r : ℂ) / t).re := by
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos hr ht) (Complex.normSq_pos.2 ht0)

lemma n16_re_div_pos' {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : 0 < t.re) : 0 < (t / (r : ℂ)).re := by
  rw [Complex.div_ofReal_re]
  exact div_pos ht hr

/-! ### (a) from the hypothesis -/

lemma n16_cP_eq {x : ℂ} (hx : 0 < x.im) :
    n16_cP x = rrCosA * (π / n16_t x) ^ (1 / 2 : ℂ) := by
  have ht := n16_t_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (π : ℂ) * (5 + √5) / (10 * n16_t x) = ((rrCosA ^ 2 : ℝ) : ℂ) * (π / n16_t x) := by
    rw [rrCosA_sq]; push_cast; field_simp
  rw [n16_cP, e, n16_sqrt_real_mul (pow_pos rrCosA_pos 2) (div_ne_zero hpi ht),
    Real.sqrt_sq rrCosA_pos.le]

lemma n16_cM_eq {x : ℂ} (hx : 0 < x.im) :
    n16_cM x = rrCosB * (π / n16_t x) ^ (1 / 2 : ℂ) := by
  have ht := n16_t_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (π : ℂ) * (5 - √5) / (10 * n16_t x) = ((rrCosB ^ 2 : ℝ) : ℂ) * (π / n16_t x) := by
    rw [rrCosB_sq]; push_cast; field_simp
  rw [n16_cM, e, n16_sqrt_real_mul (pow_pos rrCosB_pos 2) (div_ne_zero hpi ht),
    Real.sqrt_sq rrCosB_pos.le]

/-- (a) `Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½·M(x)`, given the laws of Theorems 16, 17 of v24. -/
theorem n16_law (H : n16_Hyp1617) {x : ℂ} (hx : 0 < x.im) :
    n15_Psi x = (π / n16_t x) ^ (1 / 2 : ℂ) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) - (1 / 2 : ℂ) • n16_M x := by
  obtain ⟨h1, h2⟩ := H x hx
  rw [n16_cP_eq hx, n16_cM_eq hx] at h1 h2
  ext i
  fin_cases i
  · simp only [rrS, rrSMat, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    linear_combination (1 / 2 : ℂ) * h1
  · simp only [rrS, rrSMat, Fin.mk_one, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    linear_combination (1 / 2 : ℂ) * h2

/-! ### The four laws of Theorem 16: the laws of `ψ` and the laws of `f` are equivalent -/

/-- The first and the third law of Theorem 16 of v24 (for `f₁`, `f₀`), with the Mordell
integrals of Theorem 17 (a hypothesis; not formalised):
`q^{11/60}f₁(q) = M₁ + 2c₊p^{−1/120}(F₀(p) − 1) − 2c₋p^{71/120}F₁(p)`,
`q^{−1/60}f₀(q) = M₀ + 2c₋p^{−1/120}(F₀(p) − 1) + 2c₊p^{71/120}F₁(p)`. -/
def n16_Hyp1617f : Prop := ∀ x : ℂ, 0 < x.im →
  qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
    2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
    2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
  qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
    2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
    2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2)))

lemma n16_root_inv {x : ℂ} (hx : 0 < x.im) :
    1 / (-I * (2 * x)) ^ (1 / 2 : ℂ) = (π / n16_t x) ^ (1 / 2 : ℂ) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hre : (-I * (2 * x)).re = 2 * x.im := by simp
  have harg : (-I * (2 * x)).arg ≠ π := fun h ↦ by
    have := (Complex.arg_eq_pi_iff.1 h).1
    rw [hre] at this
    linarith
  rw [one_div, ← Complex.inv_cpow _ _ harg]
  congr 1
  rw [n16_t]
  field_simp

/-- The exact `S`-law of the bilateral vector (Lemma P315 (a) of v236, `N11.n11_p315_a`) in the
entries of `Ψ̃`, `Φ̃`. -/
lemma n16_rows {x : ℂ} (hx : 0 < x.im) :
    2 * n15_Psi x 0 + qOf (11 * x / 60) * n6_c101_f1 (qOf x) =
      2 * n16_cP x * (n16_Phi (-1 / x) 0 +
        qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cM x * (n16_Phi (-1 / x) 1 -
        qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * n15_Psi x 1 + qOf (-x / 60) * n6_c101_f0 (qOf x) =
      2 * n16_cM x * (n16_Phi (-1 / x) 0 +
        qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cP x * (n16_Phi (-1 / x) 1 -
        qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) := by
  have hB := n11_p315_a hx
  rw [n16_root_inv hx] at hB
  have hp : qOf (-1 / x / 2) ≠ 0 := Complex.exp_ne_zero _
  have e71 : qOf (71 * (-1 / x) / 240) = qOf (-49 * (-1 / x) / 240) * qOf (-1 / x / 2) := by
    rw [← qOf_add]; congr 1; ring
  have e : qOf (71 * (-1 / x) / 240) *
      (n6_c101_phi1 (-qOf (-1 / x / 2)) / qOf (-1 / x / 2) - n6_c101_F1 (qOf (-1 / x / 2))) =
      qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2)) -
        qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2)) := by
    have gen : ∀ a b p φ F : ℂ, p ≠ 0 → a = b * p → a * (φ / p - F) = b * φ - a * F := by
      intro a b p φ F hp' h
      rw [h]; field_simp
    exact gen _ _ _ _ _ hp e71
  have h0 := congrFun hB 0
  have h1 := congrFun hB 1
  simp only [n11_B, n11_D, n11_g, rrS, rrSMat, Fin.isValue, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at h0 h1
  rw [n16_cP_eq hx, n16_cM_eq hx]
  simp only [n15_Psi, n16_Phi, Fin.isValue, cons_val_zero, cons_val_one]
  constructor
  · linear_combination h0 + 2 * (π / n16_t x) ^ (1 / 2 : ℂ) * rrCosB * e
  · linear_combination h1 - 2 * (π / n16_t x) ^ (1 / 2 : ℂ) * rrCosA * e

/-- Given the exact `S`-law of the bilateral vector (`N11.n11_p315_a`), the laws of Theorem 16
of v24 for `ψ₁`, `ψ₀` are equivalent to those for `f₁`, `f₀`. -/
theorem n16_hyp_iff : n16_Hyp1617 ↔ n16_Hyp1617f := by
  constructor
  · intro H x hx
    obtain ⟨r1, r2⟩ := n16_rows hx
    obtain ⟨h1, h2⟩ := H x hx
    exact ⟨by linear_combination r1 - h1, by linear_combination r2 - h2⟩
  · intro H x hx
    obtain ⟨r1, r2⟩ := n16_rows hx
    obtain ⟨h1, h2⟩ := H x hx
    exact ⟨by linear_combination r1 - h1, by linear_combination r2 - h2⟩

/-- The two forms of the kernel of `L(r, α)` (Theorem 17 of v24 and its third remark):
`[cosh((3r − 2)Z) + cosh((3r − 1)Z)]/cosh(3Z/2) = 2cosh(3(r − ½)Z)/(2cosh Z − 1)`. -/
lemma n16_kernel_eq (r : ℝ) {Z : ℂ} (hZ : cosh (Z / 2) ≠ 0) (hZ' : 2 * cosh Z - 1 ≠ 0) :
    (cosh ((3 * r - 2) * Z) + cosh ((3 * r - 1) * Z)) / cosh (3 * Z / 2) =
      2 * cosh (((3 * (r - 1 / 2) : ℝ) : ℂ) * Z) / (2 * cosh Z - 1) := by
  set P : ℂ := ((3 * (r - 1 / 2) : ℝ) : ℂ) * Z with hP
  set Q : ℂ := Z / 2 with hQ
  have e1 : (3 * (r : ℂ) - 2) * Z = P - Q := by rw [hP, hQ]; push_cast; ring
  have e2 : (3 * (r : ℂ) - 1) * Z = P + Q := by rw [hP, hQ]; push_cast; ring
  have e3 : 3 * Z / 2 = 3 * Q := by rw [hQ]; ring
  have hZ2 : cosh Z = 2 * cosh Q ^ 2 - 1 := by
    rw [show Z = 2 * Q by rw [hQ]; ring, Complex.cosh_two_mul]
    linear_combination -Complex.cosh_sq Q
  have h3 : cosh (3 * Q) = cosh Q * (2 * cosh Z - 1) := by
    rw [Complex.cosh_three_mul, hZ2]; ring
  rw [e1, e2, e3, h3, Complex.cosh_sub, Complex.cosh_add, div_eq_div_iff (mul_ne_zero hZ hZ') hZ']
  ring

/-! ### (b) the two periods -/

lemma n16_Psi_add_int (x : ℂ) (l : ℤ) : n15_Psi (x + l) =
    ![qOf (11 * l / 60) * n15_Psi x 0, qOf (-l / 60) * n15_Psi x 1] := by
  have e1 : qOf (11 * (x + l) / 60) = qOf (11 * l / 60) * qOf (11 * x / 60) := by
    rw [← qOf_add]; congr 1; ring
  have e2 : qOf (-(x + l) / 60) = qOf (-l / 60) * qOf (-x / 60) := by
    rw [← qOf_add]; congr 1; ring
  ext i
  fin_cases i
  · simp only [n15_Psi, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [qOf_add_intCast, e1, mul_assoc]
  · simp only [n15_Psi, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [qOf_add_intCast, e2, mul_assoc]

lemma n16_Phi_add_int (y : ℂ) (k : ℤ) : n16_Phi (y + 2 * k) =
    ![qOf (-k / 120) * n16_Phi y 0, qOf (-49 * k / 120) * n16_Phi y 1] := by
  have ep : qOf ((y + 2 * k) / 2) = qOf (y / 2) := by
    rw [show (y + 2 * k) / 2 = y / 2 + k by ring, qOf_add_intCast]
  have e1 : qOf (-(y + 2 * k) / 240) = qOf (-k / 120) * qOf (-y / 240) := by
    rw [← qOf_add]; congr 1; ring
  have e2 : qOf (-49 * (y + 2 * k) / 240) = qOf (-49 * k / 120) * qOf (-49 * y / 240) := by
    rw [← qOf_add]; congr 1; ring
  ext i
  fin_cases i
  · simp only [n16_Phi, Fin.zero_eta, Fin.isValue, cons_val_zero]
    rw [ep, e1]; ring
  · simp only [n16_Phi, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero]
    rw [ep, e2]; ring

/-- (b) `Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x)`. -/
lemma n16_Psi_period (x : ℂ) (l : ℤ) : n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
    ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x) := by
  rw [n16_Psi_add_int, rrRho_T_zpow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_one,
      cons_val_fin_one, zero_mul, add_zero]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_fin_one,
      zero_mul, zero_add]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring

/-- (b) `Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y)`. -/
lemma n16_Phi_period (y : ℂ) (k : ℤ) : n16_Phi (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
    ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi y) := by
  rw [n16_Phi_add_int, rrRho_T_zpow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_one,
      cons_val_fin_one, zero_mul, add_zero]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_fin_one,
      zero_mul, zero_add]
    rw [← mul_assoc, ← Complex.exp_add, qOf]
    congr 2
    push_cast
    ring

/-! ### (c) the Mordell integrals are bounded -/

lemma n16_norm_M_le {r : ℝ} (hr : |3 * (r - 1 / 2)| ≤ 1) {x : ℂ} (hx : 0 < x.im) :
    ‖(60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L r (10 * n16_t x)‖ ≤ 30 := by
  have hpi := Real.pi_pos
  have ht := n16_t_ne hx
  have htn : 0 < ‖n16_t x‖ := norm_pos_iff.2 ht
  have hre : 0 < (10 * n16_t x).re := by
    rw [show (10 : ℂ) = ((10 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, n16_t_re]
    positivity
  have h1 := norm_mordellInt_le hr hre
  have hn1 : ‖(60 * n16_t x / π) ^ (1 / 2 : ℂ)‖ = √(60 * ‖n16_t x‖ / π) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow]
    congr 1
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    norm_num
  have hn2 : ‖10 * n16_t x‖ = 10 * ‖n16_t x‖ := by rw [norm_mul]; norm_num
  rw [norm_mul, hn1, n16_L]
  rw [hn2] at h1
  have h2 : √(60 * ‖n16_t x‖ / π) * √(2 * π / (3 * (10 * ‖n16_t x‖))) = 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show 60 * ‖n16_t x‖ / π * (2 * π / (3 * (10 * ‖n16_t x‖))) = 2 ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by norm_num)]
  calc √(60 * ‖n16_t x‖ / π) * ‖mordellInt (3 * (r - 1 / 2)) (10 * n16_t x)‖
      ≤ √(60 * ‖n16_t x‖ / π) * (15 * √(2 * π / (3 * (10 * ‖n16_t x‖)))) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = 30 := by linear_combination 15 * h2

/-- (c) `|M₁(x)|, |M₀(x)| ≤ 30` for all `x` in the upper half-plane. -/
theorem n16_M_bdd {x : ℂ} (hx : 0 < x.im) : ‖n16_M x 0‖ ≤ 30 ∧ ‖n16_M x 1‖ ≤ 30 := by
  constructor
  · simp only [n16_M, Fin.isValue, cons_val_zero]
    exact n16_norm_M_le (by rw [abs_le]; constructor <;> norm_num) hx
  · simp only [n16_M, Fin.isValue, cons_val_one, cons_val_zero]
    exact n16_norm_M_le (by rw [abs_le]; constructor <;> norm_num) hx

/-! ### (d) the moves -/

/-- `(1 0; 2k 1)`. -/
def n16_gk (k : ℤ) : SL(2, ℤ) := ⟨!![1, 0; 2 * k, 1], by simp [Matrix.det_fin_two]⟩

lemma n16_gk_eq (k : ℤ) : n16_gk k = S * T ^ (-(2 * k)) * S⁻¹ := by
  have h := coe_S_T_zpow_S_inv (-k)
  rw [show 2 * -k = -(2 * k) by ring, neg_neg] at h
  exact Subtype.ext h.symm

/-- `γ₂ = S·T^{−2}·S^{−1}`. -/
lemma n16_gamma2_eq : n16_gamma2 = S * T ^ (-2 : ℤ) * S⁻¹ := by
  have h := n16_gk_eq 1
  have e : n16_gamma2 = n16_gk 1 := Subtype.ext (by simp [n16_gk, n16_gamma2])
  rw [e, h]; norm_num

/-- `γ₂^k = (1 0; 2k 1)`. -/
lemma n16_gamma2_zpow (k : ℤ) : n16_gamma2 ^ k = n16_gk k := by
  rw [n16_gamma2_eq, conj_zpow, ← _root_.zpow_mul, n16_gk_eq]
  congr 3; ring

/-- `ι(T^l) = T^{−l}`. -/
lemma n16_iota_T_zpow (l : ℤ) : n16_iota (T ^ l) = T ^ (-l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n16_iota, ModularGroup.coe_T_zpow]

/-- `ι(γ₂^{−k}) = γ₂^{k}`. -/
lemma n16_iota_gamma2 (k : ℤ) : n16_iota (n16_gamma2 ^ (-k)) = n16_gamma2 ^ k := by
  rw [n16_gamma2_zpow, n16_gamma2_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n16_iota, n16_gk]

/-- `γ₂^{−k}·z = z/(1 − 2kz)`. -/
lemma n16_gamma2_smul (z : ℍ) (k : ℤ) :
    ((n16_gamma2 ^ (-k) • z : ℍ) : ℂ) = z / (1 - 2 * k * z) := by
  rw [n16_gamma2_zpow, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [n16_gk]
  simp
  ring_nf

/-- `ϱ(γ₂^k) = 𝒮·ϱ(T^{−2k})·𝒮`. -/
lemma n16_rho_gamma2 (k : ℤ) :
    rrRho (n16_gamma2 ^ k) = rrS * rrRho (T ^ (-(2 * k))) * rrS := by
  have hS : (rrS)⁻¹ = rrS := inv_eq_of_mul_eq_one_right rrS_mul_self
  rw [n16_gamma2_zpow, n16_gk_eq, map_mul, map_mul, map_inv, rrRho_S, hS]

lemma n16_E_aux {x : ℂ} (hx : 0 < x.im) (k : ℤ) :
    1 - 2 * k * x ≠ 0 ∧ 0 < (x / (1 - 2 * k * x)).im ∧
      -1 / (x / (1 - 2 * k * x)) = -1 / x + 2 * k := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have e1 : ((1 : ℂ) - 2 * k * x).re = 1 - 2 * k * x.re := by simp
  have e2 : ((1 : ℂ) - 2 * k * x).im = -(2 * k * x.im) := by simp
  have hD : (1 : ℂ) - 2 * k * x ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [e2, Complex.zero_im] at h1
    rw [e1, Complex.zero_re] at h2
    have hk : (k : ℝ) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h3 | h3
      · simpa using h3
      · exact absurd h3 hx.ne'
    rw [hk] at h2
    norm_num at h2
  refine ⟨hD, ?_, by field_simp; ring⟩
  have hn := Complex.normSq_pos.2 hD
  rw [Complex.div_im, e1, e2]
  have e : x.im * (1 - 2 * k * x.re) / normSq (1 - 2 * k * x) -
      x.re * -(2 * k * x.im) / normSq (1 - 2 * k * x) = x.im / normSq (1 - 2 * k * x) := by
    field_simp; ring
  rw [e]
  exact div_pos hx hn

/-- The product of the principal roots `(π/t′)^{1/2}(t/π)^{1/2}` is the principal root of
`t/t′ = 1 − 2kx`. -/
lemma n16_root {x : ℂ} (hx : 0 < x.im) (k : ℤ) :
    (π / n16_t (x / (1 - 2 * k * x))) ^ (1 / 2 : ℂ) =
      (1 - 2 * k * x) ^ (1 / 2 : ℂ) * (π / n16_t x) ^ (1 / 2 : ℂ) := by
  obtain ⟨hD, him, -⟩ := n16_E_aux hx k
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi := Real.pi_pos
  have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have ht := n16_t_ne hx
  have r1 : 0 < (n16_t x).re := by rw [n16_t_re]; positivity
  have r2 : 0 < (n16_t (x / (1 - 2 * k * x))).re := by rw [n16_t_re]; positivity
  have hz := n16_re_div_pos hpi r2
  have hw := n16_re_div_pos' hpi r1
  have hu := n16_re_div_pos hpi r1
  have e1 : (π : ℂ) / n16_t (x / (1 - 2 * k * x)) * (n16_t x / π) = 1 - 2 * k * x := by
    simp only [n16_t]; field_simp
  have e2 : n16_t x / π * (π / n16_t x) = 1 := by field_simp
  have h1 := n16_sqrt_mul hz hw
  have h2 := n16_sqrt_mul hw hu
  rw [e1] at h1
  rw [e2, Complex.one_cpow] at h2
  rw [h1]
  linear_combination (π / n16_t (x / (1 - 2 * k * x))) ^ (1 / 2 : ℂ) * h2

/-- (d), the move (E): for `x′ = x/(1 − 2kx)`,
`Ψ̃(x′) = (1 − 2kx)^{1/2}·e(−k/24)·ϱ(γ₂^k)·(Ψ̃(x) + ½M(x)) − ½M(x′)`, given the laws of
Theorems 16, 17 of v24. -/
theorem n16_move_E (H : n16_Hyp1617) {x : ℂ} (hx : 0 < x.im) (k : ℤ) :
    n15_Psi (x / (1 - 2 * k * x)) =
      ((1 - 2 * k * x) ^ (1 / 2 : ℂ) * cexp (-(2 * π * I * k / 24))) •
        ((rrRho (n16_gamma2 ^ k) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (n15_Psi x + (1 / 2 : ℂ) • n16_M x)) -
      (1 / 2 : ℂ) • n16_M (x / (1 - 2 * k * x)) := by
  obtain ⟨hD, him, hy⟩ := n16_E_aux hx k
  have ha' := n16_law H him
  have ha := n16_law H hx
  rw [hy, n16_Phi_period, n16_root hx k] at ha'
  have hv : n15_Psi x + (1 / 2 : ℂ) • n16_M x =
      (π / n16_t x) ^ (1 / 2 : ℂ) •
        ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) := by
    rw [ha]; abel
  have hSS : (rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) = n16_Phi (-1 / x) := by
    rw [← unitary_mul_mulVec, rrS_mul_self]; simp
  rw [ha', hv, n16_rho_gamma2, unitary_mul_mulVec, unitary_mul_mulVec]
  simp only [Matrix.mulVec_smul, hSS, smul_smul]
  congr 2
  ring

/-- **Lemma P306 (b), (c)** (v233). (b) *The two periods.*
`Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x)` and `Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y)` for integers
`l`, `k`. (c) *The Mordell integrals are bounded.* There is `C₀` with
`|M₁(x)|, |M₀(x)| ≤ C₀` for all `x ∈ ℍ`.

[formalises: v233 Lemma P306 (b and c)]

Scope: `Ψ̃` is `N15.n15_Psi`, `Φ̃` is `n16_Phi` (the powers of `q = e(x)`, `p = e(y/2)` are
`qOf` of the multiples of `x`, `y`), `ϱ` is `QSeries.Modular.rrRho`. In (c), `M₁`, `M₀` are the
Mordell integrals `(60t/π)^{1/2}L(2/5, 10t)`, `(60t/π)^{1/2}L(1/5, 10t)`, `t = −2πix`
(`n16_M`, `n16_L`: the integral over the positive real axis with the kernel
`2cosh(3(r − ½)αu)/(2cosh(αu) − 1)`), that is the kernel integrals in the form of Theorem 17 of
v24; their identity with the integrals `2iq^{11/60}PJ(1/b)`, `2iq^{29/60}PJ(b + 1/b)` of
Theorem 16 of v24 is not formalised. The turning of the ray (quoted in the text from v27 §5) is
proved (`QSeries.Analytic.mordellInt_eq_turned`); the constant is `C₀ = 30` (the lower bound
`1/15` of the kernel in place of the numerical `0.6568`, `n16_M_bdd`). -/
theorem n16_p306_bc :
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (y : ℂ) (k : ℤ), n16_Phi (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
        ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi y))) ∧
    ∃ C₀ : ℝ, ∀ x : ℂ, 0 < x.im → ‖n16_M x 0‖ ≤ C₀ ∧ ‖n16_M x 1‖ ≤ C₀ :=
  ⟨⟨n16_Psi_period, n16_Phi_period⟩, 30, fun _ hx ↦ n16_M_bdd hx⟩

/-- **Lemma P306** (v233), (a)–(d), given the laws of Theorems 16, 17 of v24 for `ψ₁`, `ψ₀`
(`n16_Hyp1617`). (a) *The law.* For `x ∈ ℍ`: `Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½·M(x)`, with the
principal root. (b) *The two periods.* `Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x)` and
`Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y)`. (c) There is `C₀` with `|M₁(x)|, |M₀(x)| ≤ C₀` for
all `x ∈ ℍ`. (d) *The moves.* For `x ∈ ℍ` and integers `l`, `k`, with
`x′ = γ₂^{−k}·x = x/(1 − 2kx)`: (T) `Ψ̃(x + l) = e(l/6)·ϱ(ι(T^l))·Ψ̃(x)`,
(E) `Ψ̃(x′) = (1 − 2kx)^{1/2}·e(−k/24)·ϱ(ι(γ₂^{−k}))·(Ψ̃(x) + ½M(x)) − ½M(x′)`, with the
principal root, `ι(T^l) = T^{−l}` and `ι(γ₂^{−k}) = γ₂^{k}`; `γ₂ = (1 0; 2 1) = S·T^{−2}·S^{−1}`.

[formalises: v233 Lemma P306 (given Theorems 16, 17 of v24)]

Scope: the hypothesis `n16_Hyp1617` is the pair of laws of `ψ₁`, `ψ₀` of Theorem 16 of v24 with
the kernel integrals written as the Mordell integrals of Theorem 17 (`n16_M`); it is not
formalised (it is the transformation law of the fifth-order mock theta functions), and (a),
(d) (E) depend on it; (b), (c) and (d) (T) do not (`n16_p306_bc`). `t = −2πix` is `n16_t`,
`Ψ̃`, `Φ̃`, `M` are `N15.n15_Psi`, `n16_Phi`, `n16_M`, `𝒮` is `QSeries.Modular.rrS`, `ϱ` is
`QSeries.Modular.rrRho`, `ι` is `n16_iota`, `γ₂` is `n16_gamma2`. In (c) `C₀ = 30`; the turned
ray is proved (`QSeries.Analytic.mordellInt_eq_turned`). -/
theorem n16_p306 (H : n16_Hyp1617) :
    (∀ x : ℂ, 0 < x.im → n15_Psi x = (π / n16_t x) ^ (1 / 2 : ℂ) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) - (1 / 2 : ℂ) • n16_M x) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (y : ℂ) (k : ℤ), n16_Phi (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
        ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi y))) ∧
    (∃ C₀ : ℝ, ∀ x : ℂ, 0 < x.im → ‖n16_M x 0‖ ≤ C₀ ∧ ‖n16_M x 1‖ ≤ C₀) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (n16_iota (T ^ l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (x : ℂ) (k : ℤ), 0 < x.im → n15_Psi (x / (1 - 2 * k * x)) =
        ((1 - 2 * k * x) ^ (1 / 2 : ℂ) * cexp (-(2 * π * I * k / 24))) •
          ((rrRho (n16_iota (n16_gamma2 ^ (-k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            (n15_Psi x + (1 / 2 : ℂ) • n16_M x)) -
        (1 / 2 : ℂ) • n16_M (x / (1 - 2 * k * x))) ∧
      (∀ l : ℤ, n16_iota (T ^ l) = T ^ (-l)) ∧
      (∀ k : ℤ, n16_iota (n16_gamma2 ^ (-k)) = n16_gamma2 ^ k) ∧
      (∀ (z : ℍ) (k : ℤ), ((n16_gamma2 ^ (-k) • z : ℍ) : ℂ) = z / (1 - 2 * k * z)) ∧
      (n16_gamma2 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] ∧
      n16_gamma2 = S * T ^ (-2 : ℤ) * S⁻¹) :=
  ⟨fun _ hx ↦ n16_law H hx, ⟨n16_Psi_period, n16_Phi_period⟩, ⟨30, fun _ hx ↦ n16_M_bdd hx⟩,
    fun x l ↦ by rw [n16_iota_T_zpow]; exact n16_Psi_period x l,
    fun x k hx ↦ by rw [n16_iota_gamma2]; exact n16_move_E H hx k,
    n16_iota_T_zpow, n16_iota_gamma2, n16_gamma2_smul, rfl, n16_gamma2_eq⟩

end MockTheta.N16
