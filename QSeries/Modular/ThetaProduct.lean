module

public import QSeries.Modular.ThetaTransform
public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.QPochhammerHolo
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Tactic

/-!
# Product form of `ϑ`, Jacobi's derivative and the transformation of `η³`

With `q = e^{2πiτ}` (`Im τ > 0`) and `j(t, q) = (q; q)_∞ (t; q)_∞ (q/t; q)_∞`:

* `jacobiTheta₂_eq_jtp`: `jacobiTheta₂(u + ½ + τ/2, τ) = j(q e^{2πiu}, q)` (Jacobi's triple
  product, `QSeries.Analytic.hasSum_jacobi_triple`);
* `oddTheta_eq_jtp`: `ϑ(u, τ) = e^{πiτ/4 + πi(u + ½)} j(q e^{2πiu}, q)`;
* `hasDerivAt_oddTheta_zero`: `∂_z ϑ(0, τ) = −2π e^{πiτ/4} (q; q)_∞³` (`thetaD τ`), that is
  `−2π η(τ)³`; this is Jacobi's identity `ϑ'(0) = −2πη³` in our normalisation;
* `thetaD_transform`: if `ϑ` satisfies the law with multiplier `J_γ`, then
  `thetaD(γτ) = (cτ + d) J_γ(τ) thetaD(τ)`, so `η³` has the multiplier of `ϑ` times `cτ + d`.
-/

@[expose] public section

open Complex Real QSeries.Analytic QSeries.Identities
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `j(t, q) = (q; q)_∞ (t; q)_∞ (q/t; q)_∞`. -/
def jtp (t q : ℂ) : ℂ := qPochhammerInf q q * qPochhammerInf t q * qPochhammerInf (q / t) q

/-- `e(τ) = e^{2πiτ}`. -/
def qOf (τ : ℂ) : ℂ := cexp (2 * π * I * τ)

lemma norm_qOf (τ : ℂ) : ‖qOf τ‖ = Real.exp (-2 * π * τ.im) := by
  rw [qOf, Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]

lemma norm_qOf_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qOf τ‖ < 1 := by
  rw [norm_qOf, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

lemma qOf_ne_zero (τ : ℂ) : qOf τ ≠ 0 := Complex.exp_ne_zero _

lemma qOf_zpow (τ : ℂ) (k : ℤ) : qOf τ ^ k = cexp (2 * π * I * τ * k) := by
  rw [qOf, ← Complex.exp_int_mul]; ring_nf

lemma neg_one_zpow_eq (k : ℤ) : (-1 : ℂ) ^ k = cexp (π * I * k) := by
  rw [← cexp_pi_I, ← Complex.exp_int_mul]; ring_nf

/-- **Jacobi's triple product** for `jacobiTheta₂`:
`jacobiTheta₂(u + ½ + τ/2, τ) = j(q e^{2πiu}, q)`, `q = e^{2πiτ}`. -/
theorem jacobiTheta₂_eq_jtp (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (u + 1 / 2 + τ / 2) τ = jtp (qOf τ * qOf u) (qOf τ) := by
  have h := hasSum_jacobi_triple (qOf_ne_zero τ) (norm_qOf_lt_one hτ)
    (mul_ne_zero (qOf_ne_zero τ) (qOf_ne_zero u))
  rw [jtp, ← h.tsum_eq, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, neg_one_zpow_eq, qOf_zpow, mul_zpow, qOf_zpow, qOf_zpow,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h2 : ((zChoose2 n : ℤ) : ℂ) * 2 = n * (n - 1) := by exact_mod_cast zChoose2_mul_two n
  linear_combination (-(π * I * τ)) * h2

/-- `ϑ(u, τ) = e^{πiτ/4 + πi(u + ½)} j(q e^{2πiu}, q)`. -/
theorem oddTheta_eq_jtp (u : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    oddTheta u τ = cexp (π * I * τ / 4 + π * I * (u + 1 / 2)) * jtp (qOf τ * qOf u) (qOf τ) := by
  rw [oddTheta, jacobiTheta₂_eq_jtp u hτ]

/-- `∂_z ϑ(0, τ) = −2π e^{πiτ/4} (q; q)_∞³`, i.e. `−2π η(τ)³`. -/
def thetaD (τ : ℂ) : ℂ := -2 * π * cexp (π * I * τ / 4) * qPochhammerInf (qOf τ) (qOf τ) ^ 3

/-- **Jacobi's derivative formula**: `∂_z ϑ(z, τ)` at `z = 0` is `thetaD τ`. -/
theorem hasDerivAt_oddTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z ↦ oddTheta z τ) (thetaD τ) 0 := by
  set Q := qOf τ
  have hQ := norm_qOf_lt_one hτ
  have hQ0 : Q ≠ 0 := qOf_ne_zero τ
  -- the product form near `z = 0`
  set E : ℂ → ℂ := fun z ↦ cexp (π * I * τ / 4 + π * I * (z + 1 / 2))
  set h : ℂ → ℂ := fun z ↦ 1 - qOf (-z)
  set G : ℂ → ℂ := fun z ↦ qPochhammerInf Q Q * qPochhammerInf (Q * qOf z) Q *
    qPochhammerInf (qOf (-z) * Q) Q
  have hEq : (fun z ↦ oddTheta z τ) = fun z ↦ E z * h z * G z := by
    funext z
    rw [oddTheta_eq_jtp z hτ, jtp, show Q / (Q * qOf z) = qOf (-z) by
      rw [qOf, qOf, mul_neg, Complex.exp_neg]; field_simp,
      qPochhammerInf_eq_one_sub_mul (qOf (-z)) hQ]
    simp only [E, h, G]; ring
  have hdq : ∀ c : ℂ, HasDerivAt (fun z ↦ qOf (c * z)) (2 * π * I * c * qOf (c * 0)) 0 := by
    intro c
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I * c)).cexp
    simpa [qOf, mul_assoc, mul_comm, mul_left_comm] using this
  have hE : HasDerivAt E (E 0 * (π * I)) 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).add_const (1 / 2)).const_mul (π * I)).const_add
      (π * I * τ / 4) |>.cexp
    simpa [E, mul_comm] using this
  have hh : HasDerivAt h (2 * π * I) 0 := by
    have := (hdq (-1)).const_sub 1
    simpa [h, qOf] using this
  have hG : DifferentiableAt ℂ G 0 := by
    have hP := differentiable_qPochhammerInf hQ
    have h1 : DifferentiableAt ℂ (fun z ↦ qOf z) 0 := by
      have := (hdq 1).differentiableAt; simpa using this
    have h2 : DifferentiableAt ℂ (fun z ↦ qOf (-z)) 0 := by
      have := (hdq (-1)).differentiableAt; simpa using this
    exact ((differentiableAt_const _).mul ((hP _).comp 0 (h1.const_mul Q))).mul
      ((hP _).comp 0 (h2.mul_const Q))
  have hprod := (hE.mul hh).mul hG.hasDerivAt
  rw [hEq]
  convert hprod using 1
  have h0 : h 0 = 0 := by simp [h, qOf]
  have hG0 : G 0 = qPochhammerInf Q Q ^ 3 := by simp [G, qOf]; ring
  have hE0 : E 0 = cexp (π * I * τ / 4) * I := by
    simp only [E, zero_add]
    rw [Complex.exp_add, show π * I * (1 / 2 : ℂ) = (π / 2 : ℝ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [Pi.mul_apply, h0, hG0, hE0, thetaD]
  ring_nf
  rw [I_sq]
  ring

/-- **`η³` has the multiplier of `ϑ` times `cτ + d`**: if `ϑ` satisfies the law with multiplier
`J` for `γ`, then `thetaD(γτ) = (cτ + d) J(τ) thetaD(τ)`. -/
theorem thetaD_transform {γ : SL(2, ℤ)} {J : ℍ → ℂ} (h : ThetaLaw γ J) (τ : ℍ) :
    thetaD ((γ • τ : ℍ) : ℂ) = dnm γ τ * J τ * thetaD τ := by
  have hu := dnm_ne_zero γ τ
  have h1 : HasDerivAt (fun z ↦ oddTheta (z / dnm γ τ) ((γ • τ : ℍ) : ℂ))
      (thetaD ((γ • τ : ℍ) : ℂ) * (1 / dnm γ τ)) 0 := by
    have := (hasDerivAt_oddTheta_zero (γ • τ).im_pos).comp_of_eq (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).div_const (dnm γ τ)) (by simp)
    exact this
  have h2 : HasDerivAt (fun z ↦ J τ * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / dnm γ τ) *
      oddTheta z τ) (J τ * thetaD τ) 0 := by
    have he : HasDerivAt (fun z : ℂ ↦ cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / dnm γ τ)) 0 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (π * I * (γ 1 0 : ℂ))).div_const (dnm γ τ)
        |>.cexp
      simpa using this
    have := ((he.const_mul (J τ)).fun_mul (hasDerivAt_oddTheta_zero τ.im_pos))
    simpa [oddTheta_zero] using this
  have heq : (fun z ↦ oddTheta (z / dnm γ τ) ((γ • τ : ℍ) : ℂ)) =
      fun z ↦ J τ * cexp (π * I * (γ 1 0 : ℂ) * z ^ 2 / dnm γ τ) * oddTheta z τ :=
    funext fun z ↦ h τ z
  rw [heq] at h1
  have := h1.unique h2
  field_simp at this
  linear_combination this

/-- `j(e(aσ + b), e(σ)) = e^{E} Θ_{(a − 1, b)}(σ)` with an explicit exponent `E`. -/
theorem jtp_eq_thetaChar (a b : ℂ) {σ : ℂ} (hσ : 0 < σ.im) :
    jtp (qOf (a * σ + b)) (qOf σ) = cexp (-(π * I * σ / 4 + π * I * ((a - 1) * σ + b + 1 / 2)) -
      π * I * ((a - 1) * b + (a - 1) ^ 2 * σ)) * thetaChar (a - 1) b σ := by
  rw [thetaChar, oddTheta_eq_jtp _ hσ, show qOf σ * qOf ((a - 1) * σ + b) = qOf (a * σ + b) by
    rw [qOf, qOf, qOf, ← Complex.exp_add]; ring_nf, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  conv_lhs => rw [← one_mul (jtp _ _)]
  congr 1
  rw [← Complex.exp_zero]
  congr 1
  ring

/-- `(q; q)_∞³ = −(2π)⁻¹ e^{−πiτ/4} thetaD(τ)`. -/
theorem qPochhammerInf_cube_eq_thetaD (τ : ℂ) :
    qPochhammerInf (qOf τ) (qOf τ) ^ 3 = -(2 * (π : ℂ))⁻¹ * cexp (-(π * I * τ / 4)) * thetaD τ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [thetaD]
  have h := Complex.exp_add (-(π * I * τ / 4)) (π * I * τ / 4)
  rw [neg_add_cancel, Complex.exp_zero] at h
  field_simp
  linear_combination (qPochhammerInf (qOf τ) (qOf τ) ^ 3) * h

lemma isOpen_im_pos : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im

/-- `w ↦ Θ_{(a, b)}(w)` is holomorphic on `ℍ`. -/
theorem differentiableAt_thetaChar (a b : ℂ) {w : ℂ} (hw : 0 < w.im) :
    DifferentiableAt ℂ (fun w ↦ thetaChar a b w) w := by
  have hJ : DifferentiableAt ℂ (fun w ↦ jacobiTheta₂ (a * w + b + 1 / 2 + w / 2) w) w := by
    have := (hasFDerivAt_jacobiTheta₂ (a * w + b + 1 / 2 + w / 2) hw).differentiableAt
    exact this.comp (f := fun w : ℂ ↦ (a * w + b + 1 / 2 + w / 2, w)) w (by fun_prop)
  simp only [thetaChar, oddTheta]
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (π * I * (a * b + a ^ 2 * w)) *
    cexp (π * I * w / 4 + π * I * (a * w + b + 1 / 2))) w).fun_mul hJ |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ by ring)

/-- `(q; q)_∞ = ∏ (1 − qⁿ⁺¹)` in Mathlib's form (`ModularForm.eta_q`). -/
lemma qPochhammerInf_qOf_eq_tprod {w : ℂ} (hw : 0 < w.im) :
    qPochhammerInf (qOf w) (qOf w) = ∏' n : ℕ, (1 - ModularForm.eta_q n w) := by
  rw [qPochhammerInf_eq_tprod _ (norm_qOf_lt_one hw)]
  refine tprod_congr fun n ↦ ?_
  rw [ModularForm.eta_q_eq_pow, pow_succ, qOf, mul_comm]

/-- `thetaD` is holomorphic on `ℍ`. -/
theorem differentiableAt_thetaD {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ thetaD w := by
  have hP := ModularForm.differentiableAt_eta_tprod (z := w) hw
  have h : DifferentiableAt ℂ (fun x ↦ -2 * π * cexp (π * I * x / 4) *
      (∏' n : ℕ, (1 - ModularForm.eta_q n x)) ^ 3) w := by fun_prop
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_im_pos.mem_nhds hw] with x hx
  rw [thetaD, qPochhammerInf_qOf_eq_tprod hx]

lemma qOf_add (x y : ℂ) : qOf (x + y) = qOf x * qOf y := by
  rw [qOf, qOf, qOf, ← Complex.exp_add]; ring_nf

lemma qOf_pow (x : ℂ) (n : ℕ) : qOf x ^ n = qOf (n * x) := by
  rw [qOf, qOf, ← Complex.exp_nat_mul]; ring_nf

lemma exists_int_of_qOf_eq_one {z : ℂ} (h : qOf z = 1) : ∃ n : ℤ, z = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨n, ?_⟩
  have h2 : 2 * (π : ℂ) * I ≠ 0 := by simp [hπ, I_ne_zero]
  apply mul_left_cancel₀ h2
  linear_combination hn

lemma real_mul_add_eq_int {c d : ℝ} {σ : ℂ} (hσ : 0 < σ.im) {n : ℤ}
    (h : (c : ℂ) * σ + d = n) : c = 0 ∧ d = n := by
  have him : c * σ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by
    rcases mul_eq_zero.1 him with h0 | h0
    · exact h0
    · exact absurd h0 hσ.ne'
  subst hc
  exact ⟨rfl, by simpa using congrArg Complex.re h⟩

/-- **`j(e(aσ + b), e(σ)) ≠ 0`** unless `a, b ∈ ℤ` (`a, b` real, `σ ∈ ℍ`). -/
theorem jtp_qOf_ne_zero (a b : ℝ) {σ : ℂ} (hσ : 0 < σ.im) (h : ∀ n m : ℤ, ¬ (a = n ∧ b = m)) :
    jtp (qOf (a * σ + b)) (qOf σ) ≠ 0 := by
  have hq := norm_qOf_lt_one hσ
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
    have : ‖qOf σ * qOf σ ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      have := pow_le_one₀ (n := i) (norm_nonneg _) hq.le
      nlinarith [norm_nonneg (qOf σ), pow_nonneg (norm_nonneg (qOf σ)) i]
    rw [hi, norm_one] at this; exact lt_irrefl _ this
  · refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
    rw [qOf_pow, ← qOf_add] at hi
    obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one hi
    obtain ⟨h1, h2⟩ := real_mul_add_eq_int (c := a + i) (d := b) (n := n) hσ
      (by push_cast; linear_combination hn)
    exact h (-i) n ⟨by push_cast; linarith, h2⟩
  · refine qPochhammerInf_ne_zero _ hq fun i hi ↦ ?_
    have he : qOf σ / qOf (a * σ + b) * qOf σ ^ i = qOf (((1 + i - a : ℝ) : ℂ) * σ + (-b : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff (qOf_ne_zero _), qOf_pow, ← qOf_add, ← qOf_add]
      congr 1; push_cast; ring
    rw [he] at hi
    obtain ⟨n, hn⟩ := exists_int_of_qOf_eq_one hi
    obtain ⟨h1, h2⟩ := real_mul_add_eq_int (n := n) hσ hn
    exact h (1 + i) (-n) ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- `Θ_{(a − 1, b)}(σ) ≠ 0` unless `a, b ∈ ℤ` (`a, b` real, `σ ∈ ℍ`). -/
theorem thetaChar_sub_one_ne_zero (a b : ℝ) {σ : ℂ} (hσ : 0 < σ.im)
    (h : ∀ n m : ℤ, ¬ (a = n ∧ b = m)) : thetaChar ((a : ℂ) - 1) b σ ≠ 0 := by
  intro h0
  apply jtp_qOf_ne_zero a b hσ h
  rw [jtp_eq_thetaChar _ _ hσ, h0, mul_zero]

end QSeries.Modular
