module

public import MockTheta.N27DSeries
import Mathlib.Tactic

/-!
# Proposition T of v39 and Proposition T′ of v59: the eigen-relations of `M(τ)`

For `Im τ < 0`, `P = e^{πi/τ}` (the `R̃` of v39), `R = e^{−πiτ}`, the matrix `M(τ)` of v39 §1
(`n27_M`) and the vectors `V₊(t) = (A₁(t), t·A₀(t))`, `V₋(t) = (B₁(t), −t·B₀(t))`:

* `n27_d_I_entry`: the entries of `M(τ)` by Theorem C of v12 at the modulus `1/τ` (Step 1 of the
  proof of Proposition T: `n27_I τ 0` is `n21_Il τ⁻¹ 0` by definition), written with the series
  `h(z) = Σ zᵐt^{m(m+1)/2}/(t²; t²)_m` in the bases `P` and `R`;
* `n27_d_M_eq`: `M(τ) = κ·[D₁, iP⁻¹D₂; iR·D₃, RP⁻¹D₄]`, `κ = ν·c·e^{−πi(τ−1)²/(8τ)}`, with
  `(1 + i)κ = ρ₊`, `(1 − i)κ = ρ₋` (`n27_d_kappa`; Steps 2 and 5);
* `n27_propT_i`: `M(τ)·V₊(P) = ρ₊·V₊(R)` (Proposition T (i), Steps 3 and 4 with Lemma W);
* `n27_propositionT2`: `M(τ)·V₋(P) = ρ₋·V₋(R)` (Proposition T′ of v59);
* `n27_d_det_M`: `det M(τ) = −x·R^{4/3}·P^{−4/3}`, `x = 1/τ` (Proposition T (ii));
* `n27_d_propT_iii`: `E = M(τ)·M(−1/τ)` has trace `0`, determinant `−1`, `E·V₊(R) = V₊(R)`,
  `E·V₋(R) = −V₋(R)`, and the fixed vectors of `E` are the multiples of `V₊(R)`
  (Proposition T (iii));
* `n27_propositionT`: (i), (ii), (iii) together.

The matrices are linear maps of `ℂ × ℂ` (`n27_lin`); determinant and trace are
`LinearMap.det`, `LinearMap.trace`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.Modular QSeries.Analytic

variable {τ : ℂ}

/-! ### Preliminaries -/

lemma n27_d_inv_im (hτ : τ.im < 0) : 0 < (τ⁻¹).im := by
  rw [inv_im]
  have h : 0 < normSq τ := normSq_pos.2 (fun h ↦ by simp [h] at hτ)
  exact div_pos (by linarith) h

lemma n27_d_ne (hτ : τ.im < 0) : τ ≠ 0 := fun h ↦ by simp [h] at hτ

lemma n27_d_arg_ne (hτ : τ.im < 0) : arg τ ≠ π := fun h ↦ by
  rw [arg_eq_pi_iff] at h; linarith [h.2]

/-- `τ^{−1/2} = √(1/τ)` for `Im τ < 0` (principal branches). -/
lemma n27_d_cpow_eq (hτ : τ.im < 0) : τ ^ (-(1 / 2) : ℂ) = z9_b τ⁻¹ := by
  rw [z9_b, Complex.sqrt, inv_cpow _ _ (n27_d_arg_ne hτ), cpow_neg]; norm_num

lemma n27_d_P_eq (τ : ℂ) : n27_P τ = cexp (π * I * τ⁻¹) := by
  rw [n27_P, div_eq_mul_inv]

lemma n27_d_R_eq (hτ : τ.im < 0) : n27_R τ = cexp (π * I * (-1 / τ⁻¹)) := by
  rw [n27_R]; congr 1; field_simp [n27_d_ne hτ]

lemma n27_d_norm_P (hτ : τ.im < 0) : ‖n27_P τ‖ < 1 := by
  rw [n27_d_P_eq, show π * I * τ⁻¹ = 2 * π * I * (τ⁻¹ / 2) by ring]
  exact norm_qOf_lt_one (by simpa using n27_d_inv_im hτ)

lemma n27_d_norm_R (hτ : τ.im < 0) : ‖n27_R τ‖ < 1 := by
  rw [n27_R, show -(π * I * τ) = 2 * π * I * (-τ / 2) by ring]
  exact norm_qOf_lt_one (by simp; linarith)

lemma n27_d_I_thmC (hτ : τ.im < 0) (v : ℂ) :
    n27_I τ 0 v = n21_c τ⁻¹ * cexp (-(π * I * v ^ 2 / 2)) * n21_D τ⁻¹ v := by
  have hX := n27_d_inv_im hτ
  obtain ⟨h1, h2⟩ := z9_arg_b hX
  have hδ : (0 : ℝ) < (π / 2 - arg (z9_b τ⁻¹)) / 2 := by linarith
  have hδ' : (π / 2 - arg (z9_b τ⁻¹)) / 2 < π / 2 - arg (z9_b τ⁻¹) := by linarith
  rw [n27_I, ← n21_I_eq_Il hX hδ hδ' (ν := 0) (by norm_num) v, n21_thmC hX hδ hδ' v]

/-- An entry of `M(τ)`: `I(A/b)` via Theorem C at the modulus `1/τ`, in terms of `h`. -/
lemma n27_d_I_entry (hτ : τ.im < 0) (A : ℂ) :
    n27_I τ 0 (A / n27_b τ) = n21_c τ⁻¹ * cexp (-(π * I * A ^ 2 / τ / 2)) *
      ((n20_hh (n27_P τ) (cexp (π * I * (2 * A - 1) / (2 * τ))) +
          n20_hh (n27_P τ) (-cexp (π * I * (2 * A - 1) / (2 * τ)))) / 2 *
        n20_hh (n27_R τ) (-cexp (π * I * (2 * A - τ) / 2)) +
       (n20_hh (n27_P τ) (cexp (π * I * (2 * A - 1) / (2 * τ))) -
          n20_hh (n27_P τ) (-cexp (π * I * (2 * A - 1) / (2 * τ)))) / 2 *
        n20_hh (n27_R τ) (cexp (π * I * (2 * A - τ) / 2))) := by
  have hX := n27_d_inv_im hτ
  have hτ0 := n27_d_ne hτ
  have hb := z9_b_ne_zero hX
  have hb2 := z9_b_sq hX
  rw [n27_d_I_thmC hτ, (n21_D_eq_H hX _).2, n21_He, n21_Ho]
  simp only [n27_d_H_eq_hh]
  rw [← n27_d_P_eq, ← n27_d_R_eq hτ, n27_b, n21_a_p_eq]
  have e1 : (A / (z9_b τ⁻¹)⁻¹) ^ 2 = A ^ 2 / τ := by
    rw [div_inv_eq_mul, mul_pow, hb2, div_eq_mul_inv]
  have e2 : cexp (π * I * (A / (z9_b τ⁻¹)⁻¹) * z9_b τ⁻¹) * cexp (-(π * I * τ⁻¹ / 2)) =
      cexp (π * I * (2 * A - 1) / (2 * τ)) := by
    rw [← Complex.exp_add]; congr 1
    rw [div_inv_eq_mul, show π * I * (A * z9_b τ⁻¹) * z9_b τ⁻¹ = π * I * A * z9_b τ⁻¹ ^ 2 by ring,
      hb2]
    field_simp; ring
  have e3 : cexp (-(π * I / τ⁻¹)) * cexp (π * I * (A / (z9_b τ⁻¹)⁻¹) / z9_b τ⁻¹) *
      cexp (-(π * I * (-1 / τ⁻¹) / 2)) = cexp (π * I * (2 * A - τ) / 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [div_inv_eq_mul]
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hb]
    field_simp; ring
  simp only [neg_mul]
  rw [e1, e2, e3, show π * I * (A ^ 2 / τ) / 2 = π * I * A ^ 2 / τ / 2 by ring]

lemma n27_d_exp_zpow (n : ℤ) {z w : ℂ} (h : z = n * (π / 2 * I) + w) :
    cexp z = I ^ n * cexp w := by
  rw [h, Complex.exp_add, Complex.exp_int_mul, exp_pi_div_two_mul_I]

lemma n27_d_args (hτ : τ.im < 0) :
    cexp (π * I * (2 * ((1 + τ) / 2 - 1) - 1) / (2 * τ)) = I / n27_P τ ∧
    cexp (π * I * (2 * ((1 + τ) / 2 - 1) - τ) / 2) = -I ∧
    cexp (π * I * (2 * ((1 + τ) / 2) - 1) / (2 * τ)) = I ∧
    cexp (π * I * (2 * ((1 + τ) / 2) - τ) / 2) = I ∧
    cexp (π * I * (2 * ((1 + τ) / 2 + τ - 1) - 1) / (2 * τ)) = -I / n27_P τ ∧
    cexp (π * I * (2 * ((1 + τ) / 2 + τ - 1) - τ) / 2) = -I / n27_R τ ∧
    cexp (π * I * (2 * ((1 + τ) / 2 + τ) - 1) / (2 * τ)) = -I ∧
    cexp (π * I * (2 * ((1 + τ) / 2 + τ) - τ) / 2) = I / n27_R τ := by
  have hτ0 := n27_d_ne hτ
  have hP : cexp (-(π * I / τ)) = (n27_P τ)⁻¹ := by rw [Complex.exp_neg, n27_P]
  have hR : cexp (π * I * τ) = (n27_R τ)⁻¹ := by rw [n27_R, Complex.exp_neg, inv_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n27_d_exp_zpow 1 (w := -(π * I / τ)) (by field_simp; ring), hP]; simp [div_eq_mul_inv]
  · rw [n27_d_exp_zpow (-1) (w := 0) (by push_cast; ring)]; simp
  · rw [n27_d_exp_zpow 1 (w := 0) (by field_simp; ring)]; simp
  · rw [n27_d_exp_zpow 1 (w := 0) (by push_cast; ring)]; simp
  · rw [n27_d_exp_zpow 3 (w := -(π * I / τ)) (by field_simp; push_cast; ring), hP]
    simp [div_eq_mul_inv, zpow_ofNat, pow_succ]
  · rw [n27_d_exp_zpow (-1) (w := π * I * τ) (by push_cast; ring), hR]
    simp [div_eq_mul_inv]
  · rw [n27_d_exp_zpow 3 (w := 0) (by field_simp; push_cast; ring)]
    simp [zpow_ofNat, pow_succ]
  · rw [n27_d_exp_zpow 1 (w := π * I * τ) (by push_cast; ring), hR]
    simp [div_eq_mul_inv]

lemma n27_d_gauss (hτ : τ.im < 0) :
    cexp (-(π * I * ((1 + τ) / 2) ^ 2 / τ / 2)) =
      -I * cexp (-(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2)) ∧
    cexp (-(π * I * ((1 + τ) / 2 + τ - 1) ^ 2 / τ / 2)) =
      I * n27_R τ * cexp (-(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2)) ∧
    cexp (-(π * I * ((1 + τ) / 2 + τ) ^ 2 / τ / 2)) =
      -n27_R τ * cexp (-(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2)) := by
  have hτ0 := n27_d_ne hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [n27_d_exp_zpow (-1) (w := -(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2))
      (by field_simp; push_cast; ring)]
    simp
  · rw [n27_d_exp_zpow 1 (w := -(π * I * τ) + -(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2))
      (by field_simp; push_cast; ring), Complex.exp_add, n27_R]
    simp; ring
  · rw [n27_d_exp_zpow (-2) (w := -(π * I * τ) + -(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2))
      (by field_simp; push_cast; ring), Complex.exp_add, n27_R]
    simp [zpow_neg]

lemma n27_d_exp_pi_four : cexp (π * I / 4) = (1 + I) / ((√2 : ℝ) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff h0]
  push_cast
  linear_combination (1 / 2 + I / 2) * h2

/-! ### The constant `κ` and the closed form of `M(τ)` -/

/-- `κ = ν·c·e^{−πiA₁²/(2τ)}`, `A₁ = (τ − 1)/2` (`ν` of v39 §1, `c` of Theorem C at `1/τ`). -/
def n27_d_kap (τ : ℂ) : ℂ :=
  n27_nu τ * n21_c τ⁻¹ * cexp (-(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2))

/-- `κ = i·τ^{−1/2}·2^{−1/2}·(R/P)^{1/6}` (Step 5 of the proof of Proposition T). -/
lemma n27_d_kap_eq (hτ : τ.im < 0) :
    n27_d_kap τ = I * z9_b τ⁻¹ / ((√2 : ℝ) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6)) := by
  have hτ0 := n27_d_ne hτ
  have hE : cexp (2 * π * I * τ / 48) * cexp (π * I / (24 * τ)) * cexp (-(π * I / 4)) *
      cexp (2 * π * I * (-τ⁻¹ / 24)) * cexp (2 * π * I * (-1 / τ⁻¹ / 24)) *
      cexp (-(π * I * ((1 + τ) / 2 - 1) ^ 2 / τ / 2)) = cexp (-(π * I * (τ + 1 / τ) / 6)) := by
    simp only [← Complex.exp_add]; congr 1; field_simp; ring
  unfold n27_d_kap n27_nu n21_c n27_b
  rw [qOf, qOf, div_inv_eq_mul]
  linear_combination (I * z9_b τ⁻¹ / ((√2 : ℝ) : ℂ)) * hE

/-- `(1 + i)·κ = ρ₊` and `(1 − i)·κ = ρ₋`. -/
lemma n27_d_kappa (hτ : τ.im < 0) :
    n27_d_kap τ * (1 + I) = n27_rhoP τ ∧ n27_d_kap τ * (1 - I) = n27_rhoM τ := by
  rw [n27_d_kap_eq hτ, n27_rhoP, n27_rhoM, n27_d_cpow_eq hτ, n27_d_exp_pi_four]
  constructor
  · ring
  · linear_combination
      -(z9_b τ⁻¹ / ((√2 : ℝ) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6))) * I_sq

/-- `D(x, y; u, v) = ½(x + y)·u + ½(x − y)·v`: the bracket of Theorem C in terms of `h`. -/
def n27_d_f (x y u v : ℂ) : ℂ := (x + y) / 2 * u + (x - y) / 2 * v

/-- **The closed form of `M(τ)`** (Steps 1, 2, 5 of the proof of Proposition T):
`M(τ) = κ·[D₁, iP⁻¹D₂; iR·D₃, RP⁻¹D₄]` with the brackets `D_k` of Theorem C at the four
arguments, in terms of `h(±i)`, `h(±i/t)` in the bases `t = P`, `t = R`. -/
lemma n27_d_M_eq (hτ : τ.im < 0) :
    n27_M τ = n27_lin
      (n27_d_kap τ * n27_d_f (n20_hh (n27_P τ) (I / n27_P τ))
        (n20_hh (n27_P τ) (-(I / n27_P τ))) (n20_hh (n27_R τ) I) (n20_hh (n27_R τ) (-I)))
      (I * n27_d_kap τ * (n27_P τ)⁻¹ * n27_d_f (n20_hh (n27_P τ) I) (n20_hh (n27_P τ) (-I))
        (n20_hh (n27_R τ) (-I)) (n20_hh (n27_R τ) I))
      (I * n27_R τ * n27_d_kap τ * n27_d_f (n20_hh (n27_P τ) (-(I / n27_P τ)))
        (n20_hh (n27_P τ) (I / n27_P τ)) (n20_hh (n27_R τ) (I / n27_R τ))
        (n20_hh (n27_R τ) (-(I / n27_R τ))))
      (n27_R τ * n27_d_kap τ * (n27_P τ)⁻¹ * n27_d_f (n20_hh (n27_P τ) (-I))
        (n20_hh (n27_P τ) I) (n20_hh (n27_R τ) (-(I / n27_R τ)))
        (n20_hh (n27_R τ) (I / n27_R τ))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := n27_d_args hτ
  obtain ⟨g2, g3, g4⟩ := n27_d_gauss hτ
  rw [n27_M, n27_d_I_entry hτ, n27_d_I_entry hτ, n27_d_I_entry hτ, n27_d_I_entry hτ,
    a1, a2, a3, a4, a5, a6, a7, a8, g2, g3, g4]
  simp only [neg_div, neg_neg, n27_d_f, n27_d_kap]
  congr 1 <;> ring

/-! ### Proposition T (i) and Proposition T′ -/

/-- **Proposition T (i)** of v39: for `Im τ < 0`, `M(τ)·V₊(P) = ρ₊·V₊(R)`, with
`V₊(t) = (A₁(t), t·A₀(t))`, `P = e^{πi/τ}` (the `R̃` of v39), `R = e^{−πiτ}`,
`ρ₊ = i·e^{πi/4}τ^{−1/2}·(R/P)^{1/6} = e^{3πi/4}τ^{−1/2}R^{1/6}R̃^{−1/6}`.

Scope: `M(τ)` is `n27_M τ` (the integrals `n27_I τ 0` on the line `η = 0`, i.e. `n21_Il τ⁻¹ 0`
at the modulus `1/τ`, as in Step 1 of the text); `τ^{−1/2}` is the principal power. The proof
inserts Theorem C of v12 at the modulus `1/τ` into the four entries instead of the matrix
factorisation of Theorem 20 of v30 (Steps 2–4 of the text); the series identities are those of
Steps 3 and 4 and Lemma W of v30 in the base `P`.
[formalises: v39 Proposition T (i)] -/
theorem n27_propT_i {τ : ℂ} (hτ : τ.im < 0) :
    n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ) := by
  have hP := n27_d_norm_P hτ
  have hR := n27_d_norm_R hτ
  have hP0 : n27_P τ ≠ 0 := Complex.exp_ne_zero _
  have hR0 : n27_R τ ≠ 0 := Complex.exp_ne_zero _
  have hW := n20_hh_wronskian hP (I / n27_P τ)
  rw [show -(I / n27_P τ) * n27_P τ = -I by field_simp,
    show I / n27_P τ * n27_P τ = I by field_simp] at hW
  have hPP : n27_P τ * (n27_P τ)⁻¹ = 1 := mul_inv_cancel₀ hP0
  rw [← (n27_d_kappa hτ).1, n27_d_M_eq hτ, n27_lin_apply, n20_Vp, n20_Vp, n27_d_A1 hP,
    n27_d_A0 hP0 hP, n27_d_A1 hR, n27_d_A0 hR0 hR]
  simp only [neg_div, Prod.smul_mk, smul_eq_mul, n27_d_f]
  generalize n20_hh (n27_P τ) (I / n27_P τ) = ap at *
  generalize n20_hh (n27_P τ) (-(I / n27_P τ)) = am at *
  generalize n20_hh (n27_P τ) I = bp at *
  generalize n20_hh (n27_P τ) (-I) = bm at *
  generalize n20_hh (n27_R τ) (I / n27_R τ) = cp at *
  generalize n20_hh (n27_R τ) (-(I / n27_R τ)) = cm at *
  generalize n20_hh (n27_R τ) I = dp at *
  generalize n20_hh (n27_R τ) (-I) = dm at *
  generalize (n27_P τ)⁻¹ = Pi at *
  generalize n27_P τ = P at *
  generalize n27_R τ = R at *
  generalize n27_d_kap τ = k at *
  refine Prod.ext ?_ ?_ <;> dsimp only
  · linear_combination (k*(I + 1)*(P*Pi*dm*I - P*Pi*dp*I + dm + dp)/4) * hW + (-I*k*(am*bm*dm*I
        - am*bm*dm - am*bm*dp*I + am*bm*dp + 2*am*bp*dm*I - 2*am*bp*dp - ap*bp*dm*I - ap*bp*dm -
        ap*bp*dp*I - ap*bp*dp - 2*dm*I - 2*dm + 2*dp*I + 2*dp)/4) * hPP + (-k*(am*bm*dm -
        am*bm*dp + 2*am*bp*dm - ap*bp*dm - ap*bp*dp)/4) * I_sq
  · linear_combination (-R*k*(I + 1)*(-P*Pi*cm - P*Pi*cp + cm*I - cp*I)/4) * hW +
        (-R*k*(am*bm*cm*I - am*bm*cm + am*bm*cp*I - am*bm*cp + 2*am*bp*cm*I + 2*am*bp*cp -
        ap*bp*cm*I - ap*bp*cm + ap*bp*cp*I + ap*bp*cp - 2*cm*I - 2*cm - 2*cp*I - 2*cp)/4) * hPP +
        (R*k*(am*bm*cm + am*bm*cp - 2*am*bp*cp + ap*bp*cm - ap*bp*cp)/4) * I_sq

/-- **Proposition T′** of v59: for `Im τ < 0`, `M(τ)·V₋(P) = ρ₋·V₋(R)`, with
`V₋(t) = (B₁(t), −t·B₀(t))`, `ρ₋ = c(τ)·(R/P)^{1/6}`, `c(τ) = e^{πi/4}τ^{−1/2}`.

Scope: as `n27_propT_i` (`M(τ)` is `n27_M τ` with the integrals at the modulus `1/τ`,
`τ^{−1/2}` principal); the proof inserts Theorem C of v12 into the four entries instead of the
factorisation `M = c₁δ·Π·M̃·𝐡·σ` of the text, and uses Lemma W of v30 in the base `P`.
[formalises: v59 Proposition T′] -/
theorem n27_propositionT2 {τ : ℂ} (hτ : τ.im < 0) :
    n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ) := by
  have hP := n27_d_norm_P hτ
  have hR := n27_d_norm_R hτ
  have hP0 : n27_P τ ≠ 0 := Complex.exp_ne_zero _
  have hR0 : n27_R τ ≠ 0 := Complex.exp_ne_zero _
  have hW := n20_hh_wronskian hP (I / n27_P τ)
  rw [show -(I / n27_P τ) * n27_P τ = -I by field_simp,
    show I / n27_P τ * n27_P τ = I by field_simp] at hW
  have hPP : n27_P τ * (n27_P τ)⁻¹ = 1 := mul_inv_cancel₀ hP0
  rw [← (n27_d_kappa hτ).2, n27_d_M_eq hτ, n27_lin_apply, n20_Vm, n20_Vm, n27_d_B1 hP,
    n27_d_B0 hP0 hP, n27_d_B1 hR, n27_d_B0 hR0 hR]
  simp only [neg_div, Prod.smul_mk, smul_eq_mul, n27_d_f]
  generalize n20_hh (n27_P τ) (I / n27_P τ) = ap at *
  generalize n20_hh (n27_P τ) (-(I / n27_P τ)) = am at *
  generalize n20_hh (n27_P τ) I = bp at *
  generalize n20_hh (n27_P τ) (-I) = bm at *
  generalize n20_hh (n27_R τ) (I / n27_R τ) = cp at *
  generalize n20_hh (n27_R τ) (-(I / n27_R τ)) = cm at *
  generalize n20_hh (n27_R τ) I = dp at *
  generalize n20_hh (n27_R τ) (-I) = dm at *
  generalize (n27_P τ)⁻¹ = Pi at *
  generalize n27_P τ = P at *
  generalize n27_R τ = R at *
  generalize n27_d_kap τ = k at *
  refine Prod.ext ?_ ?_ <;> dsimp only
  · linear_combination (k*(I - 1)*(P*Pi*dm*I - P*Pi*dp*I - dm - dp)/4) * hW + (-I*k*(am*bm*dm*I
        + am*bm*dm - am*bm*dp*I - am*bm*dp + 2*am*bp*dm*I + 2*am*bp*dp - ap*bp*dm*I + ap*bp*dm -
        ap*bp*dp*I + ap*bp*dp - 2*dm*I + 2*dm + 2*dp*I - 2*dp)/4) * hPP + (-k*(am*bm*dm -
        am*bm*dp + 2*am*bp*dm - ap*bp*dm - ap*bp*dp)/4) * I_sq
  · linear_combination (R*k*(I - 1)*(P*Pi*cm + P*Pi*cp + cm*I - cp*I)/4) * hW +
        (-R*k*(am*bm*cm*I + am*bm*cm + am*bm*cp*I + am*bm*cp + 2*am*bp*cm*I - 2*am*bp*cp -
        ap*bp*cm*I + ap*bp*cm + ap*bp*cp*I - ap*bp*cp - 2*cm*I + 2*cm - 2*cp*I + 2*cp)/4) * hPP +
        (-R*k*(am*bm*cm + am*bm*cp - 2*am*bp*cp + ap*bp*cm - ap*bp*cp)/4) * I_sq

/-! ### Proposition T (ii): the determinant -/

lemma n27_d_toMatrix_lin (a b c d : ℂ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℂ) (Module.Basis.finTwoProd ℂ)
      (n27_lin a b c d) = !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]

lemma n27_d_det_lin (a b c d : ℂ) : LinearMap.det (n27_lin a b c d) = a * d - b * c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), n27_d_toMatrix_lin,
    Matrix.det_fin_two_of]

lemma n27_d_trace_lin (a b c d : ℂ) : LinearMap.trace ℂ _ (n27_lin a b c d) = a + d := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.finTwoProd ℂ), n27_d_toMatrix_lin,
    Matrix.trace_fin_two_of]

/-- `det M(τ) = 2R·P⁻¹·κ²` (Lemma W in the bases `P` and `R`). -/
lemma n27_d_det_M_kap (hτ : τ.im < 0) :
    LinearMap.det (n27_M τ) = 2 * n27_R τ * (n27_P τ)⁻¹ * n27_d_kap τ ^ 2 := by
  have hP := n27_d_norm_P hτ
  have hR := n27_d_norm_R hτ
  have hP0 : n27_P τ ≠ 0 := Complex.exp_ne_zero _
  have hW := n20_hh_wronskian hP (I / n27_P τ)
  rw [show -(I / n27_P τ) * n27_P τ = -I by field_simp,
    show I / n27_P τ * n27_P τ = I by field_simp] at hW
  have hR0 : n27_R τ ≠ 0 := Complex.exp_ne_zero _
  have hW2 := n20_hh_wronskian hR (I / n27_R τ)
  rw [show -(I / n27_R τ) * n27_R τ = -I by field_simp,
    show I / n27_R τ * n27_R τ = I by field_simp] at hW2
  rw [n27_d_M_eq hτ, n27_d_det_lin]
  simp only [n27_d_f]
  generalize n20_hh (n27_P τ) (I / n27_P τ) = ap at *
  generalize n20_hh (n27_P τ) (-(I / n27_P τ)) = am at *
  generalize n20_hh (n27_P τ) I = bp at *
  generalize n20_hh (n27_P τ) (-I) = bm at *
  generalize n20_hh (n27_R τ) (I / n27_R τ) = cp at *
  generalize n20_hh (n27_R τ) (-(I / n27_R τ)) = cm at *
  generalize n20_hh (n27_R τ) I = dp at *
  generalize n20_hh (n27_R τ) (-I) = dm at *
  generalize (n27_P τ)⁻¹ = Pi at *
  generalize n27_P τ = P at *
  generalize n27_R τ = R at *
  generalize n27_d_kap τ = k at *
  linear_combination (Pi*R*k^2*(cm*dm*I^2 + cm*dm - cm*dp*I^2 + cm*dp - cp*dm*I^2 + cp*dm +
        cp*dp*I^2 + cp*dp)/4) * hW + (-Pi*R*k^2*(am*bm*I^2 + am*bm + ap*bp*I^2 + ap*bp + 2*I^2 -
        2)/4) * hW2 + (-Pi*R*k^2*(am*bm*cm*dm - 2*am*bm*cm*dp - am*bm*cp*dp + 2*am*bm +
        2*am*bp*cm*dm + 2*am*bp*cp*dp - ap*bp*cm*dm - 2*ap*bp*cm*dp + ap*bp*cp*dp + 2*ap*bp -
        2*cm*dm - 2*cp*dp + 4)/4) * I_sq

/-- **Proposition T (ii)** of v39: `det M(τ) = −x·R^{4/3}·R̃^{−4/3}`, `x = 1/τ`,
`R^{4/3} = e^{−4πiτ/3}`, `R̃^{−4/3} = e^{−4πi/(3τ)}`. -/
theorem n27_d_det_M (hτ : τ.im < 0) :
    LinearMap.det (n27_M τ) =
      -τ⁻¹ * cexp (-(4 * π * I * τ / 3)) * cexp (-(4 * π * I / (3 * τ))) := by
  have hτ0 := n27_d_ne hτ
  have hb2 := z9_b_sq (n27_d_inv_im hτ)
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hE : n27_R τ * (n27_P τ)⁻¹ * cexp (-(π * I * (τ + 1 / τ) / 6)) ^ 2 =
      cexp (-(4 * π * I * τ / 3)) * cexp (-(4 * π * I / (3 * τ))) := by
    rw [n27_R, n27_P, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    simp only [← Complex.exp_add]; congr 1; field_simp; push_cast; ring
  rw [n27_d_det_M_kap hτ, n27_d_kap_eq hτ,
    show (I * z9_b τ⁻¹ / ((√2 : ℝ) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6))) ^ 2 =
      I ^ 2 * z9_b τ⁻¹ ^ 2 / ((√2 : ℝ) : ℂ) ^ 2 * cexp (-(π * I * (τ + 1 / τ) / 6)) ^ 2 by ring,
    I_sq, hb2, h2]
  linear_combination (-τ⁻¹) * hE

/-! ### Proposition T (iii): the doubled matrix `E = M(τ)·M(−1/τ)` -/

lemma n27_d_neg_inv_im (hτ : τ.im < 0) : (-1 / τ).im < 0 := by
  have h := n27_d_inv_im hτ
  rw [neg_div, one_div, neg_im]; linarith

lemma n27_d_R_neg_inv (τ : ℂ) : n27_R (-1 / τ) = n27_P τ := by
  rw [n27_R, n27_P]; congr 1; ring

lemma n27_d_P_neg_inv (hτ : τ.im < 0) : n27_P (-1 / τ) = n27_R τ := by
  rw [n27_R, n27_P]; congr 1; field_simp [n27_d_ne hτ]

/-- `τ^{−1/2}·(−1/τ)^{−1/2} = i` for `Im τ < 0` (principal powers). -/
lemma n27_d_cpow_mul (hτ : τ.im < 0) :
    τ ^ (-(1 / 2) : ℂ) * (-1 / τ) ^ (-(1 / 2) : ℂ) = I := by
  have hτ0 := n27_d_ne hτ
  have h1 : (-1 / τ) ≠ 0 := div_ne_zero (by norm_num) hτ0
  have hinv := n27_d_inv_im hτ
  have hlog : log τ + log (-1 / τ) = -(π * I) := by
    have harg : arg (-1 / τ) = -arg τ - π := by
      rw [neg_div, one_div, arg_neg_eq_arg_sub_pi_of_im_pos hinv, arg_inv]
      simp [n27_d_arg_ne hτ]
    apply Complex.ext
    · simp only [add_re, log_re, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, neg_zero, norm_div, norm_neg, norm_one, one_div, Real.log_inv,
        add_neg_cancel]
    · simp only [add_im, log_im, harg, neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero]
      ring
  rw [cpow_def_of_ne_zero hτ0, cpow_def_of_ne_zero h1, ← Complex.exp_add,
    show log τ * -(1 / 2) + log (-1 / τ) * -(1 / 2) = -(1 / 2) * (log τ + log (-1 / τ)) by ring,
    hlog, show -(1 / 2) * -(π * I) = π / 2 * I by ring, exp_pi_div_two_mul_I]

/-- `ρ₊(τ)·ρ₊(−1/τ) = 1` and `ρ₋(τ)·ρ₋(−1/τ) = −1` for `Im τ < 0`. -/
lemma n27_d_rho_mul (hτ : τ.im < 0) :
    n27_rhoP τ * n27_rhoP (-1 / τ) = 1 ∧ n27_rhoM τ * n27_rhoM (-1 / τ) = -1 := by
  have hτ0 := n27_d_ne hτ
  have hs := n27_d_cpow_mul hτ
  have he : cexp (π * I / 4) ^ 2 = I := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  have hE : cexp (-(π * I * (τ + 1 / τ) / 6)) * cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6)) =
      1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; field_simp; ring
  unfold n27_rhoP n27_rhoM
  constructor
  · rw [show I * (cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ)) * cexp (-(π * I * (τ + 1 / τ) / 6)) *
        (I * (cexp (π * I / 4) * (-1 / τ) ^ (-(1 / 2) : ℂ)) *
          cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6))) =
        I ^ 2 * cexp (π * I / 4) ^ 2 * (τ ^ (-(1 / 2) : ℂ) * (-1 / τ) ^ (-(1 / 2) : ℂ)) *
          (cexp (-(π * I * (τ + 1 / τ) / 6)) *
            cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6))) by ring, hs, he, hE, I_sq]
    linear_combination (-1) * I_sq
  · rw [show cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6)) *
        (cexp (π * I / 4) * (-1 / τ) ^ (-(1 / 2) : ℂ) *
          cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6))) =
        cexp (π * I / 4) ^ 2 * (τ ^ (-(1 / 2) : ℂ) * (-1 / τ) ^ (-(1 / 2) : ℂ)) *
          (cexp (-(π * I * (τ + 1 / τ) / 6)) *
            cexp (-(π * I * (-1 / τ + 1 / (-1 / τ)) / 6))) by ring, hs, he, hE]
    linear_combination I_sq

/-- A linear map of `ℂ × ℂ` with the eigenvectors `(x₁, y₁)` (eigenvalue `1`) and `(x₂, y₂)`
(eigenvalue `−1`), linearly independent, has trace `0`, and its fixed vectors are the multiples
of `(x₁, y₁)`. -/
lemma n27_d_eig_lin (f : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) {x₁ y₁ x₂ y₂ : ℂ} (hD : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (h₁ : f (x₁, y₁) = (x₁, y₁)) (h₂ : f (x₂, y₂) = -(x₂, y₂)) :
    LinearMap.trace ℂ _ f = 0 ∧ ∀ w, f w = w ↔ ∃ s : ℂ, w = s • (x₁, y₁) := by
  have hf : f = n27_lin (f (1, 0)).1 (f (0, 1)).1 (f (1, 0)).2 (f (0, 1)).2 := by
    apply LinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    ext <;> simp [mul_comm]
  generalize (f (1, 0)).1 = e₁₁ at hf
  generalize (f (0, 1)).1 = e₁₂ at hf
  generalize (f (1, 0)).2 = e₂₁ at hf
  generalize (f (0, 1)).2 = e₂₂ at hf
  subst hf
  simp only [n27_lin_apply, Prod.mk.injEq, Prod.neg_mk] at h₁ h₂
  obtain ⟨q1, q2⟩ := h₁
  obtain ⟨q3, q4⟩ := h₂
  refine ⟨?_, fun w ↦ ⟨fun hw ↦ ?_, ?_⟩⟩
  · rw [n27_d_trace_lin]
    refine (mul_eq_zero.1 ?_).resolve_right hD
    linear_combination y₂ * q1 - y₁ * q3 + x₁ * q4 - x₂ * q2
  · simp only [n27_lin_apply, Prod.ext_iff] at hw
    obtain ⟨q5, q6⟩ := hw
    have t1 : (x₁ * w.2 - y₁ * w.1) * x₂ = 0 := by
      linear_combination (-(1 : ℂ) / 2) * ((x₁ * y₂ - x₂ * y₁) * q5 -
        (w.1 * y₂ - w.2 * x₂) * q1 - (x₁ * w.2 - y₁ * w.1) * q3)
    have t2 : (x₁ * w.2 - y₁ * w.1) * y₂ = 0 := by
      linear_combination (-(1 : ℂ) / 2) * ((x₁ * y₂ - x₂ * y₁) * q6 -
        (w.1 * y₂ - w.2 * x₂) * q2 - (x₁ * w.2 - y₁ * w.1) * q4)
    have t : x₁ * w.2 - y₁ * w.1 = 0 := by
      refine (mul_eq_zero.1 (?_ : (x₁ * w.2 - y₁ * w.1) * (x₁ * y₂ - x₂ * y₁) = 0)).resolve_right hD
      linear_combination x₁ * t2 - y₁ * t1
    refine ⟨(w.1 * y₂ - w.2 * x₂) / (x₁ * y₂ - x₂ * y₁), Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_mk, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hD]
      linear_combination x₂ * t
    · simp only [Prod.smul_mk, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hD]
      linear_combination y₂ * t
  · rintro ⟨s, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, n27_lin_apply, Prod.mk.injEq]
    constructor
    · linear_combination s * q1
    · linear_combination s * q2

/-- **Proposition T (iii)** of v39: `E = M(τ)·M(−1/τ)` has trace `0` and determinant `−1`
(so the eigenvalues `+1`, `−1`), `E·V₊(R) = V₊(R)`, `E·V₋(R) = −V₋(R)`, and the
`(+1)`-eigenspace is spanned by `V₊(R)`. -/
theorem n27_d_propT_iii (hτ : τ.im < 0) :
    LinearMap.trace ℂ _ (n27_M τ ∘ₗ n27_M (-1 / τ)) = 0 ∧
    LinearMap.det (n27_M τ ∘ₗ n27_M (-1 / τ)) = -1 ∧
    (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vp (n27_R τ)) = n20_Vp (n27_R τ) ∧
    (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vm (n27_R τ)) = -n20_Vm (n27_R τ) ∧
    ∀ w : ℂ × ℂ, (n27_M τ ∘ₗ n27_M (-1 / τ)) w = w ↔ ∃ s : ℂ, w = s • n20_Vp (n27_R τ) := by
  have hτ' := n27_d_neg_inv_im hτ
  have hτ0 := n27_d_ne hτ
  obtain ⟨r1, r2⟩ := n27_d_rho_mul hτ
  have hRP := n27_d_R_neg_inv τ
  have hPR := n27_d_P_neg_inv hτ
  have hEp : (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vp (n27_R τ)) = n20_Vp (n27_R τ) := by
    have h := n27_propT_i hτ'
    rw [hPR, hRP] at h
    rw [LinearMap.comp_apply, h, map_smul, n27_propT_i hτ, smul_smul, mul_comm, r1, one_smul]
  have hEm : (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vm (n27_R τ)) = -n20_Vm (n27_R τ) := by
    have h := n27_propositionT2 hτ'
    rw [hPR, hRP] at h
    rw [LinearMap.comp_apply, h, map_smul, n27_propositionT2 hτ, smul_smul, mul_comm, r2,
      neg_one_smul]
  have hR := n27_d_norm_R hτ
  have hR0 : n27_R τ ≠ 0 := Complex.exp_ne_zero _
  have hD : n20_A1 (n27_R τ) * (-n27_R τ * n20_B0 (n27_R τ)) -
      n20_B1 (n27_R τ) * (n27_R τ * n20_A0 (n27_R τ)) ≠ 0 := by
    have hw := n20_wronskian hR0 hR
    rw [show n20_A1 (n27_R τ) * (-n27_R τ * n20_B0 (n27_R τ)) -
      n20_B1 (n27_R τ) * (n27_R τ * n20_A0 (n27_R τ)) = -n27_R τ * 2 by
        linear_combination (-n27_R τ) * hw]
    exact mul_ne_zero (neg_ne_zero.2 hR0) two_ne_zero
  obtain ⟨htr, heig⟩ := n27_d_eig_lin _ hD hEp hEm
  refine ⟨htr, ?_, hEp, hEm, heig⟩
  have hE : cexp (-(4 * π * I * τ / 3)) * cexp (-(4 * π * I / (3 * τ))) *
      (cexp (-(4 * π * I * (-1 / τ) / 3)) * cexp (-(4 * π * I / (3 * (-1 / τ))))) = 1 := by
    simp only [← Complex.exp_add]
    refine Eq.trans (congrArg cexp ?_) Complex.exp_zero
    field_simp; ring
  rw [LinearMap.det_comp, n27_d_det_M hτ, n27_d_det_M hτ', inv_div]
  linear_combination (-(τ⁻¹ * τ)) * hE - inv_mul_cancel₀ hτ0

/-- **Proposition T** of v39: for `Im τ < 0`, with `P = e^{πi/τ}` (the text's `R̃`),
`R = e^{−πiτ}`, `V(t) = V₊(t) = (A₁(t), t·A₀(t))`, `x = 1/τ`:
(i) `M(τ)·V(P) = ρ·V(R)`, `ρ = ρ₊ = e^{3πi/4}τ^{−1/2}R^{1/6}R̃^{−1/6}`;
(ii) `det M(τ) = −x·R^{4/3}·R̃^{−4/3}`;
(iii) `E = M(τ)·M(−1/τ)` has trace `0` and determinant `−1`, `E·V(R) = V(R)`, and `V(R)` spans
the `(+1)`-eigenspace of `E`.

Scope: `M(τ)` is `n27_M τ`, a linear map of `ℂ × ℂ` (the integrals `n27_I τ 0` at the modulus
`1/τ`, Step 1 of the text); `R^{4/3} = e^{−4πiτ/3}`, `R̃^{−4/3} = e^{−4πi/(3τ)}`, `τ^{−1/2}`
principal; `det`, `trace` are `LinearMap.det`, `LinearMap.trace`; "spans the (+1)-eigenspace" is
stated as: `E·w = w` iff `w` is a multiple of `V(R)`. In addition (iii) contains
`E·V₋(R) = −V₋(R)` (Proposition T′ of v59). The proof inserts Theorem C of v12 into the four
entries of `M` instead of going through Theorem 20 of v30 (the text's Step 2), so it does not
depend on Theorem 20.
[formalises: v39 Proposition T] -/
theorem n27_propositionT {τ : ℂ} (hτ : τ.im < 0) :
    n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ) ∧
    LinearMap.det (n27_M τ) =
      -τ⁻¹ * cexp (-(4 * π * I * τ / 3)) * cexp (-(4 * π * I / (3 * τ))) ∧
    (LinearMap.trace ℂ _ (n27_M τ ∘ₗ n27_M (-1 / τ)) = 0 ∧
      LinearMap.det (n27_M τ ∘ₗ n27_M (-1 / τ)) = -1 ∧
      (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vp (n27_R τ)) = n20_Vp (n27_R τ) ∧
      (n27_M τ ∘ₗ n27_M (-1 / τ)) (n20_Vm (n27_R τ)) = -n20_Vm (n27_R τ) ∧
      ∀ w : ℂ × ℂ, (n27_M τ ∘ₗ n27_M (-1 / τ)) w = w ↔ ∃ s : ℂ, w = s • n20_Vp (n27_R τ)) :=
  ⟨n27_propT_i hτ, n27_d_det_M hτ, n27_d_propT_iii hτ⟩

end MockTheta.N27
