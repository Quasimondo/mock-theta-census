module

public import MockTheta.N73DP49
public import MockTheta.N27EBasic
public import MockTheta.N27H2
public import MockTheta.N23P51
import Mathlib.Tactic

/-!
# Theta identities between the base `Q = e^{−2πix}` and the dual base `P² = e^{2πi/x}`

For `Im x < 0`, `z = e^{2πia}`, `T = e^{πi(2a−1)/x}`, directions `μ = e^{2πiα}`, `ν = e^{2πiα/x}`
(the pairing of Theorem 89 of v88):

* `n73d_jt`: Jacobi's imaginary transformation in the form
  `j(e^{2πiw}; Q) = (ix)^{−1/2}·e^{πi(w − ½ + x/2)²/x}·j(e^{2πiw/x}; P²)`;
* `n73d_ee_dual`: `𝔢(−T; ν, ν′)` at the base `P²` is `x·𝔢(z; μ, μ′)` at the base `Q`, with the
  elliptic function `𝔢` of v89 (`MockTheta.N20.n20_ee`): the identity `κ_y·e_P(−T) = e_Q(z)`
  of the proof of Theorem 89 of v88 (there the output `λ = 1`), here proved directly;
* `n73d_h_eq`: `j(T; P²)/j(−z; Q) = (ix)^{1/2}·e^{−πi(a − 1 + x/2)²/x}` (the function `h` of the
  proof of Lemma P59 of v88).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N27 QSeries.AppellLerch QSeries.Modular

variable {x : ℂ}

/-- `j(q·t⁻¹; q) = j(t; q)`. -/
lemma n73d_jTheta_q_div {q t : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ht : t ≠ 0) :
    jTheta q (q * t⁻¹) = jTheta q t := by
  rw [jTheta_mul_q hq0 hq (inv_ne_zero ht), jTheta_inv hq ht]
  field_simp

lemma n73d_P2_eq (x : ℂ) : n73e_P x ^ 2 = cexp (2 * π * I / x) := by
  rw [n73e_P, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73d_norm_P2 (hx : x.im < 0) : ‖n73e_P x ^ 2‖ < 1 := by
  have h := norm_qOf_lt_one (τ := -1 / -x) (by
    rw [neg_div_neg_eq, one_div, inv_im]
    exact div_pos (by linarith) (normSq_pos.2 (n27_x_ne_zero hx)))
  convert h using 2
  rw [n73d_P2_eq, qOf]; congr 1; field_simp

lemma n73d_P2_ne (x : ℂ) : n73e_P x ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)

lemma n73d_norm_Q (hx : x.im < 0) : ‖n73e_Q x‖ < 1 := by
  have h := norm_qOf_lt_one (τ := -x) (by simpa using hx)
  convert h using 2
  rw [n73e_Q, qOf]; congr 1; ring

lemma n73d_eQ_ne (x : ℂ) : n73e_Q x ≠ 0 := Complex.exp_ne_zero _

/-- **Jacobi's imaginary transformation** below the axis:
`j(e^{2πiw}; Q) = (ix)^{−1/2}·e^{πi(w − ½ + x/2)²/x}·j(e^{2πiw/x}; P²)`. -/
theorem n73d_jt (hx : x.im < 0) (w : ℂ) :
    jTheta (n73e_Q x) (cexp (2 * π * I * w)) =
      (I * x) ^ (-(1 / 2) : ℂ) * cexp (π * I * (w - 1 / 2 + x / 2) ^ 2 / x) *
        jTheta (n73e_P x ^ 2) (cexp (2 * π * I * w / x)) := by
  have hx0 := n27_x_ne_zero hx
  have hσ : 0 < (-x).im := by simpa using hx
  have h := n27_e_jTheta_transform hσ w
  have e1 : cexp (2 * π * I * -x) = n73e_Q x := by rw [n73e_Q]; congr 1; ring
  have e2 : n27_e_p (-x) ^ 2 = n73e_P x ^ 2 := by
    rw [n27_e_p_sq, n73d_P2_eq]; congr 1; field_simp
  have e3 : cexp (2 * π * I * w / -x) = (cexp (2 * π * I * w / x))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; field_simp
  have e4 : -(π * I * (w - 1 / 2 - -x / 2) ^ 2 / -x) = π * I * (w - 1 / 2 + x / 2) ^ 2 / x := by
    field_simp; ring
  rw [e1, e2, e3, n73d_jTheta_q_div (n73d_P2_ne x) (n73d_norm_P2 hx) (Complex.exp_ne_zero _),
    e4, show -I * -x = I * x by ring] at h
  exact h

/-- `(P²; P²)∞ = (ix)^{1/2}·P^{−1/12}·Q^{1/24}·(Q; Q)∞` in the notation of v88. -/
lemma n73d_eta (hx : x.im < 0) :
    qPochhammerInf (n73e_P x ^ 2) (n73e_P x ^ 2) =
      (I * x) ^ (1 / 2 : ℂ) * cexp (-(π * I / (12 * x))) * cexp (-(π * I * x / 12)) *
        qPochhammerInf (n73e_Q x) (n73e_Q x) := by
  have h := n27_h_eta3 hx
  have e1 : n27_Pp x (-(1 / 12)) = cexp (-(π * I / (12 * x))) := by
    rw [n27_Pp]; congr 1; field_simp
  have e2 : n27_Qp x (1 / 24) = cexp (-(π * I * x / 12)) := by
    rw [n27_Qp]; congr 1; ring
  rw [e1, e2] at h
  exact h

/-- The Gaussian factor `e^{πi(w − ½ + x/2)²/x}` of `n73d_jt`. -/
def n73d_ge (x w : ℂ) : ℂ := cexp (π * I * (w - 1 / 2 + x / 2) ^ 2 / x)

lemma n73d_ge_ne (x w : ℂ) : n73d_ge x w ≠ 0 := Complex.exp_ne_zero _

lemma n73d_cr (hx0 : x ≠ 0) : (I * x) ^ (-(1 / 2) : ℂ) * (I * x) ^ (1 / 2 : ℂ) = 1 := by
  rw [← Complex.cpow_add _ _ (mul_ne_zero I_ne_zero hx0)]; norm_num

lemma n73d_r2 (x : ℂ) : ((I * x) ^ (1 / 2 : ℂ)) ^ 2 = I * x := by
  have := Complex.cpow_nat_inv_pow (I * x) (n := 2) (by norm_num)
  simp at this ⊢

/-- The exponents in `n73d_ee_dual`. -/
lemma n73d_ee_key (hx0 : x ≠ 0) (α α' a : ℂ) :
    x * cexp (2 * π * I * α') *
        (n73d_ge x (α - α') * n73d_ge x (α + α' + a - 1 / 2) * n73d_ge x (a - 1 / 2)) =
      cexp (2 * π * I * α' / x) * (I * x) *
        (cexp (-(π * I / (12 * x))) * cexp (-(π * I * x / 12))) ^ 3 *
        (n73d_ge x (α + a - 1 / 2) * n73d_ge x (α' + a - 1 / 2) * n73d_ge x α * n73d_ge x α') := by
  have hI : I = cexp (π * I / 2) := by
    rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have h : cexp (2 * π * I * α') *
      (n73d_ge x (α - α') * n73d_ge x (α + α' + a - 1 / 2) * n73d_ge x (a - 1 / 2)) =
      cexp (2 * π * I * α' / x) * cexp (π * I / 2) *
        (cexp (-(π * I / (12 * x))) * cexp (-(π * I * x / 12))) ^ 3 *
        (n73d_ge x (α + a - 1 / 2) * n73d_ge x (α' + a - 1 / 2) * n73d_ge x α *
          n73d_ge x α') := by
    unfold n73d_ge
    simp only [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    field_simp
    ring
  linear_combination x * h - x * cexp (2 * π * I * α' / x) *
    (cexp (-(π * I / (12 * x))) * cexp (-(π * I * x / 12))) ^ 3 *
    (n73d_ge x (α + a - 1 / 2) * n73d_ge x (α' + a - 1 / 2) * n73d_ge x α * n73d_ge x α') * hI

/-- The algebra of `n73d_ee_dual`. -/
lemma n73d_alg {X c r m' n' P1 P2 J e1 e2 e3 e4 e5 e6 e7 A B C D F G H : ℂ} (hcr : c * r = 1)
    (hr2 : r ^ 2 = I * X)
    (key : X * m' * (e1 * e2 * e3) = n' * (I * X) * (P1 * P2) ^ 3 * (e4 * e5 * e6 * e7))
    (he : e4 * e5 * e6 * e7 ≠ 0) :
    n' * (r * P1 * P2 * J) ^ 3 * A * B * C / (D * F * G * H) =
      X * (m' * J ^ 3 * (c * e1 * A) * (c * e2 * B) * (c * e3 * C) /
        (c * e4 * D * (c * e5 * F) * (c * e6 * G) * (c * e7 * H))) := by
  have hc : c ≠ 0 := by rintro rfl; simp at hcr
  have e : X * (m' * J ^ 3 * (c * e1 * A) * (c * e2 * B) * (c * e3 * C) /
        (c * e4 * D * (c * e5 * F) * (c * e6 * G) * (c * e7 * H))) =
      (X * m' * (e1 * e2 * e3) * J ^ 3 * c ^ 3 / (c ^ 4 * (e4 * e5 * e6 * e7))) *
        (A * B * C / (D * F * G * H)) := by ring
  rw [e, key]
  have e' : n' * (I * X) * (P1 * P2) ^ 3 * (e4 * e5 * e6 * e7) * J ^ 3 * c ^ 3 /
      (c ^ 4 * (e4 * e5 * e6 * e7)) = n' * (r * P1 * P2 * J) ^ 3 := by
    generalize e4 * e5 * e6 * e7 = E at he ⊢
    have hr : r ≠ 0 := by rintro rfl; simp at hcr
    have hc' : c = r⁻¹ := eq_inv_of_mul_eq_one_left hcr
    rw [hc', ← hr2]
    field_simp
  rw [e']
  ring

/-- **The dual elliptic function.** For `Im x < 0`, `μ = e^{2πiα}`, `μ′ = e^{2πiα′}`,
`ν = e^{2πiα/x}`, `ν′ = e^{2πiα′/x}`, `z = e^{2πia}`, `T = e^{πi(2a−1)/x}`:
`𝔢(−T; ν, ν′) = x·𝔢(z; μ, μ′)`, `𝔢` at the base `P²` on the left and `Q` on the right. -/
theorem n73d_ee_dual (hx : x.im < 0) (α α' a : ℂ) :
    n20_ee (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (cexp (2 * π * I * α' / x))
        (-n73e_T x a) =
      x * n20_ee (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * α'))
        (cexp (2 * π * I * a)) := by
  have hx0 := n27_x_ne_zero hx
  -- the arguments as exponentials
  have q1 : cexp (2 * π * I * α) / cexp (2 * π * I * α') = cexp (2 * π * I * (α - α')) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have q2 : -(cexp (2 * π * I * α) * cexp (2 * π * I * α') * cexp (2 * π * I * a)) =
      cexp (2 * π * I * (α + α' + a - 1 / 2)) := by
    rw [show 2 * π * I * (α + α' + a - 1 / 2) = 2 * π * I * α + 2 * π * I * α' +
      2 * π * I * a - π * I by ring, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have q3 : -cexp (2 * π * I * a) = cexp (2 * π * I * (a - 1 / 2)) := by
    rw [show 2 * π * I * (a - 1 / 2) = 2 * π * I * a - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  have q4 : ∀ β : ℂ, -(cexp (2 * π * I * β) * cexp (2 * π * I * a)) =
      cexp (2 * π * I * (β + a - 1 / 2)) := fun β ↦ by
    rw [show 2 * π * I * (β + a - 1 / 2) = 2 * π * I * β + 2 * π * I * a - π * I by ring,
      Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have p1 : cexp (2 * π * I * α / x) / cexp (2 * π * I * α' / x) =
      cexp (2 * π * I * (α - α') / x) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have p2 : -(cexp (2 * π * I * α / x) * cexp (2 * π * I * α' / x) * -n73e_T x a) =
      cexp (2 * π * I * (α + α' + a - 1 / 2) / x) := by
    rw [n73e_T]; simp only [mul_neg, neg_neg]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have p3 : -(-n73e_T x a) = cexp (2 * π * I * (a - 1 / 2) / x) := by
    rw [neg_neg, n73e_T]; congr 1; ring
  have p4 : ∀ β : ℂ, -(cexp (2 * π * I * β / x) * -n73e_T x a) =
      cexp (2 * π * I * (β + a - 1 / 2) / x) := fun β ↦ by
    rw [n73e_T, mul_neg, neg_neg, ← Complex.exp_add]; congr 1; ring
  unfold n20_ee
  rw [q1, q2, q3, q4, q4, p1, p2, p3, p4, p4, n73d_jt hx (α - α'), n73d_jt hx (α + α' + a - 1 / 2),
    n73d_jt hx (a - 1 / 2), n73d_jt hx (α + a - 1 / 2), n73d_jt hx (α' + a - 1 / 2),
    n73d_jt hx α, n73d_jt hx α', n73d_eta hx]
  exact n73d_alg (n73d_cr hx0) (n73d_r2 x) (n73d_ee_key hx0 α α' a)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (n73d_ge_ne _ _) (n73d_ge_ne _ _)) (n73d_ge_ne _ _))
      (n73d_ge_ne _ _))

/-- **The function `h` of Lemma P59** (v88): `j(T; P²) = (ix)^{1/2}·e^{−πi(a − 1 + x/2)²/x}·
j(−z; Q)`. -/
theorem n73d_h_eq (hx : x.im < 0) (a : ℂ) :
    jTheta (n73e_P x ^ 2) (n73e_T x a) =
      (I * x) ^ (1 / 2 : ℂ) * cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) *
        jTheta (n73e_Q x) (-cexp (2 * π * I * a)) := by
  have hx0 := n27_x_ne_zero hx
  have q3 : -cexp (2 * π * I * a) = cexp (2 * π * I * (a - 1 / 2)) := by
    rw [show 2 * π * I * (a - 1 / 2) = 2 * π * I * a - π * I by ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  have hT : n73e_T x a = cexp (2 * π * I * (a - 1 / 2) / x) := by
    rw [n73e_T]; congr 1; ring
  rw [q3, n73d_jt hx, hT, show a - 1 / 2 - 1 / 2 + x / 2 = a - 1 + x / 2 by ring]
  have hcr : (I * x) ^ (1 / 2 : ℂ) * (I * x) ^ (-(1 / 2) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (mul_ne_zero I_ne_zero hx0)]; norm_num
  have he : cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) * cexp (π * I * (a - 1 + x / 2) ^ 2 / x)
      = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (-(jTheta (n73e_P x ^ 2) (cexp (2 * π * I * (a - 1 / 2) / x)))) *
    (cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) * cexp (π * I * (a - 1 + x / 2) ^ 2 / x) * hcr +
      he)

end MockTheta.N73
