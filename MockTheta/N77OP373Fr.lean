module

public import MockTheta.N77OP372
public import MockTheta.N54YLat
public import MockTheta.N54YConj
import Mathlib.Tactic

/-!
# v275 Lemma P373 (i), part 1: the four frame shifts

Coordinates `(x, a, c₀)` (`MockTheta.N37Defs`), `κ = c₀ + x/2`, `a₀ = a − ½`; `z = e(a)`,
`q = e(x)`, `y = −q·e(c₀)`. The lattice shifts are `σ₁ : a ↦ a + 1`, `σ_x : a ↦ a + x`,
`τ₁ : c₀ ↦ c₀ + 1`, `τ_x : c₀ ↦ c₀ + x`.

* `n77_oo_B q y z`: `𝐁_y = [1, 0, −1/(zq(1−y)); 0, 1/(1−y), 1/(zq(1−y)); 0, −y/(1−y), 0]`;
* `n77_oo_Ls μ = diag(1, μ⁻¹, −μ⁻¹)`, `n77_oo_Lt y μ = diag(1, −(1−y)/(yμ), (1−y)/(yμ))`;
* `n77_oo_AP`, `n77_oo_BP`, `n77_oo_LsP`, `n77_oo_LtP`: the same at a point `(x, a, c₀)`;
* `n77_oo_F_tau`: `(1 − y)·𝔉(z, yq) = 𝔉(z, y) − y·𝔉(zq, y)`;
* `n77_oo_frame_s1`, `n77_oo_frame_t1`, `n77_oo_frame_sx`, `n77_oo_frame_tx`: the frame shifts
  `𝐉(σ₁P) = Π𝐉(P)`, `𝐉(τ₁P) = Π𝐉(P)`, `𝐉(σ_xP) = Λ_σ𝐉(P)𝐀_y(P)`, `𝐉(τ_xP) = Λ_τ𝐉(P)𝐁_y(P)`;
* `n77_oo_AB_comm`: `𝐀_y(z)·𝐁_y(zq) = 𝐁_y(z)·𝐀_{yq}(z)`, and `n77_oo_B_inv` (the corrected
  `𝐁_y⁻¹`), `n77_oo_A_inv`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N34 MockTheta.N37 MockTheta.N54 QSeries.Analytic
  QSeries.Modular

/-- `𝐁_y(z) = [1, 0, −1/(zq(1−y)); 0, 1/(1−y), 1/(zq(1−y)); 0, −y/(1−y), 0]` (v275 §2). -/
def n77_oo_B (q y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, -(1 / (z * q * (1 - y))); 0, 1 / (1 - y), 1 / (z * q * (1 - y)); 0, -(y / (1 - y)), 0]

/-- The corrected inverse `𝐁_y⁻¹ = [1, 1, 1/y; 0, 0, −(1−y)/y; 0, zq(1−y), zq(1−y)/y]`. -/
def n77_oo_Bi (q y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1 / y; 0, 0, -((1 - y) / y); 0, z * q * (1 - y), z * q * (1 - y) / y]

/-- `𝐀_y⁻¹ = [1, 1, 0; 0, zq, 1; 0, −zqy, 0]`. -/
def n77_oo_Ai (q y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 0; 0, z * q, 1; 0, -(z * q * y), 0]

/-- `Λ_σ = diag(1, μ⁻¹, −μ⁻¹)`. -/
def n77_oo_Ls (μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, μ⁻¹, 0; 0, 0, -μ⁻¹]

/-- `Λ_τ = diag(1, −(1−y)/(yμ), (1−y)/(yμ))`. -/
def n77_oo_Lt (y μ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, -((1 - y) / (y * μ)), 0; 0, 0, (1 - y) / (y * μ)]

/-- `Π`: exchange of the last two coordinates. -/
def n77_oo_Pi : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- `𝐀_y(P)` at `P = (x, a, c₀)`. -/
def n77_oo_AP (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_A (z9_Q x) (n34_l_yv x c₀) (cexp (2 * π * I * a))

/-- `𝐁_y(P)` at `P = (x, a, c₀)`. -/
def n77_oo_BP (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_B (z9_Q x) (n34_l_yv x c₀) (cexp (2 * π * I * a))

/-- `Λ_σ(P)`. -/
def n77_oo_LsP (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n77_oo_Ls (n37_mu x a c₀)

/-- `Λ_τ(P)`. -/
def n77_oo_LtP (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_Lt (n34_l_yv x c₀) (n37_mu x a c₀)

/-! ### Algebra of `𝐀_y`, `𝐁_y` -/

lemma n77_oo_A_mul_Ai {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    n77_oo_A q y z * n77_oo_Ai q y z = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_A, n77_oo_Ai, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

lemma n77_oo_A_det {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (n77_oo_A q y z).det = 1 / (z * q * y) := by
  rw [Matrix.det_fin_three]; simp [n77_oo_A]

lemma n77_oo_A_det_ne {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (n77_oo_A q y z).det ≠ 0 := by
  rw [n77_oo_A_det hq hy hz]; simp [hq, hy, hz]

lemma n77_oo_A_inv {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (n77_oo_A q y z)⁻¹ = n77_oo_Ai q y z :=
  Matrix.inv_eq_right_inv (n77_oo_A_mul_Ai hq hy hz)

lemma n77_oo_B_mul_Bi {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    n77_oo_B q y z * n77_oo_Bi q y z = 1 := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_B, n77_oo_Bi, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

lemma n77_oo_B_det {q y z : ℂ} (hq : q ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    (n77_oo_B q y z).det = y / (z * q * (1 - y) ^ 2) := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  rw [Matrix.det_fin_three]; simp [n77_oo_B]; field_simp

lemma n77_oo_B_det_ne {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    (n77_oo_B q y z).det ≠ 0 := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  rw [n77_oo_B_det hq hy1 hz]; simp [hq, hy, hz, h1]

/-- The corrected inverse of `𝐁_y` (v275 §2, check note). -/
lemma n77_oo_B_inv {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    (n77_oo_B q y z)⁻¹ = n77_oo_Bi q y z :=
  Matrix.inv_eq_right_inv (n77_oo_B_mul_Bi hq hy hy1 hz)

/-- **`𝐀_y(z)·𝐁_y(zq) = 𝐁_y(z)·𝐀_{yq}(z)`**, i.e. `𝐀_y(P)𝐁_y(σ_xP) = 𝐁_y(P)𝐀_y(τ_xP)`. -/
theorem n77_oo_AB_comm {q y z : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (hy1 : y ≠ 1) (hz : z ≠ 0) :
    n77_oo_A q y z * n77_oo_B q y (z * q) = n77_oo_B q y z * n77_oo_A q (y * q) z := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [n77_oo_A, n77_oo_B, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

/-! ### The series under `y ↦ yq` -/

/-- `(1 − y)·𝔉(z, yq; q) = 𝔉(z, y; q) − y·𝔉(zq, y; q)` (from `(yq; q)ₙ(1 − y) = (y; q)ₙ₊₁`). -/
theorem n77_oo_F_tau {q : ℂ} (hq : ‖q‖ < 1) (z y : ℂ) :
    (1 - y) * n37_F z (y * q) q = n37_F z y q - y * n37_F (z * q) y q := by
  have h1 := (n54_y_F_hasSum hq z (y * q)).mul_left (1 - y)
  have h2 := (n54_y_F_hasSum hq z y).sub ((n54_y_F_hasSum hq (z * q) y).mul_left y)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have e : (1 - y) * (y * q; q)_n = (y; q)_n * (1 - y * q ^ n) := by
    rw [← qPochhammer_succ', qPochhammer_succ]
  rw [mul_pow]
  linear_combination (z ^ n * q ^ (n * (n + 1) / 2)) * e

/-! ### The frame shifts -/

lemma n77_oo_Pi_sq : n77_oo_Pi * n77_oo_Pi = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_oo_Pi, Matrix.mul_apply, Fin.sum_univ_three]

/-- `𝐉(τ₁P) = Π·𝐉(P)`. -/
theorem n77_oo_frame_t1 (x a c₀ : ℂ) : n37_frame x a (c₀ + 1) = n77_oo_Pi * n37_frame x a c₀ := by
  have h := n54_y_frame_shift x a (c₀ + 1)
  rw [add_sub_cancel_right] at h
  rw [h, ← Matrix.mul_assoc]
  change _ = (n77_oo_Pi * n77_oo_Pi) * _
  rw [n77_oo_Pi_sq, Matrix.one_mul]

/-- `𝐉(σ₁P) = Π·𝐉(P)`. -/
theorem n77_oo_frame_s1 (x a c₀ : ℂ) : n37_frame x (a + 1) c₀ = n77_oo_Pi * n37_frame x a c₀ := by
  have hz : cexp (2 * π * I * (a + 1)) = cexp (2 * π * I * a) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hz1 : n37_z1 (a + 1) c₀ = -n37_z1 a c₀ := by
    rw [n37_z1, n37_z1, show π * I * (a + 1 - c₀) = π * I * (a - c₀) + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hmu : n37_mu x (a + 1) c₀ = -n37_mu x a c₀ := by
    rw [n37_mu, n37_mu, hz1, inv_neg]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n37_frame, hz, hz1, hmu, n77_oo_Pi, Matrix.mul_apply, Fin.sum_univ_three]

/-- Common relations between `z`, `y`, `q`, `ζ₁`, `μ` and `t = q^{1/4}`. -/
lemma n77_oo_rels {x : ℂ} (a c₀ : ℂ) :
    qOf (x / 4) ^ 4 = z9_Q x ∧ qOf (x / 2) = qOf (x / 4) ^ 2 ∧
    n34_l_yv x c₀ = -(qOf (x / 4)) / (n37_mu x a c₀ * n37_z1 a c₀) ∧
    cexp (2 * π * I * a) = n37_z1 a c₀ / (n37_mu x a c₀ * qOf (x / 4) ^ 3) := by
  have hq4 : qOf (x / 4) ^ 4 = z9_Q x := by
    rw [qOf, z9_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2 : qOf (x / 2) = qOf (x / 4) ^ 2 := by
    rw [qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ0 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
  have ht0 : qOf (x / 4) ≠ 0 := qOf_ne_zero _
  have hE : cexp (2 * π * I * c₀) ≠ 0 := Complex.exp_ne_zero _
  have hμ : n37_mu x a c₀ * n37_z1 a c₀ * qOf (x / 4) ^ 3 * cexp (2 * π * I * c₀) = 1 := by
    have e2 : qOf (-(3 * x / 4)) * qOf (x / 4) ^ 3 = 1 := by
      rw [qOf, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
    have e3 : cexp (-(2 * π * I * c₀)) * cexp (2 * π * I * c₀) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [n37_mu]
    field_simp
    linear_combination (cexp (-(2 * π * I * c₀)) * cexp (2 * π * I * c₀)) * e2 + e3
  have hμ0 : n37_mu x a c₀ ≠ 0 := by
    intro h; rw [h] at hμ; simp at hμ
  have hζ2 : n37_z1 a c₀ ^ 2 * cexp (2 * π * I * c₀) = cexp (2 * π * I * a) := by
    rw [n37_z1, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  refine ⟨hq4, hq2, ?_, ?_⟩
  · rw [n34_l_yv, ← hq4]
    field_simp
    linear_combination -hμ
  · field_simp
    linear_combination (-(n37_mu x a c₀ * qOf (x / 4) ^ 3)) * hζ2 + n37_z1 a c₀ * hμ

/-- `H(vq) = H(v) − v·t·H(vt²)`, `t = q^{1/4}` (Lemma W of v30). -/
lemma n77_oo_Hs {x : ℂ} (hx : 0 < x.im) (v : ℂ) :
    n21_H x (v * z9_Q x) = n21_H x v - v * qOf (x / 4) * n21_H x (v * qOf (x / 4) ^ 2) := by
  obtain ⟨-, hq2, -, -⟩ := n77_oo_rels (x := x) 0 0
  have := n54_y_H_feq hx v
  rw [show qOf x = z9_Q x from rfl, hq2] at this
  linear_combination -this

/-- **The frame under `σ_x`** (v275 Lemma P373 (i)): for `Im x > 0`,
`𝐉(σ_xP) = Λ_σ(P)·𝐉(P)·𝐀_y(P)`. -/
theorem n77_oo_frame_sx {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) :
    n37_frame x (a + x) c₀ = n77_oo_LsP x a c₀ * n37_frame x a c₀ * n77_oo_AP x a c₀ := by
  obtain ⟨hq4, hq2, hy, hz⟩ := n77_oo_rels (x := x) a c₀
  have hq1 : ‖z9_Q x‖ < 1 := z9_norm_Q_lt_one hx
  have hζ0 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
  have ht0 : qOf (x / 4) ≠ 0 := qOf_ne_zero _
  have hμ0 : n37_mu x a c₀ ≠ 0 := by
    rw [n37_mu]; exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (qOf_ne_zero _))
      (inv_ne_zero hζ0)
  have ez : cexp (2 * π * I * (a + x)) = cexp (2 * π * I * a) * z9_Q x := by
    rw [z9_Q, ← Complex.exp_add]; ring_nf
  have eζ : n37_z1 (a + x) c₀ = n37_z1 a c₀ * qOf (x / 4) ^ 2 := by
    rw [← hq2, n37_z1, n37_z1, qOf, ← Complex.exp_add]; ring_nf
  have eμ : n37_mu x (a + x) c₀ = n37_mu x a c₀ / qOf (x / 4) ^ 2 := by
    rw [n37_mu, n37_mu, eζ]; field_simp
  have F0 := n54_y_F_feq hq1 (cexp (2 * π * I * a)) (n34_l_yv x c₀)
  have H1 := n77_oo_Hs hx (n37_z1 a c₀)
  have H2 := n77_oo_Hs hx (-n37_z1 a c₀)
  rw [n37_frame, n37_frame, ez, eζ, eμ, hq2,
    show n37_z1 a c₀ * qOf (x / 4) ^ 2 * qOf (x / 4) ^ 2 = n37_z1 a c₀ * z9_Q x by
      rw [← hq4]; ring,
    show cexp (2 * π * I * a) * z9_Q x * z9_Q x = cexp (2 * π * I * a) * z9_Q x ^ 2 by ring,
    show -(n37_z1 a c₀ * z9_Q x) = -n37_z1 a c₀ * z9_Q x by ring, H1, H2,
    show -(n37_z1 a c₀ * qOf (x / 4) ^ 2) = -n37_z1 a c₀ * qOf (x / 4) ^ 2 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [n77_oo_LsP, n77_oo_AP, n77_oo_Ls, n77_oo_A, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_mul,
      mul_zero, add_zero, zero_add, one_mul, mul_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, neg_neg]
  all_goals generalize n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) = F₀ at *
  all_goals generalize n37_F (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀) (z9_Q x) = F₁ at *
  all_goals generalize n37_F (cexp (2 * π * I * a) * z9_Q x ^ 2) (n34_l_yv x c₀) (z9_Q x) = F₂ at *
  all_goals generalize n21_H x (n37_z1 a c₀) = h₀ at *
  all_goals generalize n21_H x (n37_z1 a c₀ * qOf (x / 4) ^ 2) = h₁ at *
  all_goals generalize n21_H x (-n37_z1 a c₀) = k₀ at *
  all_goals generalize n21_H x (-n37_z1 a c₀ * qOf (x / 4) ^ 2) = k₁ at *
  all_goals generalize n37_mu x a c₀ = μ at *
  all_goals generalize n37_z1 a c₀ = ζ at *
  all_goals generalize qOf (x / 4) = t at *
  all_goals generalize n34_l_yv x c₀ = y at *
  all_goals generalize cexp (2 * π * I * a) = z at *
  all_goals generalize z9_Q x = q at *
  all_goals subst hy hz hq4
  all_goals try (field_simp; done)
  all_goals try (field_simp; ring; done)
  all_goals linear_combination (norm := skip) (-(μ ^ 2 / t ^ 2)) * F0
  all_goals field_simp
  all_goals ring

/-- **The frame under `τ_x`** (v275 Lemma P373 (i)): for `Im x > 0` and `y ≠ 1`,
`𝐉(τ_xP) = Λ_τ(P)·𝐉(P)·𝐁_y(P)`. -/
theorem n77_oo_frame_tx {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hy1 : n34_l_yv x c₀ ≠ 1) :
    n37_frame x a (c₀ + x) = n77_oo_LtP x a c₀ * n37_frame x a c₀ * n77_oo_BP x a c₀ := by
  obtain ⟨hq4, hq2, hy, hz⟩ := n77_oo_rels (x := x) a c₀
  have hq1 : ‖z9_Q x‖ < 1 := z9_norm_Q_lt_one hx
  have hζ0 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
  have ht0 : qOf (x / 4) ≠ 0 := qOf_ne_zero _
  have hμ0 : n37_mu x a c₀ ≠ 0 := by
    rw [n37_mu]; exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (qOf_ne_zero _))
      (inv_ne_zero hζ0)
  have hz0 : cexp (2 * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have hy0 : n34_l_yv x c₀ ≠ 0 := n54_y_yv_ne x c₀
  have h1y : 1 - n34_l_yv x c₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  set w := qOf (-(x / 2)) with hw
  have hwt : w * qOf (x / 4) ^ 2 = 1 := by
    rw [hw, ← hq2, qOf, qOf, ← Complex.exp_add]; ring_nf; simp
  have ey : n34_l_yv x (c₀ + x) = n34_l_yv x c₀ * z9_Q x := by
    rw [n34_l_yv, n34_l_yv, z9_Q]; rw [mul_add, Complex.exp_add]; ring
  have eζ : n37_z1 a (c₀ + x) = n37_z1 a c₀ * w := by
    rw [hw, n37_z1, n37_z1, qOf, ← Complex.exp_add]; ring_nf
  have eμ : n37_mu x a (c₀ + x) = n37_mu x a c₀ / qOf (x / 4) ^ 2 := by
    have hw0 : w ≠ 0 := qOf_ne_zero _
    have e1 : cexp (-(2 * π * I * (c₀ + x))) = cexp (-(2 * π * I * c₀)) * w ^ 2 := by
      rw [hw, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf
    rw [n37_mu, n37_mu, eζ, e1]
    field_simp
    linear_combination qOf (-(3 * x / 4)) * hwt
  clear_value w
  have G0 := n77_oo_F_tau hq1 (cexp (2 * π * I * a)) (n34_l_yv x c₀)
  have G1 := n77_oo_F_tau hq1 (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀)
  have F0 := n54_y_F_feq hq1 (cexp (2 * π * I * a)) (n34_l_yv x c₀)
  rw [show cexp (2 * π * I * a) * z9_Q x * z9_Q x = cexp (2 * π * I * a) * z9_Q x ^ 2 by ring]
    at G1
  have H1 := n77_oo_Hs hx (n37_z1 a c₀ * w)
  have H2 := n77_oo_Hs hx (-n37_z1 a c₀ * w)
  have e1 : ∀ v : ℂ, v * w * z9_Q x = v * qOf (x / 4) ^ 2 := fun v ↦ by
    rw [← hq4]; linear_combination v * qOf (x / 4) ^ 2 * hwt
  have e2 : ∀ v : ℂ, v * w * qOf (x / 4) ^ 2 = v := fun v ↦ by
    linear_combination v * hwt
  rw [e1, e2] at H1 H2
  rw [n37_frame, n37_frame, ey, eζ, eμ, hq2, e2,
    show -(n37_z1 a c₀ * w) = -n37_z1 a c₀ * w by ring,
    show n21_H x (n37_z1 a c₀ * w) = n21_H x (n37_z1 a c₀ * qOf (x / 4) ^ 2) +
      n37_z1 a c₀ * w * qOf (x / 4) * n21_H x (n37_z1 a c₀) by linear_combination -H1,
    show n21_H x (-n37_z1 a c₀ * w) = n21_H x (-n37_z1 a c₀ * qOf (x / 4) ^ 2) +
      -n37_z1 a c₀ * w * qOf (x / 4) * n21_H x (-n37_z1 a c₀) by linear_combination -H2,
    show -(n37_z1 a c₀ * qOf (x / 4) ^ 2) = -n37_z1 a c₀ * qOf (x / 4) ^ 2 by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [n77_oo_LtP, n77_oo_BP, n77_oo_Lt, n77_oo_B, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  all_goals generalize n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀ * z9_Q x) (z9_Q x) = E₀ at *
  all_goals generalize n37_F (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀ * z9_Q x) (z9_Q x) =
    E₁ at *
  all_goals generalize n37_F (cexp (2 * π * I * a)) (n34_l_yv x c₀) (z9_Q x) = F₀ at *
  all_goals generalize n37_F (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀) (z9_Q x) = F₁ at *
  all_goals generalize n37_F (cexp (2 * π * I * a) * z9_Q x ^ 2) (n34_l_yv x c₀) (z9_Q x) = F₂ at *
  all_goals generalize n21_H x (n37_z1 a c₀) = h₀ at *
  all_goals generalize n21_H x (n37_z1 a c₀ * qOf (x / 4) ^ 2) = h₁ at *
  all_goals generalize n21_H x (-n37_z1 a c₀) = k₀ at *
  all_goals generalize n21_H x (-n37_z1 a c₀ * qOf (x / 4) ^ 2) = k₁ at *
  all_goals generalize n37_mu x a c₀ = μ at *
  all_goals generalize n37_z1 a c₀ = ζ at *
  all_goals generalize qOf (x / 4) = t at *
  all_goals generalize n34_l_yv x c₀ = y at *
  all_goals generalize cexp (2 * π * I * a) = z at *
  all_goals generalize z9_Q x = q at *
  all_goals try (field_simp; done)
  all_goals try (linear_combination (norm := skip) (1 / (1 - y)) * G0; field_simp; ring; done)
  all_goals try (linear_combination (norm := skip) (1 / (1 - y)) * G1 -
    (1 / (z * q * (1 - y))) * F0; field_simp; ring; done)
  all_goals have hw' : w = 1 / t ^ 2 := by field_simp; linear_combination hwt
  all_goals clear hw
  all_goals subst hy hz hq4 hw'
  all_goals have h1y' : μ * ζ + t ≠ 0 := fun h ↦ h1y (by field_simp; linear_combination h)
  all_goals have h1y'' : t + ζ * μ ≠ 0 := by rw [add_comm, mul_comm]; exact h1y'
  all_goals field_simp
  all_goals ring_nf
  all_goals field_simp
  all_goals ring

end MockTheta.N77
