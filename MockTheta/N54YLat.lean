module

public import MockTheta.N54YConj
public import MockTheta.N27DSeries
import Mathlib.Tactic

/-!
# v35 §3: the frame under the lattice shift `(z, y) → (zq, y/q)`

Notation of v34, v35 (`MockTheta.N37Defs`): `Q = (a, c₀, x)`, `z = e^{2πia}`, `y = −q·e^{2πic₀}`,
`Q⁺ = (a + x − 1, c₀ − x, x)` (there `z ↦ zq`, `y ↦ y/q`), `r = q/y − 1`.

* `n54_y_F_feq`: `𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²)` (the equation `L_y`);
* `n54_y_F_lat`: `𝔉(zq, y/q) = 1 + zq²(1 − y/q)·𝔉(zq², y)`;
* `n54_y_H_feq`: `H(v) − H(vq) = v·q^{1/4}·H(vq^{1/2})` (Lemma W of v30);
* `n54_y_Alat`, `n54_y_Llat`: `𝐀_lat(Q)`, `Λ_lat(Q)`;
* `n54_y_frame_lat`: **the frame under the lattice shift**, `𝐉(Q⁺) = Λ_lat(Q)·𝐉(Q)·𝐀_lat(Q)`.
-/

@[expose] public section

open Complex Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N20 MockTheta.N21 MockTheta.N27 MockTheta.N34 MockTheta.N37
  QSeries.Analytic QSeries.Modular

lemma n54_y_tri_succ (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h1 := n37_two_mul_tri n
  have h2 := n37_two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

lemma n54_y_F_hasSum {q : ℂ} (hq : ‖q‖ < 1) (z y : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * (y; q)_n) (n37_F z y q) :=
  (n37_F_summable hq z y).of_norm.hasSum

/-- **The equation `L_y`**: `𝔉(z) = 1 + zq·𝔉(zq) − zqy·𝔉(zq²)`. -/
theorem n54_y_F_feq {q : ℂ} (hq : ‖q‖ < 1) (z y : ℂ) :
    n37_F z y q = 1 + z * q * n37_F (z * q) y q - z * q * y * n37_F (z * q ^ 2) y q := by
  have h := (hasSum_nat_add_iff' 1).2 (n54_y_F_hasSum hq z y)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, qPochhammer_zero] at h
  have h2 := ((n54_y_F_hasSum hq (z * q) y).mul_left (z * q)).sub
    ((n54_y_F_hasSum hq (z * q ^ 2) y).mul_left (z * q * y))
  have e := h.unique (h2.congr_fun fun n ↦ ?_)
  · simp only [zero_mul, Nat.zero_div, mul_one] at e
    linear_combination e
  · rw [n54_y_tri_succ, qPochhammer_succ', pow_add, pow_succ, mul_pow, mul_pow, ← pow_mul]
    ring

/-- `𝔉(zq, y/q) = 1 + zq²(1 − y/q)·𝔉(zq², y)`. -/
theorem n54_y_F_lat {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (z y : ℂ) :
    n37_F (z * q) (y / q) q = 1 + z * q ^ 2 * (1 - y / q) * n37_F (z * q ^ 2) y q := by
  have h := (hasSum_nat_add_iff' 1).2 (n54_y_F_hasSum hq (z * q) (y / q))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, qPochhammer_zero] at h
  have h2 := (n54_y_F_hasSum hq (z * q ^ 2) y).mul_left (z * q ^ 2 * (1 - y / q))
  have e := h.unique (h2.congr_fun fun n ↦ ?_)
  · simp only [zero_mul, Nat.zero_div, mul_one] at e
    linear_combination e
  · rw [n54_y_tri_succ, qPochhammer_succ, div_mul_cancel₀ y hq0, pow_add, mul_pow, mul_pow,
      mul_pow, ← pow_mul]
    ring

/-- **Lemma W of v30**: `H(v) − H(vq) = v·q^{1/4}·H(vq^{1/2})`. -/
theorem n54_y_H_feq {x : ℂ} (hx : 0 < x.im) (v : ℂ) :
    n21_H x v - n21_H x (v * qOf x) = v * qOf (x / 4) * n21_H x (v * qOf (x / 2)) := by
  have hp : ‖cexp (π * I * x)‖ < 1 := by
    rw [show π * I * x = 2 * π * I * (x / 2) by ring]
    exact norm_qOf_lt_one (by simpa using hx)
  have h := n20_hh_feq hp (v * cexp (-(π * I * x / 2)))
  rw [n27_d_H_eq_hh, n27_d_H_eq_hh, n27_d_H_eq_hh]
  have e1 : v * qOf x * cexp (-(π * I * x / 2)) =
      v * cexp (-(π * I * x / 2)) * cexp (π * I * x) ^ 2 := by
    rw [qOf, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have e2 : v * qOf (x / 2) * cexp (-(π * I * x / 2)) =
      v * cexp (-(π * I * x / 2)) * cexp (π * I * x) := by
    rw [qOf]; ring_nf
  have e3 : v * cexp (-(π * I * x / 2)) * cexp (π * I * x) = v * qOf (x / 4) := by
    rw [qOf, mul_assoc, ← Complex.exp_add]; ring_nf
  rw [e1, e2, h, e3]

/-- `𝐀_lat(Q) = [1, q/y, (q/y)²; 0, −r, −r·q/y; 0, r·zq, r·(zq²/y − 1)]`, `r = q/y − 1`. -/
def n54_y_Alat (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let z := cexp (2 * π * I * a)
  let q := z9_Q x
  let y := n34_l_yv x c₀
  let r := q / y - 1
  !![1, q / y, (q / y) ^ 2; 0, -r, -r * (q / y); 0, r * (z * q), r * (z * q ^ 2 / y - 1)]

/-- `Λ_lat(Q) = [1, 0, 0; 0, 0, −1/r; 0, −1/r, 0]`. -/
def n54_y_Llat (x c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r := z9_Q x / n34_l_yv x c₀ - 1
  !![1, 0, 0; 0, 0, -(1 / r); 0, -(1 / r), 0]

/-- **The frame under the lattice shift** (v35 §3): for `Im x > 0` and `y ≠ q`,
`𝐉(Q⁺) = Λ_lat(Q)·𝐉(Q)·𝐀_lat(Q)`, `Q⁺ = (a + x − 1, c₀ − x, x)`. -/
theorem n54_y_frame_lat {x : ℂ} (hx : 0 < x.im) (a c₀ : ℂ) (hr : n34_l_yv x c₀ ≠ z9_Q x) :
    n37_frame x (a + x - 1) (c₀ - x) =
      n54_y_Llat x c₀ * n37_frame x a c₀ * n54_y_Alat x a c₀ := by
  have hq1 : ‖z9_Q x‖ < 1 := z9_norm_Q_lt_one hx
  have hq0 : z9_Q x ≠ 0 := Complex.exp_ne_zero _
  have hy0 : n34_l_yv x c₀ ≠ 0 := n54_y_yv_ne x c₀
  have hr0 : z9_Q x / n34_l_yv x c₀ - 1 ≠ 0 := by
    intro h; apply hr; field_simp at h; linear_combination -h
  have hqq : qOf x = z9_Q x := rfl
  have hE : cexp (2 * π * I * c₀) ≠ 0 := Complex.exp_ne_zero _
  have hyE : n34_l_yv x c₀ = -(z9_Q x * cexp (2 * π * I * c₀)) := by rw [n34_l_yv]; ring
  -- the new variables
  have ez : cexp (2 * π * I * (a + x - 1)) = cexp (2 * π * I * a) * z9_Q x := by
    rw [z9_Q, ← Complex.exp_add]
    exact n54_y_cexp_eq (-1) (by push_cast; ring)
  have ey : n34_l_yv x (c₀ - x) = n34_l_yv x c₀ / z9_Q x := by
    rw [eq_div_iff hq0, hyE, n34_l_yv, z9_Q]
    simp only [neg_mul, ← Complex.exp_add]
    congr 2; ring
  have eζ : n37_z1 (a + x - 1) (c₀ - x) = -(n37_z1 a c₀ * z9_Q x) := by
    have h : cexp (π * I * (a + x - 1 - (c₀ - x))) =
        cexp (π * I * (a - c₀) + 2 * π * I * x + π * I) := n54_y_cexp_eq (-1) (by push_cast; ring)
    rw [n37_z1, n37_z1, z9_Q, h, Complex.exp_add _ (π * I), Complex.exp_pi_mul_I, Complex.exp_add]
    ring
  have eμ : n37_mu x (a + x - 1) (c₀ - x) = -n37_mu x a c₀ := by
    rw [n37_mu, n37_mu, eζ, z9_Q]
    have h1 : cexp (-(2 * π * I * (c₀ - x))) = cexp (-(2 * π * I * c₀)) * cexp (2 * π * I * x) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1]
    have h2 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
    have h3 : cexp (2 * π * I * x) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  -- the relations between the variables
  have hζ2 : n37_z1 a c₀ ^ 2 = -(cexp (2 * π * I * a) * z9_Q x / n34_l_yv x c₀) := by
    rw [hyE]
    have h1 : n37_z1 a c₀ ^ 2 * cexp (2 * π * I * c₀) = cexp (2 * π * I * a) := by
      rw [n37_z1, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    field_simp
    linear_combination h1
  have hq4 : qOf (x / 4) ^ 4 = z9_Q x := by
    rw [qOf, z9_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2 : qOf (x / 2) = qOf (x / 4) ^ 2 := by
    rw [qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hμζ : n37_mu x a c₀ * n37_z1 a c₀ * qOf (x / 4) ^ 3 = -(z9_Q x / n34_l_yv x c₀) := by
    have h2 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
    have e2 : qOf (-(3 * x / 4)) * qOf (x / 4) ^ 3 = 1 := by
      rw [qOf, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
    have e3 : cexp (-(2 * π * I * c₀)) * cexp (2 * π * I * c₀) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [n37_mu, hyE]
    field_simp
    linear_combination (cexp (-(2 * π * I * c₀)) * cexp (2 * π * I * c₀)) * e2 + e3
  -- the functional equations
  have F0 := n54_y_F_feq hq1 (cexp (2 * π * I * a)) (n34_l_yv x c₀)
  have F1 := n54_y_F_feq hq1 (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀)
  have L0 := n54_y_F_lat hq1 hq0 (cexp (2 * π * I * a)) (n34_l_yv x c₀)
  have L1 := n54_y_F_lat hq1 hq0 (cexp (2 * π * I * a) * z9_Q x) (n34_l_yv x c₀)
  have Hs : ∀ v : ℂ, n21_H x (v * z9_Q x) =
      n21_H x v - v * qOf (x / 4) * n21_H x (v * qOf (x / 4) ^ 2) := by
    intro v; have := n54_y_H_feq hx v; rw [hqq, hq2] at this; linear_combination -this
  have H32 : ∀ v : ℂ, n21_H x (v * z9_Q x * qOf (x / 4) ^ 2) =
      (1 + v ^ 2 * z9_Q x) * n21_H x (v * qOf (x / 4) ^ 2) - v * qOf (x / 4) ^ 3 * n21_H x v := by
    intro v
    have h1 := n54_y_H_feq hx (v * qOf (x / 2))
    have h2 := n54_y_H_feq hx v
    rw [hqq, show v * qOf (x / 2) * z9_Q x = v * z9_Q x * qOf (x / 2) by ring,
      show v * qOf (x / 2) * qOf (x / 2) = v * z9_Q x by rw [hq2, ← hq4]; ring] at h1
    rw [hqq] at h2
    rw [hq2] at h1 h2
    rw [← hq4] at h1 h2 ⊢
    linear_combination -h1 + v * qOf (x / 4) ^ 3 * h2
  have hk : n37_mu x a c₀ * cexp (2 * π * I * a) * z9_Q x = n37_z1 a c₀ * qOf (x / 4) := by
    have hζ0 : n37_z1 a c₀ ≠ 0 := Complex.exp_ne_zero _
    have ht0 : qOf (x / 4) ≠ 0 := qOf_ne_zero _
    have h : (n37_mu x a c₀ * cexp (2 * π * I * a) * z9_Q x - n37_z1 a c₀ * qOf (x / 4)) *
        (n37_z1 a c₀ * qOf (x / 4) ^ 3) = 0 := by
      linear_combination cexp (2 * π * I * a) * z9_Q x * hμζ - z9_Q x * hζ2 -
        n37_z1 a c₀ ^ 2 * hq4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (mul_ne_zero hζ0 (pow_ne_zero 3 ht0)))
  rw [n37_frame, n37_frame, ez, ey, eζ, eμ, hq2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [n54_y_Llat, n54_y_Alat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, zero_mul, mul_zero, add_zero,
      zero_add, one_mul, mul_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, neg_neg]
  all_goals generalize cexp (2 * π * I * a) = z at *
  all_goals generalize n37_z1 a c₀ = ζ at *
  all_goals generalize n37_mu x a c₀ = μ at *
  all_goals generalize qOf (x / 4) = t at *
  all_goals generalize n34_l_yv x c₀ = y at *
  all_goals generalize z9_Q x = q at *
  · linear_combination (norm := skip) L0 + (q / y - 1) * F0
    field_simp
    ring
  · rw [show z * q * q ^ 2 = z * q ^ 3 by ring, show z * q * q = z * q ^ 2 by ring] at L1 F1
    rw [show z * q * q = z * q ^ 2 by ring]
    linear_combination (norm := skip) L1 + (q / y - 1) * F1 + ((q / y - 1) * (q / y)) * F0
    field_simp
    ring
  · have h := Hs (-ζ)
    simp only [neg_mul] at h
    linear_combination (norm := skip) h - n21_H x (-(ζ * t ^ 2)) * hk
    field_simp
    ring
  · have h := H32 (-ζ)
    simp only [neg_mul, neg_sq] at h ⊢
    linear_combination (norm := skip) -μ * h - n21_H x (-ζ) * hμζ -
      μ * q * n21_H x (-(ζ * t ^ 2)) * hζ2
    field_simp
    ring
  · have h := Hs ζ
    linear_combination (norm := skip) h + n21_H x (ζ * t ^ 2) * hk
    field_simp
    ring
  · have h := H32 ζ
    simp only [neg_mul, neg_neg] at ⊢
    linear_combination (norm := skip) μ * h - n21_H x ζ * hμζ + μ * q * n21_H x (ζ * t ^ 2) * hζ2
    field_simp
    ring

end MockTheta.N54
