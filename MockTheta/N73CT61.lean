module

public import MockTheta.N73CT58c
public import MockTheta.N57AP33
public import MockTheta.N19P306
import Mathlib.Tactic

/-!
# v70 Theorem 61 (b), (c): `φ₀`, `φ₁` at `r = −1` from the cusp `1`

(b) For `r = e^{πiτ′}`, `τ′ = 1 − 1/w`, `|Re w| ≤ c₀`, `Im w ≥ 1`: `φ₀(r)`, `φ₁(r)` are bounded
and tend to `1`, `−1` as `Im w → ∞`. From the laws (Ψ) of `ψ₁`, `ψ₀` (Theorem 16 of v24 with
the Mordell integrals of Theorem 17, `N19.n19_thm16`) solved for `(φ₀, φ₁)`, the bound and limit
of `α·L(r, α)` (Lemma P33), and Theorem 61 (a) on the line `Re w = 0` for the value of the
limit. (c) `Φ̃` is the only pair of its shape with the law of Theorem 28 that is bounded there.
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology MockTheta.N65 MockTheta.N6
  MockTheta.N26 MockTheta.N16 MockTheta.N19 MockTheta.N57
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

/-! ### Bounds for `ψ₀`, `ψ₁` -/

lemma n73c_norm_poch_q_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (n : ℕ) : ‖(-q; q)_n‖ ≤ 3 := by
  have hq1 : ‖q‖ < 1 := by linarith
  refine (QSeries.Analytic.norm_qPochhammer_le (-q) hq1 n).trans ?_
  rw [norm_neg]
  have h1 : ‖q‖ / (1 - ‖q‖) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  calc Real.exp (‖q‖ / (1 - ‖q‖)) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

lemma n73c_norm_psi1_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) : ‖n6_c101_psi1 q‖ ≤ 6 := by
  have hq0 := norm_nonneg q
  have hq1 : ‖q‖ < 1 := by linarith
  have hg := summable_geometric_of_lt_one hq0 hq1
  have hb : ∀ n : ℕ, ‖q ^ (n * (n + 1) / 2) * (-q; q)_n‖ ≤ 3 * ‖q‖ ^ n := by
    intro n
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (n73c_norm_poch_q_le hq n) (pow_le_pow_of_le_one hq0 hq1.le
      ((Nat.le_div_iff_mul_le (by norm_num)).2 (by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact Nat.mul_le_mul_left n (by omega)))) (by positivity) (by norm_num)
  refine (tsum_of_norm_bounded (hg.mul_left 3).hasSum hb).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  rw [mul_inv_le_iff₀ (by linarith)]; linarith

lemma n73c_norm_psi0_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) : ‖n6_c101_psi0 q‖ ≤ 6 * ‖q‖ := by
  have hq0 := norm_nonneg q
  have hq1 : ‖q‖ < 1 := by linarith
  have hg := summable_geometric_of_lt_one hq0 hq1
  have hb : ∀ n : ℕ, ‖q ^ ((n + 1) * (n + 2) / 2) * (-q; q)_n‖ ≤ 3 * ‖q‖ * ‖q‖ ^ n := by
    intro n
    rw [norm_mul, norm_pow, mul_comm, mul_assoc, ← pow_succ']
    exact mul_le_mul (n73c_norm_poch_q_le hq n) (pow_le_pow_of_le_one hq0 hq1.le
      ((Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith))) (by positivity) (by norm_num)
  refine (tsum_of_norm_bounded (hg.mul_left (3 * ‖q‖)).hasSum hb).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  rw [mul_inv_le_iff₀ (by linarith)]; nlinarith

/-! ### Solving the laws (Ψ) for `(φ₀, φ₁)` -/

lemma n73c_t_re {w : ℂ} : (n16_t w).re = 2 * π * w.im := by
  simp [n16_t]

lemma n73c_t_ne_zero {w : ℂ} (hw : 0 < w.im) : n16_t w ≠ 0 := fun h ↦ by
  have := n73c_t_re (w := w); rw [h] at this; simp at this; nlinarith [Real.pi_pos]

lemma n73c_cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [← cpow_nat_mul]; norm_num

lemma n73c_cc {w : ℂ} (hw : 0 < w.im) : n16_cP w ^ 2 + n16_cM w ^ 2 = π / n16_t w := by
  rw [n16_cP, n16_cM, n73c_cpow_half_sq, n73c_cpow_half_sq]
  have := n73c_t_ne_zero hw
  field_simp; ring

/-- `(φ₀, φ₁)` at `r = −p` from the laws (Ψ): `p^{−1/120}φ₀(−p) = (t/2π)(c₊X + c₋Y)`,
`p^{−49/120}φ₁(−p) = (t/2π)(c₋X − c₊Y)` with `X = 2q^{11/60}ψ₁ + M₁`, `Y = 2q^{−1/60}ψ₀ + M₀`. -/
lemma n73c_solve {w : ℂ} (hw : 0 < w.im) :
    qOf (-(-1 / w) / 240) * n6_c101_phi0 (-qOf (-1 / w / 2)) = n16_t w / (2 * π) *
      (n16_cP w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w)) + n16_M w 0) +
        n16_cM w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w)) + n16_M w 1)) ∧
    qOf (-49 * (-1 / w) / 240) * n6_c101_phi1 (-qOf (-1 / w / 2)) = n16_t w / (2 * π) *
      (n16_cM w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w)) + n16_M w 0) -
        n16_cP w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w)) + n16_M w 1)) := by
  obtain ⟨-, h2, -, h4⟩ := n19_thm16 hw
  have hcc := n73c_cc hw
  have ht := n73c_t_ne_zero hw
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set P₀ := qOf (-(-1 / w) / 240) * n6_c101_phi0 (-qOf (-1 / w / 2))
  set P₁ := qOf (-49 * (-1 / w) / 240) * n6_c101_phi1 (-qOf (-1 / w / 2))
  rw [h2, h4]
  constructor
  · rw [show n16_t w / (2 * π) * (n16_cP w * (-n16_M w 0 + 2 * n16_cP w * P₀ + 2 * n16_cM w * P₁ +
        n16_M w 0) + n16_cM w * (-n16_M w 1 + 2 * n16_cM w * P₀ - 2 * n16_cP w * P₁ +
        n16_M w 1)) = n16_t w / (2 * π) * (2 * (n16_cP w ^ 2 + n16_cM w ^ 2) * P₀) by ring, hcc]
    field_simp
  · rw [show n16_t w / (2 * π) * (n16_cM w * (-n16_M w 0 + 2 * n16_cP w * P₀ + 2 * n16_cM w * P₁ +
        n16_M w 0) - n16_cP w * (-n16_M w 1 + 2 * n16_cM w * P₀ - 2 * n16_cP w * P₁ +
        n16_M w 1)) = n16_t w / (2 * π) * (2 * (n16_cP w ^ 2 + n16_cM w ^ 2) * P₁) by ring, hcc]
    field_simp

/-! ### The constants `c_±·(60t/π)^{1/2}` -/

lemma n73c_arg_t_ne {w : ℂ} (hw : 0 < w.im) : (n16_t w).arg ≠ π := by
  intro h
  have := (Complex.arg_eq_pi_iff.1 h).1
  rw [n73c_t_re] at this; nlinarith [Real.pi_pos]

lemma n73c_k_eq {w : ℂ} (hw : 0 < w.im) {c : ℝ} (hc : 0 < c) :
    (π * c / (10 * n16_t w)) ^ (1 / 2 : ℂ) * (60 * n16_t w / π) ^ (1 / 2 : ℂ) =
      ((6 * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  have ht := n73c_t_ne_zero hw
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : π * c / (10 * n16_t w) = ((π * c / 10 : ℝ) : ℂ) * (n16_t w)⁻¹ := by
    push_cast; field_simp
  have hb : 60 * n16_t w / π = ((60 / π : ℝ) : ℂ) * n16_t w := by
    push_cast; field_simp
  have harg : (π * c / (10 * n16_t w)).arg + (60 * n16_t w / π).arg ∈ Ioc (-π) π := by
    rw [ha, hb, Complex.arg_real_mul _ (by positivity), Complex.arg_real_mul _ (by positivity),
      Complex.arg_inv, ite_eq_right_iff.mpr (fun h ↦ absurd h (n73c_arg_t_ne hw))]
    simp [Real.pi_pos, Real.pi_pos.le]
  rw [← Complex.mul_cpow harg]
  congr 1
  push_cast; field_simp; ring

/-- `k₊ = (6(5 + √5))^{1/2}`. -/
def n73c_kP : ℂ := ((6 * (5 + √5) : ℝ) : ℂ) ^ (1 / 2 : ℂ)

/-- `k₋ = (6(5 − √5))^{1/2}`. -/
def n73c_kM : ℂ := ((6 * (5 - √5) : ℝ) : ℂ) ^ (1 / 2 : ℂ)

lemma n73c_sqrt5_lt : √5 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma n73c_cP_mul {w : ℂ} (hw : 0 < w.im) :
    n16_cP w * (60 * n16_t w / π) ^ (1 / 2 : ℂ) = n73c_kP := by
  rw [n16_cP, n73c_kP]
  have := n73c_k_eq hw (c := 5 + √5) (by positivity)
  push_cast at this ⊢; exact this

lemma n73c_cM_mul {w : ℂ} (hw : 0 < w.im) :
    n16_cM w * (60 * n16_t w / π) ^ (1 / 2 : ℂ) = n73c_kM := by
  rw [n16_cM, n73c_kM]
  have := n73c_k_eq hw (c := 5 - √5) (by linarith [n73c_sqrt5_lt])
  push_cast at this ⊢; exact this

/-! ### The decomposition -/

/-- `r = e^{πi(1 − 1/w)}`. -/
def n73c_rr (w : ℂ) : ℂ := cexp (π * I * (1 - 1 / w))

lemma n73c_rr_eq (w : ℂ) : n73c_rr w = -qOf (-1 / w / 2) := by
  rw [n73c_rr, qOf, show π * I * (1 - 1 / w) = π * I + 2 * π * I * (-1 / w / 2) by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- The `ψ`-part of `p^{−1/120}φ₀(−p)`. -/
def n73c_A0 (w : ℂ) : ℂ := n16_t w / (2 * π) *
  (n16_cP w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w))) +
    n16_cM w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w))))

/-- The `ψ`-part of `p^{−49/120}φ₁(−p)`. -/
def n73c_A1 (w : ℂ) : ℂ := n16_t w / (2 * π) *
  (n16_cM w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w))) -
    n16_cP w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w))))

/-- `α = 10t`. -/
abbrev n73c_al (w : ℂ) : ℂ := 10 * n16_t w

/-- The Mordell part of `p^{−1/120}φ₀(−p)`. -/
def n73c_B0 (w : ℂ) : ℂ := (n73c_kP * (n73c_al w * n16_L (2 / 5) (n73c_al w)) +
  n73c_kM * (n73c_al w * n16_L (1 / 5) (n73c_al w))) / (20 * π)

/-- The Mordell part of `p^{−49/120}φ₁(−p)`. -/
def n73c_B1 (w : ℂ) : ℂ := (n73c_kM * (n73c_al w * n16_L (2 / 5) (n73c_al w)) -
  n73c_kP * (n73c_al w * n16_L (1 / 5) (n73c_al w))) / (20 * π)

lemma n73c_qOf_cancel (a : ℂ) : qOf a * qOf (-a) = 1 := by
  rw [← qOf_add, add_neg_cancel, qOf]; simp

lemma n73c_phi_decomp {w : ℂ} (hw : 0 < w.im) :
    n6_c101_phi0 (n73c_rr w) = qOf ((-1 / w) / 240) * (n73c_A0 w + n73c_B0 w) ∧
    n6_c101_phi1 (n73c_rr w) = qOf (49 * (-1 / w) / 240) * (n73c_A1 w + n73c_B1 w) := by
  obtain ⟨h0, h1⟩ := n73c_solve hw
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hkP := n73c_cP_mul hw
  have hkM := n73c_cM_mul hw
  have e0 : n73c_A0 w + n73c_B0 w = n16_t w / (2 * π) *
      (n16_cP w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w)) + n16_M w 0) +
        n16_cM w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w)) + n16_M w 1)) := by
    rw [n73c_A0, n73c_B0, ← hkP, ← hkM]
    simp only [n16_M, Matrix.cons_val_zero, Matrix.cons_val_one, n73c_al]
    field_simp; ring
  have e1 : n73c_A1 w + n73c_B1 w = n16_t w / (2 * π) *
      (n16_cM w * (2 * (qOf (11 * w / 60) * n6_c101_psi1 (qOf w)) + n16_M w 0) -
        n16_cP w * (2 * (qOf (-w / 60) * n6_c101_psi0 (qOf w)) + n16_M w 1)) := by
    rw [n73c_A1, n73c_B1, ← hkP, ← hkM]
    simp only [n16_M, Matrix.cons_val_zero, Matrix.cons_val_one, n73c_al]
    field_simp; ring
  rw [e0, e1, ← h0, ← h1, n73c_rr_eq, ← mul_assoc, ← mul_assoc]
  constructor
  · rw [show -(-1 / w) / 240 = -((-1 / w) / 240) by ring, n73c_qOf_cancel, one_mul]
  · rw [show -49 * (-1 / w) / 240 = -(49 * (-1 / w) / 240) by ring, n73c_qOf_cancel, one_mul]

/-! ### Bounds on `|Re w| ≤ c₀`, `Im w ≥ 1` -/

lemma n73c_norm_qOf_sig_le {w : ℂ} (hw : 0 < w.im) {a : ℝ} (ha : 0 ≤ a) :
    ‖qOf (a * (-1 / w) / 240)‖ ≤ 1 := by
  rw [norm_qOf]
  have h := im_neg_inv_pos hw
  have : (a * (-1 / w) / 240 : ℂ).im = a * (-1 / w).im / 240 := by
    simp [Complex.div_im, Complex.mul_im]
  rw [this]
  have := mul_nonneg ha h.le
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

lemma n73c_norm_t (w : ℂ) : ‖n16_t w‖ = 2 * π * ‖w‖ := by
  rw [n16_t, norm_neg, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]; norm_num

lemma n73c_norm_tc {w : ℂ} (hw : 0 < w.im) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 8) :
    ‖n16_t w * (π * c / (10 * n16_t w)) ^ (1 / 2 : ℂ)‖ ≤ 2 * (1 + ‖n16_t w‖) := by
  have ht := n73c_t_ne_zero hw
  have htn : 0 < ‖n16_t w‖ := norm_pos_iff.2 ht
  set x := ‖n16_t w * (π * c / (10 * n16_t w)) ^ (1 / 2 : ℂ)‖
  have hx2 : x ^ 2 = π * c / 10 * ‖n16_t w‖ := by
    simp only [x]
    rw [← norm_pow, mul_pow, n73c_cpow_half_sq]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg Real.pi_pos.le]
    rw [show ‖(10 : ℂ)‖ = 10 by norm_num]
    field_simp
  have hx0 : 0 ≤ x := norm_nonneg _
  have hπ := Real.pi_lt_d2
  have hk : π * c / 10 ≤ 4 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
  nlinarith

lemma n73c_q_small {w : ℂ} (hw : 1 ≤ w.im) : ‖qOf w‖ ≤ 1 / 2 := by
  rw [norm_qOf]
  have h1 : Real.exp (-2 * π * w.im) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9; norm_num; linarith
  linarith

lemma n73c_psi_parts {w : ℂ} (hw : 1 ≤ w.im) :
    ‖qOf (11 * w / 60) * n6_c101_psi1 (qOf w)‖ ≤ 6 * Real.exp (-(11 * π / 30 * w.im)) ∧
    ‖qOf (-w / 60) * n6_c101_psi0 (qOf w)‖ ≤ 6 * Real.exp (-(11 * π / 30 * w.im)) := by
  have hq := n73c_q_small hw
  constructor
  · rw [norm_mul, norm_qOf]
    have e : Real.exp (-2 * π * (11 * w / 60).im) = Real.exp (-(11 * π / 30 * w.im)) := by
      congr 1; simp; ring
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (n73c_norm_psi1_le hq) (Real.exp_pos _).le
  · rw [norm_mul, norm_qOf]
    have h := n73c_norm_psi0_le hq
    rw [norm_qOf] at h
    have e : Real.exp (-2 * π * (-w / 60).im) * Real.exp (-2 * π * w.im) =
        Real.exp (-(59 * π / 30 * w.im)) := by
      rw [← Real.exp_add]; congr 1; simp; ring
    have h3 : Real.exp (-(59 * π / 30 * w.im)) ≤ Real.exp (-(11 * π / 30 * w.im)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    calc Real.exp (-2 * π * (-w / 60).im) * ‖n6_c101_psi0 (qOf w)‖
        ≤ Real.exp (-2 * π * (-w / 60).im) * (6 * Real.exp (-2 * π * w.im)) := by gcongr
      _ = 6 * Real.exp (-(59 * π / 30 * w.im)) := by rw [← e]; ring
      _ ≤ _ := by gcongr

lemma n73c_A_bound {w : ℂ} (hw : 1 ≤ w.im) :
    ‖n73c_A0 w‖ ≤ 8 * (1 + ‖n16_t w‖) * Real.exp (-(11 * π / 30 * w.im)) ∧
    ‖n73c_A1 w‖ ≤ 8 * (1 + ‖n16_t w‖) * Real.exp (-(11 * π / 30 * w.im)) := by
  have hw0 : 0 < w.im := by linarith
  obtain ⟨h1, h0⟩ := n73c_psi_parts hw
  have hP := n73c_norm_tc hw0 (c := 5 + √5) (by positivity)
    (by linarith [n73c_sqrt5_lt])
  have hM := n73c_norm_tc hw0 (c := 5 - √5) (by linarith [n73c_sqrt5_lt]) (by
    linarith [Real.sqrt_nonneg 5])
  replace hP : ‖n16_t w * n16_cP w‖ ≤ 2 * (1 + ‖n16_t w‖) := by
    rw [n16_cP]; push_cast at hP; exact hP
  replace hM : ‖n16_t w * n16_cM w‖ ≤ 2 * (1 + ‖n16_t w‖) := by
    rw [n16_cM]; push_cast at hM; exact hM
  set E := Real.exp (-(11 * π / 30 * w.im))
  set T := ‖n16_t w‖
  have hE := Real.exp_pos (-(11 * π / 30 * w.im))
  have hT := norm_nonneg (n16_t w)
  have hπ := Real.pi_gt_three
  have key : ∀ x y : ℂ, ‖n16_t w * x‖ ≤ 2 * (1 + T) → ‖n16_t w * y‖ ≤ 2 * (1 + T) →
      ∀ a b : ℂ, ‖a‖ ≤ 6 * E → ‖b‖ ≤ 6 * E →
      ‖n16_t w / (2 * π) * (x * (2 * a) + y * (2 * b))‖ ≤ 8 * (1 + T) * E := by
    intro x y hx hy a b ha hb
    have e : n16_t w / (2 * π) * (x * (2 * a) + y * (2 * b)) =
        ((n16_t w * x) * a + (n16_t w * y) * b) / π := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_iff₀ Real.pi_pos]
    calc ‖n16_t w * x * a + n16_t w * y * b‖ ≤ ‖n16_t w * x‖ * ‖a‖ + ‖n16_t w * y‖ * ‖b‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul (n16_t w * x), norm_mul (n16_t w * y)]
      _ ≤ 2 * (1 + T) * (6 * E) + 2 * (1 + T) * (6 * E) := by gcongr
      _ ≤ _ := by
          have h0 : 0 ≤ (1 + T) * E := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hπ.le h0]
  constructor
  · exact key _ _ hP hM _ _ h1 h0
  · have := key _ _ hM (by rw [mul_neg, norm_neg]; exact hP) _ _ h1 h0
    rw [n73c_A1]
    convert this using 2; ring

lemma n73c_B_bound {w : ℂ} (hw : 0 < w.im) :
    ‖n73c_B0 w‖ ≤ (‖n73c_kP‖ * n57_C (2 / 5) + ‖n73c_kM‖ * n57_C (1 / 5)) / (20 * π) ∧
    ‖n73c_B1 w‖ ≤ (‖n73c_kM‖ * n57_C (2 / 5) + ‖n73c_kP‖ * n57_C (1 / 5)) / (20 * π) := by
  have hre : 0 < (n73c_al w).re := by
    simp only [n73c_al]; rw [Complex.mul_re, n73c_t_re]
    simp only [re_ofNat, im_ofNat, zero_mul, sub_zero]; positivity
  have h2 := (n57_lemmaP33 (r := 2 / 5) (Or.inr rfl)).2.1 _ hre
  have h1 := (n57_lemmaP33 (r := 1 / 5) (Or.inl rfl)).2.1 _ hre
  have hd : ‖(20 * π : ℂ)‖ = 20 * π := by
    rw [show (20 * π : ℂ) = ((20 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  constructor
  · rw [n73c_B0, norm_div, hd]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul n73c_kP, norm_mul n73c_kM]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  · rw [n73c_B1, norm_div, hd]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul n73c_kM, norm_mul n73c_kP]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

/-! ### Boundedness and limits -/

lemma n73c_qOf_sig_one (w : ℂ) : qOf ((-1 / w) / 240) = qOf (((1 : ℝ) : ℂ) * (-1 / w) / 240) := by
  push_cast; ring_nf

lemma n73c_qOf_sig_49 (w : ℂ) :
    qOf (49 * (-1 / w) / 240) = qOf (((49 : ℝ) : ℂ) * (-1 / w) / 240) := by
  push_cast; ring_nf

lemma n73c_norm_w_le {w : ℂ} {c₀ : ℝ} (hre : |w.re| ≤ c₀) (hw : 0 ≤ w.im) :
    ‖w‖ ≤ c₀ + w.im := by
  have := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw] at this; linarith

lemma n73c_lin_exp_le {Y b : ℝ} (hb : 0 < b) : Y * Real.exp (-(b * Y)) ≤ 1 / b := by
  have h := Real.add_one_le_exp (b * Y)
  have he := Real.exp_pos (b * Y)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he hb]
  nlinarith

/-- The `ψ`-parts are bounded by `8(1 + 2π(c₀ + Y))e^{−11πY/30}`. -/
lemma n73c_A_bound' {w : ℂ} {c₀ : ℝ} (hre : |w.re| ≤ c₀) (hw : 1 ≤ w.im) :
    ‖n73c_A0 w‖ ≤ 8 * (1 + 2 * π * (c₀ + w.im)) * Real.exp (-(11 * π / 30 * w.im)) ∧
    ‖n73c_A1 w‖ ≤ 8 * (1 + 2 * π * (c₀ + w.im)) * Real.exp (-(11 * π / 30 * w.im)) := by
  obtain ⟨h0, h1⟩ := n73c_A_bound hw
  have hT : ‖n16_t w‖ ≤ 2 * π * (c₀ + w.im) := by
    rw [n73c_norm_t]; gcongr; exact n73c_norm_w_le hre (by linarith)
  have hE := Real.exp_pos (-(11 * π / 30 * w.im))
  constructor
  · exact h0.trans (by gcongr)
  · exact h1.trans (by gcongr)

/-- `8(1 + 2π(c₀ + Y))e^{−11πY/30} ≤ 8(1 + 2π|c₀|) + 8·60/11`. -/
lemma n73c_A_const_le {Y c₀ : ℝ} (hY : 0 ≤ Y) :
    8 * (1 + 2 * π * (c₀ + Y)) * Real.exp (-(11 * π / 30 * Y)) ≤
      8 * (1 + 2 * π * |c₀|) + 8 * 60 / 11 := by
  have hb : (0 : ℝ) < 11 * π / 30 := by positivity
  have h1 := n73c_lin_exp_le (Y := Y) hb
  have hE := Real.exp_pos (-(11 * π / 30 * Y))
  have hE1 : Real.exp (-(11 * π / 30 * Y)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hc : c₀ ≤ |c₀| := le_abs_self c₀
  have e : 2 * π * (1 / (11 * π / 30)) = 60 / 11 := by field_simp; ring
  have hπ := Real.pi_pos
  have : 8 * (1 + 2 * π * (c₀ + Y)) * Real.exp (-(11 * π / 30 * Y)) ≤
      8 * (1 + 2 * π * |c₀|) * Real.exp (-(11 * π / 30 * Y)) +
        8 * (2 * π * (Y * Real.exp (-(11 * π / 30 * Y)))) := by
    have : 0 ≤ Real.exp (-(11 * π / 30 * Y)) := hE.le
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * π) this)]
  have h2 : 8 * (2 * π * (Y * Real.exp (-(11 * π / 30 * Y)))) ≤ 8 * 60 / 11 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * π)
    rw [e] at this; linarith
  have h3 : 8 * (1 + 2 * π * |c₀|) * Real.exp (-(11 * π / 30 * Y)) ≤ 8 * (1 + 2 * π * |c₀|) := by
    have : 0 ≤ 8 * (1 + 2 * π * |c₀|) := by positivity
    nlinarith
  linarith

lemma n73c_phi_bound (c₀ : ℝ) : ∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ c₀ → 1 ≤ w.im →
    ‖n6_c101_phi0 (n73c_rr w)‖ ≤ C ∧ ‖n6_c101_phi1 (n73c_rr w)‖ ≤ C := by
  set D := 8 * (1 + 2 * π * |c₀|) + 8 * 60 / 11
  set B := max ((‖n73c_kP‖ * n57_C (2 / 5) + ‖n73c_kM‖ * n57_C (1 / 5)) / (20 * π))
    ((‖n73c_kM‖ * n57_C (2 / 5) + ‖n73c_kP‖ * n57_C (1 / 5)) / (20 * π))
  refine ⟨D + B, fun w hre hY ↦ ?_⟩
  have hw : 0 < w.im := by linarith
  obtain ⟨d0, d1⟩ := n73c_phi_decomp hw
  obtain ⟨a0, a1⟩ := n73c_A_bound' hre hY
  obtain ⟨b0, b1⟩ := n73c_B_bound hw
  have hD := n73c_A_const_le (c₀ := c₀) hw.le
  have q0 := n73c_norm_qOf_sig_le hw (a := 1) (by norm_num)
  have q1 := n73c_norm_qOf_sig_le hw (a := 49) (by norm_num)
  rw [← n73c_qOf_sig_one] at q0
  rw [← n73c_qOf_sig_49] at q1
  constructor
  · rw [d0, norm_mul]
    calc _ ≤ 1 * (‖n73c_A0 w‖ + ‖n73c_B0 w‖) :=
          mul_le_mul q0 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (D + B) := by
          gcongr
          · exact a0.trans hD
          · exact b0.trans (le_max_left _ _)
      _ = D + B := one_mul _
  · rw [d1, norm_mul]
    calc _ ≤ 1 * (‖n73c_A1 w‖ + ‖n73c_B1 w‖) :=
          mul_le_mul q1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (D + B) := by
          gcongr
          · exact a1.trans hD
          · exact b1.trans (le_max_right _ _)
      _ = D + B := one_mul _

/-- The filter `Im w → ∞` with `|Re w| ≤ c₀`. -/
abbrev n73c_F (c₀ : ℝ) : Filter ℂ := comap Complex.im atTop ⊓ 𝓟 {w : ℂ | |w.re| ≤ c₀}

lemma n73c_ev_im (c₀ Y₀ : ℝ) : ∀ᶠ w in n73c_F c₀, Y₀ ≤ w.im ∧ |w.re| ≤ c₀ := by
  have h1 : ∀ᶠ w in n73c_F c₀, Y₀ ≤ w.im :=
    inf_le_left (b := 𝓟 {w : ℂ | |w.re| ≤ c₀}) (preimage_mem_comap (Ici_mem_atTop Y₀))
  have h2 : ∀ᶠ w in n73c_F c₀, |w.re| ≤ c₀ := inf_le_right (a := comap Complex.im atTop)
    (mem_principal_self _)
  exact h1.and h2

lemma n73c_tendsto_im (c₀ : ℝ) : Tendsto Complex.im (n73c_F c₀) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma n73c_tendsto_A (c₀ : ℝ) :
    Tendsto n73c_A0 (n73c_F c₀) (𝓝 0) ∧ Tendsto n73c_A1 (n73c_F c₀) (𝓝 0) := by
  have hb : (0 : ℝ) < 11 * π / 30 := by positivity
  have hg : Tendsto (fun Y : ℝ ↦ 8 * (1 + 2 * π * (c₀ + Y)) * Real.exp (-(11 * π / 30 * Y)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℝ ↦ Real.exp (-(11 * π / 30 * Y))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hb)
    have h2 : Tendsto (fun Y : ℝ ↦ (11 * π / 30 * Y) ^ 1 * Real.exp (-(11 * π / 30 * Y)))
        atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hb)
    have h3 := (h1.const_mul (8 * (1 + 2 * π * c₀))).add (h2.const_mul (8 * 60 / 11))
    rw [mul_zero, mul_zero, add_zero] at h3
    refine h3.congr fun Y ↦ ?_
    simp only [pow_one]
    field_simp; ring
  have hgc := hg.comp (n73c_tendsto_im c₀)
  obtain ⟨-, -⟩ := (⟨(), ()⟩ : Unit × Unit)
  constructor
  · refine squeeze_zero_norm' ?_ hgc
    filter_upwards [n73c_ev_im c₀ 1] with w hw
    exact (n73c_A_bound' hw.2 hw.1).1
  · refine squeeze_zero_norm' ?_ hgc
    filter_upwards [n73c_ev_im c₀ 1] with w hw
    exact (n73c_A_bound' hw.2 hw.1).2

lemma n73c_tendsto_al (c₀ : ℝ) :
    Tendsto n73c_al (n73c_F c₀) (comap (‖·‖) atTop ⊓ 𝓟 {α : ℂ | 0 < α.re}) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · refine tendsto_atTop_mono' _ ?_ ((n73c_tendsto_im c₀).const_mul_atTop
      (by positivity : (0 : ℝ) < 20 * π))
    filter_upwards [n73c_ev_im c₀ 0] with w hw
    simp only [Function.comp, n73c_al, norm_mul, n73c_norm_t]
    rw [show ‖(10 : ℂ)‖ = 10 by norm_num]
    have := Complex.im_le_norm w
    nlinarith [Real.pi_pos]
  · filter_upwards [n73c_ev_im c₀ 1] with w hw
    simp only [n73c_al]
    rw [Complex.mul_re, n73c_t_re]; simp; nlinarith [Real.pi_pos]

lemma n73c_tendsto_sig (c₀ : ℝ) : Tendsto (fun w : ℂ ↦ -1 / w) (n73c_F c₀) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (n73c_tendsto_im c₀))
  filter_upwards [n73c_ev_im c₀ 1] with w hw
  simp only [Function.comp, norm_div, norm_neg, norm_one]
  rw [one_div]
  exact inv_anti₀ (by linarith) (Complex.im_le_norm w)

lemma n73c_tendsto_qOf {a : ℂ} (c₀ : ℝ) :
    Tendsto (fun w : ℂ ↦ qOf (a * (-1 / w) / 240)) (n73c_F c₀) (𝓝 1) := by
  have hc : Continuous fun z : ℂ ↦ qOf (a * z / 240) := by
    unfold qOf; fun_prop
  have := (hc.tendsto 0).comp (n73c_tendsto_sig c₀)
  convert this using 2
  · rfl
  · rw [mul_zero, zero_div, qOf, mul_zero, Complex.exp_zero]

/-- The limit values `ℓ₀ = (k₊C(2/5) + k₋C(1/5))/(20π)`, `ℓ₁ = (k₋C(2/5) − k₊C(1/5))/(20π)`. -/
def n73c_l0 : ℂ := (n73c_kP * n57_C (2 / 5) + n73c_kM * n57_C (1 / 5)) / (20 * π)

/-- See `n73c_l0`. -/
def n73c_l1 : ℂ := (n73c_kM * n57_C (2 / 5) - n73c_kP * n57_C (1 / 5)) / (20 * π)

lemma n73c_tendsto_phi_l (c₀ : ℝ) :
    Tendsto (fun w ↦ n6_c101_phi0 (n73c_rr w)) (n73c_F c₀) (𝓝 n73c_l0) ∧
    Tendsto (fun w ↦ n6_c101_phi1 (n73c_rr w)) (n73c_F c₀) (𝓝 n73c_l1) := by
  have hL2 := ((n57_lemmaP33 (r := 2 / 5) (Or.inr rfl)).2.2).comp (n73c_tendsto_al c₀)
  have hL1 := ((n57_lemmaP33 (r := 1 / 5) (Or.inl rfl)).2.2).comp (n73c_tendsto_al c₀)
  obtain ⟨hA0, hA1⟩ := n73c_tendsto_A c₀
  have hB0 : Tendsto n73c_B0 (n73c_F c₀) (𝓝 n73c_l0) := by
    have := ((hL2.const_mul n73c_kP).add (hL1.const_mul n73c_kM)).div_const (20 * π : ℂ)
    exact this
  have hB1 : Tendsto n73c_B1 (n73c_F c₀) (𝓝 n73c_l1) := by
    have := ((hL2.const_mul n73c_kM).sub (hL1.const_mul n73c_kP)).div_const (20 * π : ℂ)
    exact this
  have hev := n73c_ev_im c₀ 1
  constructor
  · have := (n73c_tendsto_qOf (a := 1) c₀).mul (hA0.add hB0)
    rw [one_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hev] with w hw
    rw [(n73c_phi_decomp (by linarith : 0 < w.im)).1, one_mul]
  · have := (n73c_tendsto_qOf (a := 49) c₀).mul (hA1.add hB1)
    rw [one_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hev] with w hw
    rw [(n73c_phi_decomp (by linarith : 0 < w.im)).2]

/-- On the ray `w = iy`: `r = −e^{−π/y}`. -/
lemma n73c_rr_ray {y : ℝ} (hy : 0 < y) :
    n73c_rr ((y : ℂ) * I) = -((Real.exp (-(π / y)) : ℝ) : ℂ) := by
  rw [n73c_rr, Complex.ofReal_exp]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [show π * I * (1 - 1 / ((y : ℂ) * I)) = π * I + ((-(π / y) : ℝ) : ℂ) by
    push_cast; field_simp; ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n73c_tendsto_ray : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) atTop (n73c_F 0) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · exact tendsto_id.congr fun y ↦ by simp
  · exact Eventually.of_forall fun y ↦ by simp

lemma n73c_tendsto_rho : Tendsto (fun y : ℝ ↦ Real.exp (-(π / y))) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun y : ℝ ↦ -(π / y)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := π)).div_atTop tendsto_id |>.neg
    have h := (Real.continuous_exp.tendsto 0).comp this
    rw [Real.exp_zero] at h
    exact h
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact Real.exp_lt_one_iff.2 (by have := div_pos Real.pi_pos hy; linarith)

lemma n73c_l_vals : n73c_l0 = 1 ∧ n73c_l1 = -1 := by
  obtain ⟨h0, h1⟩ := n73c_tendsto_phi_l 0
  obtain ⟨a0, a1⟩ := n73c_theorem61_a
  have ev : ∀ᶠ y : ℝ in atTop, n73c_rr ((y : ℂ) * I) = -((Real.exp (-(π / y)) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with y hy using n73c_rr_ray hy
  constructor
  · refine tendsto_nhds_unique (h0.comp n73c_tendsto_ray) ((a0.comp n73c_tendsto_rho).congr' ?_)
    filter_upwards [ev] with y hy
    simp only [Function.comp, hy]
  · refine tendsto_nhds_unique (h1.comp n73c_tendsto_ray) ((a1.comp n73c_tendsto_rho).congr' ?_)
    filter_upwards [ev] with y hy
    simp only [Function.comp, hy]

/-- **Theorem 61 (b)** of v70. For `r = e^{πiτ′}`, `τ′ = 1 − 1/w`, the values `φ₀(r)`, `φ₁(r)`
are bounded on `|Re w| ≤ c₀`, `Im w ≥ 1`, and tend to `1`, `−1` as `Im w → ∞` there.

Scope: `φ₀ = N6.n6_c101_phi0`, `φ₁ = N6.n6_c101_phi1`; any real `c₀`. The limit along
`Im w → ∞` is along the filter `comap Im atTop ⊓ 𝓟 {|Re w| ≤ c₀}`. The proof follows the text:
the laws (Ψ) of `ψ₁`, `ψ₀` (Theorems 16, 17 of v24, `N19.n19_thm16`), solved for `(φ₀, φ₁)` with
`c₊² + c₋² = π/t`; the `ψ`-part is `O((1 + |w|)e^{−11π Im w/30})`; the Mordell part
`α·L(r, α)`, `α = 10t`, is bounded and converges by Lemma P33 (`N57.n57_lemmaP33`); the limit
vector is identified with `(1, −1)` by Theorem 61 (a) on the line `Re w = 0`.
[formalises: v70 Theorem 61 (b)] -/
theorem n73c_theorem61_b (c₀ : ℝ) :
    (∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ c₀ → 1 ≤ w.im →
      ‖n6_c101_phi0 (cexp (π * I * (1 - 1 / w)))‖ ≤ C ∧
      ‖n6_c101_phi1 (cexp (π * I * (1 - 1 / w)))‖ ≤ C) ∧
    Tendsto (fun w ↦ n6_c101_phi0 (cexp (π * I * (1 - 1 / w))))
      (comap Complex.im atTop ⊓ 𝓟 {w : ℂ | |w.re| ≤ c₀}) (𝓝 1) ∧
    Tendsto (fun w ↦ n6_c101_phi1 (cexp (π * I * (1 - 1 / w))))
      (comap Complex.im atTop ⊓ 𝓟 {w : ℂ | |w.re| ≤ c₀}) (𝓝 (-1)) := by
  obtain ⟨h0, h1⟩ := n73c_tendsto_phi_l c₀
  obtain ⟨l0, l1⟩ := n73c_l_vals
  rw [l0] at h0
  rw [l1] at h1
  exact ⟨n73c_phi_bound c₀, h0, h1⟩

/-! ### Theorem 61 (c) -/

lemma n73c_im_cusp_le_one {w : ℂ} (hY : 1 ≤ w.im) : (1 - 1 / w).im ≤ 1 := by
  rw [n65a_im_cusp]
  have h := Complex.im_le_norm w
  have hw2 : 0 < ‖w‖ ^ 2 := by nlinarith
  rw [div_le_one hw2]; nlinarith

/-- A bound `‖r^{1/120}v₁‖ + ‖r^{−71/120}v₂‖ ≤ K` at the cusp gives `‖v‖ ≤ K'·e^{πY/30}`. -/
lemma n73c_cusp_of_bdd {v : ℂ → Fin 2 → ℂ} {K : ℝ}
    (hb : ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 1‖ ≤ K) :
    ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖v (1 - 1 / w)‖ ≤ Real.exp (π / 120) * max K 0 * Real.exp (π * w.im / 30) := by
  intro w hre hY
  have hw : 0 < w.im := by linarith
  have hB := hb w hre hY
  set τ := 1 - 1 / w
  have hτ : 0 < τ.im := n65a_im_cusp_pos hw
  have ht1 : τ.im ≤ 1 := n73c_im_cusp_le_one hY
  have hf0 : ‖cexp (π * I * (-1 / 120 : ℝ) * τ)‖ ≤ Real.exp (π / 120) := by
    rw [n73c_norm_cexp_mul]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hf1 : ‖cexp (π * I * (71 / 120 : ℝ) * τ)‖ ≤ Real.exp (π / 120) := by
    rw [n73c_norm_cexp_mul]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have e0 : v τ 0 =
      cexp (π * I * (-1 / 120 : ℝ) * τ) * (cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0) := by
    rw [← mul_assoc, ← Complex.exp_add, show π * I * ((-1 / 120 : ℝ) : ℂ) * τ +
      π * I * ((1 / 120 : ℝ) : ℂ) * τ = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have e1 : v τ 1 =
      cexp (π * I * (71 / 120 : ℝ) * τ) * (cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1) := by
    rw [← mul_assoc, ← Complex.exp_add, show π * I * ((71 / 120 : ℝ) : ℂ) * τ +
      π * I * ((-71 / 120 : ℝ) : ℂ) * τ = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  have hA := norm_nonneg (cexp (π * I * (1 / 120 : ℝ) * τ) * v τ 0)
  have hA' := norm_nonneg (cexp (π * I * (-71 / 120 : ℝ) * τ) * v τ 1)
  have hE := Real.exp_pos (π / 120)
  have hK : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hY1 : 1 ≤ Real.exp (π * w.im / 30) := Real.one_le_exp (by positivity)
  have hKe : max K 0 ≤ max K 0 * Real.exp (π * w.im / 30) := le_mul_of_one_le_right hK0 hY1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  fin_cases i
  · change ‖v τ 0‖ ≤ _
    rw [e0, norm_mul]
    calc _ ≤ Real.exp (π / 120) * (max K 0 * Real.exp (π * w.im / 30)) :=
          mul_le_mul hf0 (by linarith) (norm_nonneg _) hE.le
      _ = _ := by ring
  · change ‖v τ 1‖ ≤ _
    rw [e1, norm_mul]
    calc _ ≤ Real.exp (π / 120) * (max K 0 * Real.exp (π * w.im / 30)) :=
          mul_le_mul hf1 (by linarith) (norm_nonneg _) hE.le
      _ = _ := by ring

lemma n73c_qOf_half (τ : ℂ) : qOf (τ / 2) = cexp (π * I * τ) := by
  rw [qOf]; congr 1; ring

/-- `Φ̃` is bounded at the cusp in the sense of Theorem 61 (c). -/
lemma n73c_Phi_cusp_bdd : ∃ K : ℝ, ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
    ‖cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * n73a_Phi (1 - 1 / w) 0‖ +
    ‖cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * n73a_Phi (1 - 1 / w) 1‖ ≤ K := by
  obtain ⟨C, hC⟩ := (n73c_theorem61_b (1 / 2)).1
  refine ⟨C + Real.exp π * C, fun w hre hY ↦ ?_⟩
  set τ := 1 - 1 / w
  have ht1 : τ.im ≤ 1 := n73c_im_cusp_le_one hY
  obtain ⟨h0, h1⟩ := hC w hre hY
  have e0 : cexp (π * I * (1 / 120 : ℝ) * τ) * n73a_Phi τ 0 = n6_c101_phi0 (cexp (π * I * τ)) := by
    simp only [n73a_Phi, Matrix.cons_val_zero, n73c_qOf_half]
    rw [← mul_assoc, qOf, ← Complex.exp_add,
      show π * I * ((1 / 120 : ℝ) : ℂ) * τ + 2 * π * I * (-τ / 240) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
  have e1 : cexp (π * I * (-71 / 120 : ℝ) * τ) * n73a_Phi τ 1 =
      cexp (π * I * (-1 : ℝ) * τ) * n6_c101_phi1 (cexp (π * I * τ)) := by
    simp only [n73a_Phi, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      n73c_qOf_half]
    rw [← mul_assoc, qOf, ← Complex.exp_add,
      show π * I * ((-71 / 120 : ℝ) : ℂ) * τ + 2 * π * I * (-49 * τ / 240) =
        π * I * ((-1 : ℝ) : ℂ) * τ by push_cast; ring]
  have hn : ‖cexp (π * I * (-1 : ℝ) * τ)‖ ≤ Real.exp π := by
    rw [n73c_norm_cexp_mul]; exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  rw [e0, e1, norm_mul]
  have := mul_le_mul hn h1 (norm_nonneg _) (Real.exp_pos π).le
  linarith

/-- **Theorem 61 (c)** of v70. `Φ̃` is the only pair `v` of the shape of Theorem 58 with the law
of Theorem 28 such that `r^{1/120}v₁` and `r^{−71/120}v₂` are bounded on `|Re w| ≤ ½`,
`Im w ≥ 1` (`τ′ = 1 − 1/w`, `r = e^{πiτ′}`).

Scope: shape `n73c_PhiShape`, law in form (ii) of Theorem 28 (`n73a_thm28_ii`; Theorem 28 (i)
is not used); `r^{a}` means `e^{πiaτ′}`. As in the text, `v − Φ̃` satisfies (H), is bounded at
the cusp `1` by Theorem 61 (b) and the hypothesis, and the proof of Theorem 58 (b) needs the
bound only there (`n73c_zero_of_cusp_bound`).
[formalises: v70 Theorem 61 (c)] -/
theorem n73c_theorem61_c (v : ℂ → Fin 2 → ℂ) (hs : n73c_PhiShape v)
    (hlaw : ∀ τ : ℂ, 0 < τ.im → v τ =
      (-I * τ) ^ (-(1 / 2 : ℂ)) • Matrix.mulVec n26_p4_S (v (-1 / τ)) + n73a_N2 τ)
    (hb : ∃ K : ℝ, ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 1‖ ≤ K) :
    ∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ := by
  obtain ⟨K₁, hK₁⟩ := hb
  obtain ⟨K₂, hK₂⟩ := n73c_Phi_cusp_bdd
  set x : ℂ → Fin 2 → ℂ := fun τ ↦ v τ - n73a_Phi τ
  have hxs : n73c_PhiShape x := by
    obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := hs
    obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := n73c_Phi_shape
    refine ⟨fun r ↦ c₁ r - d₁ r, fun r ↦ c₂ r - d₂ r, hc₁.sub hd₁, hc₂.sub hd₂, fun τ hτ ↦ ?_⟩
    simp only [x, Pi.sub_apply, (hc τ hτ).1, (hc τ hτ).2, (hd τ hτ).1, (hd τ hτ).2]
    constructor <;> ring
  have hxl : n73c_HLaw x := by
    intro τ hτ
    have h1 := hlaw τ hτ
    have h2 := n73a_thm28_ii hτ
    simp only [x]
    rw [← n73a_rrS] at h1 h2
    rw [h1, h2, Matrix.mulVec_sub, smul_sub]
    change _ = _ • Matrix.mulVec rrSMat _ - _ • Matrix.mulVec rrSMat _
    abel
  have hxb : ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
      ‖cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * x (1 - 1 / w) 0‖ +
      ‖cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * x (1 - 1 / w) 1‖ ≤ K₁ + K₂ := by
    intro w hre hY
    have h1 := hK₁ w hre hY
    have h2 := hK₂ w hre hY
    simp only [x, Pi.sub_apply]
    rw [mul_sub (cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w))),
      mul_sub (cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)))]
    have t0 := norm_sub_le (cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 0)
      (cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * n73a_Phi (1 - 1 / w) 0)
    have t1 := norm_sub_le (cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 1)
      (cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * n73a_Phi (1 - 1 / w) 1)
    linarith
  have h0 := n73c_zero_of_cusp_bound hxs hxl (n73c_cusp_of_bdd hxb)
  intro τ hτ
  exact sub_eq_zero.1 (h0 τ hτ)

/-- **Theorem 61** of v70, (a)–(c) combined: `φ₀(r) → 1`, `φ₁(r) → −1` as `r → −1` radially;
boundedness and the same limits from the cusp `1`; uniqueness of `Φ̃` under that boundedness.

Scope: as in `n73c_theorem61_a`, `n73c_theorem61_b`, `n73c_theorem61_c`.
[formalises: v70 Theorem 61] -/
theorem n73c_theorem61 :
    (Tendsto (fun ϱ : ℝ ↦ n6_c101_phi0 (-(ϱ : ℂ))) (𝓝[<] 1) (𝓝 1) ∧
      Tendsto (fun ϱ : ℝ ↦ n6_c101_phi1 (-(ϱ : ℂ))) (𝓝[<] 1) (𝓝 (-1))) ∧
    (∀ c₀ : ℝ, (∃ C : ℝ, ∀ w : ℂ, |w.re| ≤ c₀ → 1 ≤ w.im →
      ‖n6_c101_phi0 (cexp (π * I * (1 - 1 / w)))‖ ≤ C ∧
      ‖n6_c101_phi1 (cexp (π * I * (1 - 1 / w)))‖ ≤ C) ∧
    Tendsto (fun w ↦ n6_c101_phi0 (cexp (π * I * (1 - 1 / w))))
      (comap Complex.im atTop ⊓ 𝓟 {w : ℂ | |w.re| ≤ c₀}) (𝓝 1) ∧
    Tendsto (fun w ↦ n6_c101_phi1 (cexp (π * I * (1 - 1 / w))))
      (comap Complex.im atTop ⊓ 𝓟 {w : ℂ | |w.re| ≤ c₀}) (𝓝 (-1))) ∧
    ∀ v : ℂ → Fin 2 → ℂ, n73c_PhiShape v →
      (∀ τ : ℂ, 0 < τ.im → v τ =
        (-I * τ) ^ (-(1 / 2 : ℂ)) • Matrix.mulVec n26_p4_S (v (-1 / τ)) + n73a_N2 τ) →
      (∃ K : ℝ, ∀ w : ℂ, |w.re| ≤ 1 / 2 → 1 ≤ w.im →
        ‖cexp (π * I * (1 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 0‖ +
        ‖cexp (π * I * (-71 / 120 : ℝ) * (1 - 1 / w)) * v (1 - 1 / w) 1‖ ≤ K) →
      ∀ τ : ℂ, 0 < τ.im → v τ = n73a_Phi τ :=
  ⟨n73c_theorem61_a, n73c_theorem61_b, n73c_theorem61_c⟩

end MockTheta.N73
