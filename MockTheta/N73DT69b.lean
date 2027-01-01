module

public import MockTheta.N73DT69a
public import QSeries.Analytic.QPochhammerSelfLower
public import QSeries.Analytic.DiscTaylorBound
import Mathlib.Tactic

/-!
# v74 Theorem 69 (a): `W(−e^{−ε}) = C₀e^{π²/(20ε)}(1 + O(ε))`

On the radius `x = −iπ/ε` (`n73d_t69_x`), with `w = e^{−π²/ε}` and `Q = w²`, Theorem 68 gives
`W(−e^{−ε}) = (2/κ₊)X(Q) + 𝒞·B`; here `|c_j| ≤ 2w^j`, `|h′_e − 1| ≤ 4w`, `|Q^{−1/2}U₋₁| ≤ 4w`,
so `|B − ρ̂₀| ≤ 28wρ̂₀`; `|X(Q)| = O(Q)`; and Laplace's method (`n73d_t69_laplace`) gives `ρ̂₀`.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Metric
open scoped Real QTheory
open Real (goldenRatio)

noncomputable section

namespace MockTheta.N73

open MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N55 QSeries.Analytic

variable {ε : ℝ}

/-- `w = e^{−π²/ε}`. -/
def n73d_t69_w (ε : ℝ) : ℝ := rexp (-(π ^ 2 / ε))

lemma n73d_t69_w_pos : 0 < n73d_t69_w ε := Real.exp_pos _

lemma n73d_t69_exp_neg_inv (hε : 0 < ε) : rexp (-(1 / ε)) ≤ 2 * ε ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (x := 1 / ε) (by positivity) 2
  rw [Real.exp_neg]
  have hp := Real.exp_pos (1 / ε)
  rw [inv_le_iff_one_le_mul₀ hp]
  simp only [Nat.factorial, Nat.succ_eq_add_one] at h
  have e : (1 / ε) ^ 2 / ((0 + 1) * ((0 + 1 + 1) : ℕ) : ℝ) * (2 * ε ^ 2) = 1 := by
    push_cast; field_simp; ring
  nlinarith

lemma n73d_t69_w_le (hε : 0 < ε) (_hε1 : ε ≤ 1) : n73d_t69_w ε ≤ 2 * ε ^ 2 := by
  refine le_trans (Real.exp_le_exp.2 ?_) (n73d_t69_exp_neg_inv hε)
  have : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right this hε.le

lemma n73d_t69_w_le4 (hε : 0 < ε) (hε1 : ε ≤ 1) : n73d_t69_w ε ≤ 1 / 4 := by
  have h2 : rexp (-2) ≤ 1 / 4 := by
    have h := Real.add_one_le_exp 1
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  refine le_trans (Real.exp_le_exp.2 ?_) h2
  have : 2 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [neg_le_neg_iff, le_div_iff₀ hε]
  nlinarith

lemma n73d_t69_Qw (hε : 0 < ε) : n27_Q (n73d_t69_x ε) = ((n73d_t69_w ε ^ 2 : ℝ) : ℂ) := by
  rw [n73d_t69_Q hε, n73d_t69_w, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

lemma n73d_t69_Qpw (hε : 0 < ε) (α : ℝ) :
    n27_Qp (n73d_t69_x ε) (α : ℂ) = ((rexp (-(2 * α * (π ^ 2 / ε))) : ℝ) : ℂ) := by
  rw [n73d_t69_Qp hε]; congr 3; ring

/-- `|c_j| ≤ 2w^j`. -/
lemma n73d_t69_c_le (hε : 0 < ε) (hε1 : ε ≤ 1) (j : ℕ) :
    ‖n27_c (n73d_t69_x ε) j‖ ≤ 2 * n73d_t69_w ε ^ j := by
  have hw := n73d_t69_w_pos (ε := ε)
  have hw4 := n73d_t69_w_le4 hε hε1
  have hQ : ‖n27_Q (n73d_t69_x ε)‖ ≤ 1 / 4 := by
    rw [n73d_t69_Qw hε, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hP := norm_qPochhammer_self_ge (q := n27_Q (n73d_t69_x ε)) (by linarith) j
  have hP2 : 1 / 2 ≤ ‖(n27_Q (n73d_t69_x ε); n27_Q (n73d_t69_x ε))_j‖ := by linarith
  have e : ((j : ℂ) ^ 2 / 2) = (((j : ℝ) ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [n27_c, e, n73d_t69_Qpw hε, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (by linarith)]
  have hpow : rexp (-(2 * ((j : ℝ) ^ 2 / 2) * (π ^ 2 / ε))) ≤ n73d_t69_w ε ^ j := by
    rw [n73d_t69_w, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      · nlinarith [(Nat.one_le_cast (α := ℝ)).2 h]
    have : 0 ≤ π ^ 2 / ε := by positivity
    nlinarith
  have := pow_nonneg hw.le j
  nlinarith

lemma n73d_t69_c0 : n27_c (n73d_t69_x ε) 0 = 1 := by
  simp [n27_c, n27_Qp, qPochhammer]

lemma n73d_t69_geom (hε : 0 < ε) (hε1 : ε ≤ 1) (a : ℝ) :
    HasSum (fun j : ℕ ↦ a * n73d_t69_w ε ^ j) (a * (1 - n73d_t69_w ε)⁻¹) :=
  (hasSum_geometric_of_lt_one n73d_t69_w_pos.le
    (by linarith [n73d_t69_w_le4 hε hε1])).mul_left a

lemma n73d_t69_inv_le (hε : 0 < ε) (hε1 : ε ≤ 1) : (1 - n73d_t69_w ε)⁻¹ ≤ 2 := by
  have := n73d_t69_w_le4 hε hε1
  rw [inv_le_comm₀ (by linarith) two_pos]; linarith

/-- The sums `S_a = Σ_j c_j K̃(½ + (j + a)x)`: `‖S_a‖ ≤ 4ρ̂₀`, and `‖S₀ − ρ̂₀‖ ≤ 4wρ̂₀`. -/
lemma n73d_t69_S (hε : 0 < ε) (hε1 : ε ≤ 1) (a : ℕ) :
    Summable (fun j : ℕ ↦ n27_c (n73d_t69_x ε) j *
        n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + ((j + a : ℕ) : ℂ) * n73d_t69_x ε)) ∧
      ‖∑' j : ℕ, n27_c (n73d_t69_x ε) j *
        n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + ((j + a : ℕ) : ℂ) * n73d_t69_x ε)‖ ≤
        4 * n73d_t69_rho ε := by
  have hρ := n73d_t69_rho_pos hε
  have hb : ∀ j : ℕ, ‖n27_c (n73d_t69_x ε) j *
      n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + ((j + a : ℕ) : ℂ) * n73d_t69_x ε)‖ ≤
      2 * n73d_t69_rho ε * n73d_t69_w ε ^ j := by
    intro j
    rw [norm_mul]
    have h1 := n73d_t69_c_le hε hε1 j
    have h2 := n73d_t69_K_le hε (j + a)
    have := pow_nonneg (n73d_t69_w_pos (ε := ε)).le j
    calc _ ≤ 2 * n73d_t69_w ε ^ j * n73d_t69_rho ε := by gcongr
      _ = _ := by ring
  have hg := n73d_t69_geom hε hε1 (2 * n73d_t69_rho ε)
  refine ⟨Summable.of_norm_bounded hg.summable hb, ?_⟩
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have := n73d_t69_inv_le hε hε1
  nlinarith

lemma n73d_t69_S0 (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖(∑' j : ℕ, n27_c (n73d_t69_x ε) j *
        n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + (j : ℂ) * n73d_t69_x ε)) - n73d_t69_rho ε‖ ≤
      4 * n73d_t69_w ε * n73d_t69_rho ε := by
  have hρ := n73d_t69_rho_pos hε
  have hw := n73d_t69_w_pos (ε := ε)
  have hs := (n73d_t69_S hε hε1 0).1
  simp only [add_zero] at hs
  rw [hs.tsum_eq_zero_add, n73d_t69_c0, one_mul]
  have h0 := n73d_t69_K0 hε
  simp only [Nat.cast_zero, zero_mul] at h0 ⊢
  rw [h0, add_sub_cancel_left]
  have hb : ∀ j : ℕ, ‖n27_c (n73d_t69_x ε) (j + 1) *
      n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + ((j + 1 : ℕ) : ℂ) * n73d_t69_x ε)‖ ≤
      2 * n73d_t69_w ε * n73d_t69_rho ε * n73d_t69_w ε ^ j := by
    intro j
    rw [norm_mul]
    have h1 := n73d_t69_c_le hε hε1 (j + 1)
    have h2 := n73d_t69_K_le hε (j + 1)
    have := pow_nonneg hw.le (j + 1)
    calc _ ≤ 2 * n73d_t69_w ε ^ (j + 1) * n73d_t69_rho ε := by gcongr
      _ = _ := by ring
  have hg := n73d_t69_geom hε hε1 (2 * n73d_t69_w ε * n73d_t69_rho ε)
  refine (le_of_eq (by push_cast; rfl)).trans ((tsum_of_norm_bounded hg hb).trans ?_)
  have := n73d_t69_inv_le hε hε1
  have : 0 ≤ 2 * n73d_t69_w ε * n73d_t69_rho ε := by positivity
  nlinarith

lemma n73d_t69_poch_ge (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 / 2 ≤ ‖(n27_Q (n73d_t69_x ε); n27_Q (n73d_t69_x ε))_n‖ := by
  have hw := n73d_t69_w_pos (ε := ε)
  have hw4 := n73d_t69_w_le4 hε hε1
  have hQ : ‖n27_Q (n73d_t69_x ε)‖ ≤ 1 / 4 := by
    rw [n73d_t69_Qw hε, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have := norm_qPochhammer_self_ge (q := n27_Q (n73d_t69_x ε)) (by linarith) n
  linarith

lemma n73d_t69_term_le (hε : 0 < ε) (hε1 : ε ≤ 1) (l m n : ℕ) :
    ‖(-1 : ℂ) ^ l * n27_Q (n73d_t69_x ε) ^ n / (n27_Q (n73d_t69_x ε); n27_Q (n73d_t69_x ε))_m‖ ≤
      2 * n73d_t69_w ε ^ (2 * n) := by
  have hw := n73d_t69_w_pos (ε := ε)
  have hP := n73d_t69_poch_ge hε hε1 m
  rw [n73d_t69_Qw hε] at hP
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    n73d_t69_Qw hε, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul,
    div_le_iff₀ (by linarith)]
  have := pow_nonneg hw.le (2 * n)
  nlinarith

/-- `|h′_e − 1| ≤ 4w`, `h′_e = U₋₂/Q`. -/
lemma n73d_t69_he (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖(T5.cUm (n27_Q (n73d_t69_x ε))).2 / n27_Q (n73d_t69_x ε) - 1‖ ≤ 4 * n73d_t69_w ε := by
  have hw := n73d_t69_w_pos (ε := ε)
  have hw4 := n73d_t69_w_le4 hε hε1
  set Q := n27_Q (n73d_t69_x ε) with hQdef
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  set a : ℕ → ℂ := fun k ↦ (-1) ^ k * Q ^ (k ^ 2) / (Q; Q)_(2 * k) with ha
  have hb : ∀ k : ℕ, ‖a (k + 1)‖ ≤ 2 * n73d_t69_w ε * n73d_t69_w ε ^ k := by
    intro k
    refine (n73d_t69_term_le hε hε1 (k + 1) (2 * (k + 1)) ((k + 1) ^ 2)).trans ?_
    have : n73d_t69_w ε ^ (2 * (k + 1) ^ 2) ≤ n73d_t69_w ε ^ (k + 1) :=
      pow_le_pow_of_le_one hw.le (by linarith) (by nlinarith)
    rw [pow_succ' (n73d_t69_w ε) k] at this
    linarith
  have hg := n73d_t69_geom hε hε1 (2 * n73d_t69_w ε)
  have hsum : Summable a := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded hg.summable hb
  have e : (T5.cUm Q).2 / Q = ∑' k : ℕ, a k := by
    simp only [T5.cUm, ha]; field_simp
  rw [e, hsum.tsum_eq_zero_add]
  have h0 : a 0 = 1 := by simp [ha, qPochhammer]
  rw [h0, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have := n73d_t69_inv_le hε hε1
  nlinarith

/-- `|Q^{−1/2}U₋₁| ≤ 4w`. -/
lemma n73d_t69_U (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖n27_Qp (n73d_t69_x ε) (-(1 / 2)) * (T5.cUm (n27_Q (n73d_t69_x ε))).1‖ ≤
      4 * n73d_t69_w ε := by
  have hw := n73d_t69_w_pos (ε := ε)
  have hw4 := n73d_t69_w_le4 hε hε1
  set Q := n27_Q (n73d_t69_x ε) with hQdef
  set b : ℕ → ℂ := fun k ↦ (-1) ^ k * Q ^ ((k + 1) ^ 2) / (Q; Q)_(2 * k + 1) with hb'
  have hb : ∀ k : ℕ, ‖b k‖ ≤ 2 * n73d_t69_w ε ^ 2 * n73d_t69_w ε ^ k := by
    intro k
    refine (n73d_t69_term_le hε hε1 k (2 * k + 1) ((k + 1) ^ 2)).trans ?_
    have : n73d_t69_w ε ^ (2 * (k + 1) ^ 2) ≤ n73d_t69_w ε ^ (2 + k) :=
      pow_le_pow_of_le_one hw.le (by linarith) (by nlinarith)
    rw [pow_add] at this
    linarith
  have hg := n73d_t69_geom hε hε1 (2 * n73d_t69_w ε ^ 2)
  have hq : n27_Qp (n73d_t69_x ε) (-(1 / 2)) = (((n73d_t69_w ε)⁻¹ : ℝ) : ℂ) := by
    have h := n73d_t69_Qpw hε (-(1 / 2))
    push_cast at h
    rw [h, n73d_t69_w, ← Real.exp_neg, ofReal_exp]; congr 1; push_cast; ring
  have e : (T5.cUm Q).1 = ∑' k : ℕ, b k := rfl
  rw [hq, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := tsum_of_norm_bounded hg hb
  have := n73d_t69_inv_le hε hε1
  have h2 : 2 * n73d_t69_w ε ^ 2 * (1 - n73d_t69_w ε)⁻¹ ≤ 4 * n73d_t69_w ε ^ 2 := by nlinarith
  calc (n73d_t69_w ε)⁻¹ * ‖∑' k, b k‖ ≤ (n73d_t69_w ε)⁻¹ * (4 * n73d_t69_w ε ^ 2) := by
        gcongr; exact h1.trans h2
    _ = 4 * n73d_t69_w ε := by field_simp

/-- The bracket `B = h′_e·S₀ − Q^{−1/2}U₋₁·S₁` of Theorem 68: `‖B − ρ̂₀‖ ≤ 36wρ̂₀`. -/
lemma n73d_t69_B (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖((T5.cUm (n27_Q (n73d_t69_x ε))).2 / n27_Q (n73d_t69_x ε) *
          ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
            n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + j * n73d_t69_x ε) -
        n27_Qp (n73d_t69_x ε) (-(1 / 2)) * (T5.cUm (n27_Q (n73d_t69_x ε))).1 *
          ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
            n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + (j + 1) * n73d_t69_x ε)) -
        n73d_t69_rho ε‖ ≤ 36 * n73d_t69_w ε * n73d_t69_rho ε := by
  have hρ := n73d_t69_rho_pos hε
  have hw := n73d_t69_w_pos (ε := ε)
  have hS0 := (n73d_t69_S hε hε1 0).2
  have hS1 := (n73d_t69_S hε hε1 1).2
  simp only [add_zero] at hS0
  push_cast at hS1
  have h0 := n73d_t69_S0 hε hε1
  have he := n73d_t69_he hε hε1
  have hU := n73d_t69_U hε hε1
  set S0 := ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
    n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + j * n73d_t69_x ε)
  set S1 := ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
    n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + (j + 1) * n73d_t69_x ε)
  set H := (T5.cUm (n27_Q (n73d_t69_x ε))).2 / n27_Q (n73d_t69_x ε)
  set U := n27_Qp (n73d_t69_x ε) (-(1 / 2)) * (T5.cUm (n27_Q (n73d_t69_x ε))).1
  have e : H * S0 - n27_Qp (n73d_t69_x ε) (-(1 / 2)) * (T5.cUm (n27_Q (n73d_t69_x ε))).1 * S1 -
      (n73d_t69_rho ε : ℂ) = (H - 1) * S0 + (S0 - n73d_t69_rho ε) - U * S1 := by ring
  rw [e]
  calc _ ≤ ‖(H - 1) * S0‖ + ‖S0 - n73d_t69_rho ε‖ + ‖U * S1‖ := norm_sub_le_of_le
        (norm_add_le _ _) le_rfl
    _ ≤ 4 * n73d_t69_w ε * (4 * n73d_t69_rho ε) + 4 * n73d_t69_w ε * n73d_t69_rho ε +
        4 * n73d_t69_w ε * (4 * n73d_t69_rho ε) := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = _ := by ring

/-- `|X(Q)| ≤ B·|Q|` near `0`. -/
lemma n73d_t69_X_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ 1 / 2 → ‖n18_X q‖ ≤ B * ‖q‖ := by
  obtain ⟨hd, h0, heq⟩ := n73d_X_holo
  obtain ⟨B, hB⟩ := exists_norm_sub_le_mul_norm hd (ρ := 1 / 2) (by norm_num)
  refine ⟨|B|, abs_nonneg B, fun q hq0 hq ↦ ?_⟩
  have h := hB q hq
  rw [h0, sub_zero, heq q hq0 (by linarith)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (norm_nonneg q))

lemma n73d_t69_Ixc (hε : 0 < ε) (y : ℝ) :
    (I * n73d_t69_x ε) ^ (y : ℂ) = (((π / ε) ^ y : ℝ) : ℂ) := by
  rw [n73d_t69_Ix hε, Complex.ofReal_cpow (by positivity)]

/-- `‖2/κ₊‖ ≤ 2(π/ε)e^{5π²/(12ε)}` on the radius (for `ε ≤ 1`). -/
lemma n73d_t69_kap (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖2 / n27_kapP (n73d_t69_x ε)‖ ≤ 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) := by
  have hpi := Real.pi_gt_three
  have hr : 1 ≤ π / ε := by rw [le_div_iff₀ hε]; linarith
  have e1 := n73d_t69_Ixc hε (-(1 / 2))
  have e2 := n73d_t69_Qpw hε (5 / 24)
  have e3 := n73d_t69_Pp hε (-(1 / 6))
  rw [show ((-(1 / 2) : ℝ) : ℂ) = -(1 / 2) by push_cast; ring] at e1
  rw [show ((5 / 24 : ℝ) : ℂ) = 5 / 24 by push_cast; ring] at e2
  rw [show ((-(1 / 6) : ℝ) : ℂ) = -(1 / 6) by push_cast; ring] at e3
  rw [n27_kapP, e1, e2, e3, norm_div, Complex.norm_two, norm_neg, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h1 : (π / ε)⁻¹ ≤ (π / ε) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have h2 : 1 ≤ rexp (-(-(1 / 6) * ε)) := Real.one_le_exp (by nlinarith)
  have hE : rexp (-(2 * (5 / 24) * (π ^ 2 / ε))) * rexp (5 / 12 * (π ^ 2 / ε)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos : 0 < (π / ε)⁻¹ := by positivity
  have hE0 := Real.exp_pos (-(2 * (5 / 24) * (π ^ 2 / ε)))
  rw [div_le_iff₀ (by positivity)]
  have key : (π / ε)⁻¹ * rexp (-(2 * (5 / 24) * (π ^ 2 / ε))) ≤
      (π / ε) ^ (-(1 / 2) : ℝ) * rexp (-(2 * (5 / 24) * (π ^ 2 / ε))) *
        rexp (-(-(1 / 6) * ε)) := by
    have := mul_le_mul_of_nonneg_right h1 hE0.le
    nlinarith [mul_pos (lt_of_lt_of_le hpos h1) hE0]
  have h3 : 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) * ((π / ε)⁻¹ *
      rexp (-(2 * (5 / 24) * (π ^ 2 / ε)))) = 2 := by
    rw [show 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) * ((π / ε)⁻¹ *
      rexp (-(2 * (5 / 24) * (π ^ 2 / ε)))) = 2 * ((π / ε) * (π / ε)⁻¹) *
        (rexp (-(2 * (5 / 24) * (π ^ 2 / ε))) * rexp (5 / 12 * (π ^ 2 / ε))) by ring, hE,
      mul_inv_cancel₀ (by positivity)]
    ring
  have h4 : 0 ≤ 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key h4]

/-- `𝒞 = √2·(ix)^{1/2}Q^{−1/24}P^{5/24}` on the radius, a positive real. -/
def n73d_t69_Cr (ε : ℝ) : ℝ :=
  √2 * √(π / ε) * rexp (π ^ 2 / (12 * ε)) * rexp (-(5 / 24 * ε))

lemma n73d_t69_Cc (hε : 0 < ε) :
    ((√2 : ℝ) : ℂ) * (I * n73d_t69_x ε) ^ (1 / 2 : ℂ) * n27_Qp (n73d_t69_x ε) (-(1 / 24)) *
      n27_Pp (n73d_t69_x ε) (5 / 24) = ((n73d_t69_Cr ε : ℝ) : ℂ) := by
  have e1 := n73d_t69_Ixc hε (1 / 2)
  have e2 := n73d_t69_Qpw hε (-(1 / 24))
  have e3 := n73d_t69_Pp hε (5 / 24)
  push_cast at e1 e2 e3
  rw [e1, e2, e3, n73d_t69_Cr, Real.sqrt_eq_rpow (π / ε)]
  push_cast
  congr 3
  field_simp
  ring

lemma n73d_t69_Cr_pos (hε : 0 < ε) : 0 < n73d_t69_Cr ε := by
  have := Real.pi_pos
  unfold n73d_t69_Cr; positivity

/-- `𝒞·M(ε)/(2π) = C₀e^{π²/(20ε)}·e^{−5ε/24}`. -/
lemma n73d_t69_CM (hε : 0 < ε) :
    n73d_t69_Cr ε * n73d_t69_M ε / (2 * π) =
      n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) * rexp (-(5 / 24 * ε)) := by
  have hpi := Real.pi_pos
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have hs : √(π / ε) * √(4 * π * ε / n73d_t69_A) = 2 * π / √n73d_t69_A := by
    rw [← Real.sqrt_mul (by positivity), show π / ε * (4 * π * ε / n73d_t69_A) =
      (2 * π) ^ 2 / n73d_t69_A by field_simp; ring, Real.sqrt_div' _ hA.le,
      Real.sqrt_sq (by positivity)]
  have he : rexp (π ^ 2 / (12 * ε)) * rexp (n73d_t69_Phi n73d_t69_u0 / (2 * ε)) =
      rexp (π ^ 2 / (20 * ε)) := by
    rw [← Real.exp_add, n73d_t69_Phi_u0]; congr 1; field_simp; ring
  have hsA : 0 < √n73d_t69_A := Real.sqrt_pos.2 hA
  rw [← n73d_t69_C0_eq]
  calc n73d_t69_Cr ε * n73d_t69_M ε / (2 * π) = √2 * (√(π / ε) * √(4 * π * ε / n73d_t69_A)) *
        (rexp (π ^ 2 / (12 * ε)) * rexp (n73d_t69_Phi n73d_t69_u0 / (2 * ε))) *
          n73d_t69_g n73d_t69_u0 * rexp (-(5 / 24 * ε)) / (2 * π) := by
        unfold n73d_t69_Cr n73d_t69_M; ring
    _ = _ := by rw [hs, he]; field_simp

/-- **Theorem 69 (a)** (v74): `W(−e^{−ε}) = C₀e^{π²/(20ε)}(1 + O(ε))` as `ε → 0⁺`, with
`C₀ = √2·ϕ/5^{1/4}`, `ϕ = φ⁻¹ = (√5 − 1)/2`.

Scope: without hypotheses (Theorem 68 and Lemma P42 are formalised). `C₀` is `n73d_t69_C0`
`= √2·φ⁻¹/√√5`; the `O(ε)` is stated as an explicit bound `≤ C·ε·C₀e^{π²/(20ε)}` for
`0 < ε ≤ ε₀`. Route of the addendum: on the radius `x = −iπ/ε` Theorem 68 gives
`W = (2/κ₊)X(Q) + 𝒞·B` with `|B − ρ̂₀| ≤ 36wρ̂₀`, `w = e^{−π²/ε}`, and `ρ̂₀` is evaluated by
Laplace's method with remainder at the saddle `u₀ = log ϕ` of `Li₂(−e^u) − u²/2`.
[formalises: v74 Theorem 69 (a)] -/
theorem n73d_theorem69a : ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ‖n18_W (-((rexp (-ε) : ℝ) : ℂ)) -
        ((n73d_t69_C0 * rexp (π ^ 2 / (20 * ε)) : ℝ) : ℂ)‖ ≤
      C * ε * (n73d_t69_C0 * rexp (π ^ 2 / (20 * ε))) := by
  obtain ⟨ε₁, hε₁, K, hK⟩ := n73d_t69_laplace
  obtain ⟨BX, hBX, hX⟩ := n73d_t69_X_le
  have hC0 := n73d_t69_C0_pos
  refine ⟨4 * π * BX / n73d_t69_C0 + 72 * (1 + |K|) + |K| + 1, min 1 ε₁,
    lt_min one_pos hε₁, fun ε hε hεm ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεm.trans (min_le_left _ _)
  have hεK : ε ≤ ε₁ := hεm.trans (min_le_right _ _)
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  obtain ⟨h68, hC⟩ := n73d_theorem68 (n73d_t69_im hε)
  rw [hC, n73d_t69_Cc hε, n73d_t69_P hε] at h68
  rw [h68]
  have hB := n73d_t69_B hε hε1
  set Bc := (T5.cUm (n27_Q (n73d_t69_x ε))).2 / n27_Q (n73d_t69_x ε) *
          ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
            n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + j * n73d_t69_x ε) -
        n27_Qp (n73d_t69_x ε) (-(1 / 2)) * (T5.cUm (n27_Q (n73d_t69_x ε))).1 *
          ∑' j : ℕ, n27_c (n73d_t69_x ε) j *
            n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + (j + 1) * n73d_t69_x ε)
  set T1 := 2 / n27_kapP (n73d_t69_x ε) * n18_X (n27_Q (n73d_t69_x ε))
  set E := rexp (π ^ 2 / (20 * ε))
  set Mf := n73d_t69_C0 * E
  set Cr := n73d_t69_Cr ε
  set ρ := n73d_t69_rho ε
  set M := n73d_t69_M ε
  set w := n73d_t69_w ε
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hCr := n73d_t69_Cr_pos hε
  have hρ := n73d_t69_rho_pos hε
  have hM := n73d_t69_M_pos hε
  have hw := n73d_t69_w_pos (ε := ε)
  have hw2 : w ≤ 2 * ε := by
    have := n73d_t69_w_le hε hε1; nlinarith
  have hCM := n73d_t69_CM hε
  have hd5 : rexp (-(5 / 24 * ε)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hd5' : 1 - 5 / 24 * ε ≤ rexp (-(5 / 24 * ε)) := by
    have := Real.add_one_le_exp (-(5 / 24 * ε)); linarith
  -- the Laplace step: `|ρ̂₀ − M/(2π)| ≤ |K|ε·M/(2π)`
  have hL := hK ε hε hεK
  have hρe : ρ = (∫ u : ℝ, n73d_t69_h ε u) / (2 * π) := by
    simp only [ρ, n73d_t69_rho]; ring
  have hρM : |ρ - M / (2 * π)| ≤ |K| * ε * (M / (2 * π)) := by
    rw [hρe, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [mul_div_assoc']
    gcongr
    exact hL.trans (by gcongr; exact le_abs_self K)
  have hCMf : Cr * (M / (2 * π)) ≤ Mf := by
    rw [mul_div_assoc', hCM]
    have : 0 ≤ Mf := by positivity
    nlinarith
  have hCρ : Cr * ρ ≤ (1 + |K|) * Mf := by
    have h1 : ρ ≤ (1 + |K| * ε) * (M / (2 * π)) := by
      have := (abs_le.1 hρM).2; nlinarith
    have h2 : |K| * ε ≤ |K| := by nlinarith [abs_nonneg K]
    calc Cr * ρ ≤ Cr * ((1 + |K| * ε) * (M / (2 * π))) := by gcongr
      _ = (1 + |K| * ε) * (Cr * (M / (2 * π))) := by ring
      _ ≤ (1 + |K|) * Mf := by gcongr
  -- the term `(2/κ₊)X(Q)`
  have hT1 : ‖T1‖ ≤ 4 * π * BX * ε := by
    have hQ0 : n27_Q (n73d_t69_x ε) ≠ 0 := Complex.exp_ne_zero _
    have hQn : ‖n27_Q (n73d_t69_x ε)‖ = w ^ 2 := by
      rw [n73d_t69_Qw hε, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw4 := n73d_t69_w_le4 hε hε1
    have hXb := hX _ hQ0 (by rw [hQn]; nlinarith)
    rw [hQn] at hXb
    have hk := n73d_t69_kap hε hε1
    have hw2e : w ^ 2 = rexp (-(2 * (π ^ 2 / ε))) := by
      simp only [w, n73d_t69_w]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp : rexp (5 / 12 * (π ^ 2 / ε)) * w ^ 2 ≤ 2 * ε ^ 2 := by
      rw [hw2e, ← Real.exp_add]
      refine le_trans (Real.exp_le_exp.2 ?_) (n73d_t69_exp_neg_inv hε)
      have : 1 ≤ π ^ 2 := by nlinarith
      rw [show 5 / 12 * (π ^ 2 / ε) + -(2 * (π ^ 2 / ε)) = -(19 / 12 * π ^ 2 / ε) by ring,
        neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by nlinarith) hε.le
    simp only [T1]
    rw [norm_mul]
    calc ‖2 / n27_kapP (n73d_t69_x ε)‖ * ‖n18_X (n27_Q (n73d_t69_x ε))‖
        ≤ 2 * (π / ε) * rexp (5 / 12 * (π ^ 2 / ε)) * (BX * w ^ 2) := by gcongr
      _ = 2 * (π / ε) * BX * (rexp (5 / 12 * (π ^ 2 / ε)) * w ^ 2) := by ring
      _ ≤ 2 * (π / ε) * BX * (2 * ε ^ 2) := by gcongr
      _ = 4 * π * BX * ε := by field_simp; ring
  -- assembly
  have e : T1 + (Cr : ℂ) * Bc - (Mf : ℂ) = T1 + (Cr : ℂ) * (Bc - ρ) +
      ((Cr * (ρ - M / (2 * π)) : ℝ) : ℂ) + ((Cr * (M / (2 * π)) - Mf : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  have hn2 : ‖(Cr : ℂ) * (Bc - ρ)‖ ≤ 72 * ε * ((1 + |K|) * Mf) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCr.le]
    calc Cr * ‖Bc - ρ‖ ≤ Cr * (36 * w * ρ) := by gcongr
      _ = 36 * w * (Cr * ρ) := by ring
      _ ≤ 36 * (2 * ε) * ((1 + |K|) * Mf) := by gcongr
      _ = _ := by ring
  have hn3 : ‖((Cr * (ρ - M / (2 * π)) : ℝ) : ℂ)‖ ≤ |K| * ε * Mf := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hCr]
    calc Cr * |ρ - M / (2 * π)| ≤ Cr * (|K| * ε * (M / (2 * π))) := by gcongr
      _ = |K| * ε * (Cr * (M / (2 * π))) := by ring
      _ ≤ |K| * ε * Mf := by gcongr
  have hn4 : ‖((Cr * (M / (2 * π)) - Mf : ℝ) : ℂ)‖ ≤ ε * Mf := by
    rw [Complex.norm_real, Real.norm_eq_abs, mul_div_assoc', hCM,
      show n73d_t69_C0 * E * rexp (-(5 / 24 * ε)) - Mf = Mf * (rexp (-(5 / 24 * ε)) - 1) by
        simp only [Mf]; ring, abs_mul, abs_of_pos (by positivity : 0 < Mf)]
    rw [mul_comm ε]
    gcongr
    rw [abs_le]; constructor <;> nlinarith
  have hT1' : ‖T1‖ ≤ 4 * π * BX / n73d_t69_C0 * ε * Mf := by
    have h0 : 0 ≤ 4 * π * BX * ε := by positivity
    have e2 : 4 * π * BX / n73d_t69_C0 * ε * Mf = 4 * π * BX * ε * E := by
      simp only [Mf]; field_simp
    rw [e2]
    exact hT1.trans (le_mul_of_one_le_right h0 hE1)
  have hMf : 0 ≤ Mf := by positivity
  calc _ ≤ ‖T1‖ + ‖(Cr : ℂ) * (Bc - ρ)‖ + ‖((Cr * (ρ - M / (2 * π)) : ℝ) : ℂ)‖ +
        ‖((Cr * (M / (2 * π)) - Mf : ℝ) : ℂ)‖ := norm_add₄_le
    _ ≤ 4 * π * BX / n73d_t69_C0 * ε * Mf + 72 * ε * ((1 + |K|) * Mf) + |K| * ε * Mf +
        ε * Mf := by gcongr
    _ = _ := by ring

end MockTheta.N73
