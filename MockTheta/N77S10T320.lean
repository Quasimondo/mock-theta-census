module

public import MockTheta.N77S10M
public import MockTheta.N77S10Cr
public import MockTheta.N74DC13
public import MockTheta.N77S9T320
import Mathlib.Tactic

/-!
# v281 Theorem 320: `G(±1) = O(T^{−1/2})` on the radius, and the whole theorem

On the radius `p = −e^{−T/2}` (`x = iT/(2π)`):

* `B_c = conj A_c` (`n77_s10_B_eq_conj`), `|Ẽ| ≥ 3/4`, `|Õ| ≤ 1/4`, hence `|A_c| ≤ 2|M_c|`
  (`n77_s10_A_le`);
* `|a_{−r−1}| ≤ √2·|A_{−r/2}|` (`n77_s10_a_le`, from `n74_d_omega_AB`);
* with `|c_r| ≤ 2^{3/2}e^{−(a²/2 + I₁(a))/T}` (`n77_s10_c_le`), Lemma P389 (3c) on the radius
  (`n77_s10_M_le`) and `g(a) − a²/2 − I₁(a) ≤ −a²/8 − (ln 2/2)a` (`n77_s10_h_le`):
  `|c_r a_{−r−1}| ≤ C·T^{−1/2}·2^{−r/2}`, so `|G(±1)| ≤ C·T^{−1/2}` (`n77_s10_T320_1`);
* combined with `n77_s9_T320_2` (part (2) given part (1)): the whole Theorem 320
  (`n77_s10_T320`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.V189 MockTheta.N74 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-! ### `B = conj A` -/

lemma n77_s10_conj_cω (p Y : ℂ) :
    starRingEnd ℂ (cω p Y) = cω (starRingEnd ℂ p) (starRingEnd ℂ Y) := by
  rw [cω, cω, ← Complex.star_def, tsum_star]
  refine tsum_congr fun s ↦ ?_
  simp [cωt, qPochhammer, map_prod, Complex.star_def]

lemma n77_s10_cp0 (T : ℝ) : cp0 (n77_s10_x T) = (Real.exp (-(T / 2)) : ℂ) := by
  rw [cp0, n77_s10_exp_half]

lemma n77_s10_cQc (T c : ℝ) : cQc (n77_s10_x T) c = (Real.exp (-(c * T)) : ℂ) := by
  rw [cQc, ofReal_exp]
  congr 1
  have := n77_s10_t T
  push_cast
  linear_combination (-(c : ℂ)) * this

lemma n77_s10_B_eq_conj (T c : ℝ) :
    cB (n77_s10_x T) c = starRingEnd ℂ (cA (n77_s10_x T) c) := by
  rw [cA, cB, n77_s10_conj_cω, n77_s10_cp0, n77_s10_cQc, Complex.conj_ofReal, map_mul,
    Complex.conj_I, Complex.conj_ofReal]

/-! ### `|A| ≤ 2|M|` -/

lemma n77_s10_norm_crt {T : ℝ} (hT : 0 < T) : ‖crt (n77_s10_x T)‖ = Real.exp (-(π ^ 2 / T)) := by
  rw [n74_d_crt_norm (n77_s10_x_ne hT), n77_s10_arg_x hT, Real.sin_pi_div_two,
    n77_s10_norm_x hT]
  congr 1; field_simp

lemma n77_s10_norm_cYt {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ‖cYt (n77_s10_x T) c‖ = ‖crt (n77_s10_x T)‖ := by
  rw [cYt, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    show (2 : ℂ) * π * I * c = ((2 * π * c : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

lemma n77_s10_L_ge : 1 / 2 ≤ n74_d_L := by
  have h := norm_qPochhammerInf_ge_exp_of_le (a := (1 / 4 : ℝ)) (q := (1 / 4 : ℝ))
    (α := 1 / 4) (ρ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ‖qPochhammerInf (1 / 4 : ℝ) (1 / 4)‖ = n74_d_L from
    Real.norm_of_nonneg n74_d_L_pos.le] at h
  refine le_trans ?_ h
  have h2 := n77_s10_exp_half_lt_two
  have h3 : Real.exp (4 / 9) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
  have e : Real.exp (-((1 / 4 : ℝ) / ((1 - 1 / 4) * (1 - 1 / 4)))) = (Real.exp (4 / 9))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [e, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
  linarith

lemma n77_s10_crt_small {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) : ‖crt (n77_s10_x T)‖ ≤ 1 / 8 := by
  rw [n77_s10_norm_crt hT]
  exact n77_s10_small hT hT1 (by nlinarith [Real.pi_gt_three])

/-- `|A_c| ≤ 2|M_c|` on the radius. -/
lemma n77_s10_A_le {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (c : ℝ) :
    ‖cA (n77_s10_x T) c‖ ≤ 2 * ‖cM (n77_s10_x T) c‖ := by
  set r := crt (n77_s10_x T)
  set Y := cYt (n77_s10_x T) c
  have hr := n77_s10_crt_small hT hT1
  have hr0 : r ≠ 0 := Complex.exp_ne_zero _
  have hY : ‖Y‖ ≤ 1 := by rw [n77_s10_norm_cYt hT]; linarith
  have hL := n77_s10_L_ge
  have hLp := n74_d_L_pos
  have hrn := norm_nonneg r
  have hE := n74_d_cE_approx hr0 (by linarith) hY
  have hO := n74_d_cO_approx hr0 (by linarith) hY
  have hr2 : ‖r‖ ^ 2 ≤ 1 / 64 := by nlinarith
  have hr4 : ‖r‖ ^ 4 ≤ 1 / 64 := by nlinarith
  have hEl : 7 / 8 ≤ ‖cE r Y‖ := by
    have h1 : 2 * ‖r‖ ^ 4 / n74_d_L ≤ 1 / 8 := by
      rw [div_le_iff₀ hLp]; nlinarith
    have := norm_sub_norm_le (1 : ℂ) (1 - cE r Y)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hOl : ‖cO r Y‖ ≤ 3 / 8 := by
    have h1 : 2 * ‖r‖ ^ 9 / n74_d_L ≤ 1 / 8 := by
      rw [div_le_iff₀ hLp]
      have : ‖r‖ ^ 9 ≤ ‖r‖ ^ 4 := pow_le_pow_of_le_one hrn (by linarith) (by norm_num)
      nlinarith
    have hden : 1 / 2 ≤ ‖1 - r ^ 4‖ := by
      have := norm_sub_norm_le (1 : ℂ) (r ^ 4)
      rw [norm_one, norm_pow] at this; linarith
    have h2 : ‖r * Y / (1 - r ^ 4)‖ ≤ 1 / 4 := by
      rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
      have : ‖r‖ * ‖Y‖ ≤ 1 / 8 * 1 := mul_le_mul hr hY (norm_nonneg _) (by norm_num)
      nlinarith
    have h3 : ‖cO r Y‖ ≤ ‖cO r Y - r * Y / (1 - r ^ 4)‖ + ‖r * Y / (1 - r ^ 4)‖ := by
      have := norm_add_le (cO r Y - r * Y / (1 - r ^ 4)) (r * Y / (1 - r ^ 4))
      rwa [sub_add_cancel] at this
    linarith
  have hB : ‖cB (n77_s10_x T) c‖ = ‖cA (n77_s10_x T) c‖ := by
    rw [n77_s10_B_eq_conj, Complex.norm_conj]
  have hM : ‖cA (n77_s10_x T) c‖ * (7 / 8) - ‖cA (n77_s10_x T) c‖ * (3 / 8) ≤
      ‖cM (n77_s10_x T) c‖ := by
    rw [cM]
    have h1 := norm_sub_norm_le (cA (n77_s10_x T) c * cE r Y)
      (-(cB (n77_s10_x T) c * cO r Y))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, hB] at h1
    have h2 : ‖cA (n77_s10_x T) c‖ * (7 / 8) ≤ ‖cA (n77_s10_x T) c‖ * ‖cE r Y‖ :=
      mul_le_mul_of_nonneg_left hEl (norm_nonneg _)
    have h3 : ‖cA (n77_s10_x T) c‖ * ‖cO r Y‖ ≤ ‖cA (n77_s10_x T) c‖ * (3 / 8) :=
      mul_le_mul_of_nonneg_left hOl (norm_nonneg _)
    linarith
  linarith

/-! ### `|a_{−r−1}| ≤ √2·|A_{−r/2}|` -/

lemma n77_s10_norm_one_add {k : ℤ} (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ‖1 + s * I‖ = √2 ∧ ‖1 - s * I‖ = √2 := by
  have h2 : ∀ z : ℂ, z = 1 + I ∨ z = 1 - I → ‖z‖ = √2 := by
    rintro z (rfl | rfl) <;>
    · rw [Complex.norm_def, Complex.normSq_apply]; simp; norm_num
  rcases hs with rfl | rfl
  · exact ⟨h2 _ (Or.inl (by ring)), h2 _ (Or.inr (by ring))⟩
  · exact ⟨h2 _ (Or.inr (by ring)), h2 _ (Or.inl (by ring))⟩

lemma n77_s10_a_le {T : ℝ} (hT : 0 < T) (r : ℕ) :
    ‖n74_d_a (n77_r9_pk T) (-(r : ℤ) - 1)‖ ≤ √2 * ‖cA (n77_s10_x T) (-(r / 2 : ℝ))‖ := by
  have hx := n77_s10_x_im_pos hT
  have hp : n77_r9_pk T = n74_d_p (n77_s10_x T) := (n77_s10_p_eq T).symm
  rw [n74_d_a, hp, (n74_d_omega_AB hx (-(r : ℤ) - 1)).1]
  have hc : (((-(r : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = -(r / 2 : ℝ) := by push_cast; ring
  rw [hc]
  have hs : ((-1 : ℂ) ^ (-(r : ℤ) - 1 + 1)) = 1 ∨ ((-1 : ℂ) ^ (-(r : ℤ) - 1 + 1)) = -1 := by
    rcases Int.even_or_odd (-(r : ℤ) - 1 + 1) with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow
  obtain ⟨h1, h2⟩ := n77_s10_norm_one_add (k := 0) _ hs
  have hB : ‖cB (n77_s10_x T) (-(r / 2 : ℝ))‖ = ‖cA (n77_s10_x T) (-(r / 2 : ℝ))‖ := by
    rw [n77_s10_B_eq_conj, Complex.norm_conj]
  rw [norm_div, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
  rw [norm_mul, norm_mul, h1, h2, hB]
  linarith

/-! ### The sum -/

/-- The term bound `|c_r a_{−r−1}| ≤ 24C_M T^{−1/2}e^{−(ln 2/2)r}`. -/
lemma n77_s10_term_le {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (r : ℕ) :
    ‖n74_d_c (n77_r9_pk T) r * n74_d_a (n77_r9_pk T) (-(r : ℤ) - 1)‖ ≤
      24 * n77_s10_CM / √T * Real.exp (-(Real.log 2 / 2)) ^ r := by
  set a : ℝ := r * T with ha_def
  have ha : 0 ≤ a := by positivity
  have hc := n77_s10_c_le hT r
  have hA := n77_s10_a_le hT r
  have hAM := n77_s10_A_le hT hT1 (-(r / 2 : ℝ))
  have hM := n77_s10_M_le hT hT1 (c := -(r / 2 : ℝ)) (by have := r.cast_nonneg (α := ℝ); linarith)
  have hca : -2 * -((r : ℝ) / 2) * T = a := by rw [ha_def]; ring
  rw [hca] at hM
  have hh := n77_s10_h_le ha
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hCM := n77_s10_CM_pos
  rw [norm_mul]
  set X := -(a ^ 2 / 2 + n77_s10_I1 a) / T
  set Y := n77_s10_g a / T
  have hprod : ‖n74_d_c (n77_r9_pk T) r‖ * ‖n74_d_a (n77_r9_pk T) (-(r : ℤ) - 1)‖ ≤
      (2 * √2 * Real.exp X) * (√2 * (2 * (n77_s10_CM / √T * (1 + a) * Real.exp Y))) := by
    refine mul_le_mul hc (hA.trans ?_) (norm_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_left (hAM.trans ?_) h2
    linarith
  have hmid : (2 * √2 * Real.exp X) * (√2 * (2 * (n77_s10_CM / √T * (1 + a) * Real.exp Y))) =
      8 * n77_s10_CM / √T * ((1 + a) * Real.exp (X + Y)) := by
    rw [Real.exp_add X Y]
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (4 * n77_s10_CM / √T * (1 + a) * Real.exp X * Real.exp Y) * hs2
  have hexp : X + Y ≤ -(a ^ 2 / 8) + r * -(Real.log 2 / 2) := by
    have e1 : X + Y = (n77_s10_g a - a ^ 2 / 2 - n77_s10_I1 a) / T := by
      simp only [X, Y]; ring
    rw [e1]
    have e2 : (n77_s10_g a - a ^ 2 / 2 - n77_s10_I1 a) / T ≤
        (-(a ^ 2 / 8) - Real.log 2 / 2 * a) / T := div_le_div_of_nonneg_right hh hT.le
    have e3 : (-(a ^ 2 / 8) - Real.log 2 / 2 * a) / T =
        -(a ^ 2 / 8 / T) - Real.log 2 / 2 * r := by
      rw [ha_def]; field_simp
    have e4 : a ^ 2 / 8 ≤ a ^ 2 / 8 / T := by
      rw [le_div_iff₀ hT]; nlinarith [sq_nonneg a]
    linarith
  have hpoly : (1 + a) * Real.exp (-(a ^ 2 / 8)) ≤ 3 := by
    have h1 := Real.add_one_le_exp (a ^ 2 / 8)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [sq_nonneg (a - 4 / 3)]
  have hfin : 8 * n77_s10_CM / √T * ((1 + a) * Real.exp (X + Y)) ≤
      24 * n77_s10_CM / √T * Real.exp (-(Real.log 2 / 2)) ^ r := by
    rw [← Real.exp_nat_mul]
    have h3 : (1 + a) * Real.exp (X + Y) ≤ 3 * Real.exp (r * -(Real.log 2 / 2)) := by
      calc (1 + a) * Real.exp (X + Y) ≤
            (1 + a) * Real.exp (-(a ^ 2 / 8) + r * -(Real.log 2 / 2)) := by gcongr
        _ = (1 + a) * Real.exp (-(a ^ 2 / 8)) * Real.exp (r * -(Real.log 2 / 2)) := by
            rw [Real.exp_add]; ring
        _ ≤ 3 * Real.exp (r * -(Real.log 2 / 2)) := by gcongr
    calc _ ≤ 8 * n77_s10_CM / √T * (3 * Real.exp (r * -(Real.log 2 / 2))) := by gcongr
      _ = _ := by ring
  exact hprod.trans (hmid.le.trans hfin)

lemma n77_s10_q_lt : Real.exp (-(Real.log 2 / 2)) < 1 :=
  Real.exp_lt_one_iff.2 (by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith)

/-- **Theorem 320 (1)**: `|G(+1)| + |G(−1)| ≤ C·T^{−1/2}` on the radius for `0 < T < 1`.
[formalises: v281 Theorem 320 (1)] -/
theorem n77_s10_T320_1 : ∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ →
    ‖n74_d_G 1 (n77_r9_pk T)‖ + ‖n74_d_G (-1) (n77_r9_pk T)‖ ≤ C / √T := by
  set q := Real.exp (-(Real.log 2 / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 := n77_s10_q_lt
  set K := 24 * n77_s10_CM
  have hK : 0 ≤ K := by have := n77_s10_CM_pos; positivity
  refine ⟨2 * K * (1 - q)⁻¹, 1, one_pos, fun T hT hT1 ↦ ?_⟩
  have hsT : 0 < √T := Real.sqrt_pos.2 hT
  have hgeo := summable_geometric_of_lt_one hq0 hq1
  have hbound : ∀ ε : ℂ, ‖ε‖ = 1 → ‖n74_d_G ε (n77_r9_pk T)‖ ≤ K / √T * (1 - q)⁻¹ := by
    intro ε hε
    have hterm : ∀ r : ℕ, ‖ε ^ r * n74_d_c (n77_r9_pk T) r *
        n74_d_a (n77_r9_pk T) (-(r : ℤ) - 1)‖ ≤ K / √T * q ^ r := fun r ↦ by
      rw [mul_assoc, norm_mul, norm_pow, hε, one_pow, one_mul]
      exact n77_s10_term_le hT hT1.le r
    have hs : Summable fun r : ℕ ↦ ‖ε ^ r * n74_d_c (n77_r9_pk T) r *
        n74_d_a (n77_r9_pk T) (-(r : ℤ) - 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hgeo.mul_left _)
    rw [n74_d_G]
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine (hs.tsum_le_tsum hterm (hgeo.mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h1 := hbound 1 (by simp)
  have h2 := hbound (-1) (by simp)
  have e : 2 * K * (1 - q)⁻¹ / √T = K / √T * (1 - q)⁻¹ + K / √T * (1 - q)⁻¹ := by ring
  rw [e]
  exact add_le_add h1 h2

/-- **Theorem 320 (whole)**: on the radius `p = −e^{−T/2}`, (1) `G(±1) = O(T^{−1/2})`, and (2)
`G′(−1) = 4e^{π²/(12T)}(1 + O(T))`,
`G′(+1) = −4√(2π/(7T)) sin(3π/7) e^{5π²/(84T)}(1 + O(T))`. Supersedes `n77_s9_T320_2`
(which assumed part (1)).
[formalises: v281 Theorem 320] -/
theorem n77_s10_T320 :
    (∃ C δ : ℝ, 0 < δ ∧ ∀ T : ℝ, 0 < T → T < δ →
      ‖n74_d_G 1 (n77_r9_pk T)‖ + ‖n74_d_G (-1) (n77_r9_pk T)‖ ≤ C / √T) ∧
    (∃ g : ℝ → ℂ, n77_s9_OneO g ∧ ∀ T : ℝ, 0 < T →
      n74_d_Gp (-1) (n77_r9_pk T) = 4 * cexp (π ^ 2 / (12 * T)) * g T) ∧
    (∃ g : ℝ → ℂ, n77_s9_OneO g ∧ ∀ T : ℝ, 0 < T →
      n74_d_Gp 1 (n77_r9_pk T) = -4 * (Real.sin (3 * π / 7) : ℂ) *
        (2 * π / (7 * T)) ^ (1 / 2 : ℂ) * cexp (5 * π ^ 2 / (84 * T)) * g T) :=
  ⟨n77_s10_T320_1, n77_s9_T320_2 n77_s10_T320_1⟩

end MockTheta.N77
