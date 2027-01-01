module

public import MockTheta.N51GrowDefs
import Mathlib.Tactic

/-!
# v22 Theorem 13: the bounds (L2) for the integrand on the contour at real `x`

Real `0 < x ≤ ¼`, `t = −2πix`, `w = 2πby`, `Ψ = n29_Psi x (n29_c x)` (`n29_c x = ½`).

* `n51_g_Psi_strip`: in the strip `−π < Im w ≤ π`, `Ψ(w/(2πb)) = e^{−Λ(w)}`
  (at `Im w = π` by one step of the shift relation `n29_T_succ`);
* `n51_g_Psi_bound`: `|Ψ(w/(2πb))| ≤ 2e^{63π}·|e^{Li₂(−e^w)/t}|` on the strip and on the half-strip
  `Re w ≤ 0`, `π ≤ Im w ≤ 2π` (one shift of the functional equation, factor `≤ 2`, and Lemma F:
  v22 §2 (L2) on `C₁`, `C₂`; Lemma B (i) of v19 on `C₃`, `C₄`, `C₅`);
* `n51_g_E_bound`: `|n51_gE x ((a−1)/b) w| ≤ 2e^{63π}·|e^{V(w)/t}|` there;
* `n51_g_E_near`: `|n51_gE − e^{V/t}| ≤ C|t|·|e^{V/t}|` for `|Im w| ≤ π − ε` (Lemma B (ii)).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N47 MockTheta.N49 QSeries.Analytic

lemma n51_g_c_half {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : n29_c (x : ℂ) = 1 / 2 := by
  rw [n29_c, ← ofReal_inv, ofReal_re]
  have : 1 ≤ x⁻¹ := one_le_inv_iff₀.2 ⟨hx, hx1⟩
  rw [min_eq_left this]

lemma n51_g_w_div {x : ℝ} (hx : 0 < x) (w : ℂ) : n29_w x (w / (2 * π * z9_b x)) = w := by
  have hb := n29_b_ne (x := (x : ℂ)) (by simpa using hx)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n29_w]; field_simp

lemma n51_g_x_conds {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) :
    (x : ℂ) ≠ 0 ∧ ‖(x : ℂ)‖ ≤ 1 / 4 ∧ ‖(x : ℂ)‖ ≤ 2 * (x : ℂ).re ∧ 0 < (x : ℂ).re ∧
      (1 / 2 : ℝ) < ((x : ℂ)⁻¹).re := by
  have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  refine ⟨by exact_mod_cast hx.ne', by rw [hn]; exact hx4, by rw [hn, ofReal_re]; linarith,
    by simpa using hx, ?_⟩
  rw [← ofReal_inv, ofReal_re]
  have : 4 ≤ x⁻¹ := by rw [le_inv_comm₀ (by norm_num) hx]; linarith
  linarith

/-- In the strip `−π < Im w ≤ π`: `Ψ(w/(2πb)) = e^{−Λ(w)}`. -/
lemma n51_g_Psi_strip {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {w : ℂ} (h1 : -π < w.im)
    (h2 : w.im ≤ π) :
    n29_Psi x (n29_c x) (w / (2 * π * z9_b x)) = cexp (-fadInt x w (1 / 2)) := by
  obtain ⟨-, -, -, hxr, hxi⟩ := n51_g_x_conds hx hx4
  rw [n51_g_c_half hx (by linarith)]
  rcases h2.lt_or_eq with h2 | h2
  · exact n49_Psi_strip hxr (abs_lt.2 ⟨h1, h2⟩)
  · have hN : n29_N w = 0 + 1 := by
      rw [n29_N, h2, Int.floor_eq_iff]
      have : π / (2 * π) = 1 / 2 := by field_simp
      rw [this]; norm_num
    rw [n29_Psi, n51_g_w_div hx, hN,
      n29_T_succ hxr (by norm_num) (by norm_num) hxi (by
        rw [h2]; simp only [Int.cast_zero, mul_zero, sub_zero, sub_self, abs_zero]
        exact mul_pos Real.pi_pos hxr), n29_T]
    simp [n29_P]

/-- Above the strip, `Re w ≤ 0`, `π ≤ Im w ≤ 2π`: one shift, `|Ψ| ≤ 2e^{21π}|e^{Li₂/t}|`. -/
lemma n51_g_Psi_up {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {w : ℂ} (hre : w.re ≤ 0)
    (h1 : π ≤ w.im) (h2 : w.im ≤ 2 * π) :
    ‖n29_Psi x (n29_c x) (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hx0, hxn, hcone, hxr, -⟩ := n51_g_x_conds hx hx4
  have hN : n29_N w = 1 := by
    rw [n29_N, Int.floor_eq_iff]
    constructor
    · have : 1 / 2 ≤ w.im / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
      push_cast; linarith
    · have : w.im / (2 * π) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      push_cast; linarith
  rw [n51_g_c_half hx (by linarith), n29_Psi, n51_g_w_div hx, hN, n29_T, n29_P,
    ite_eq_left (by norm_num), norm_mul]
  simp only [Int.toNat_one, Finset.range_one, Finset.prod_singleton, Int.cast_one]
  set w' := w - 2 * π * I * 1
  have hw're : w'.re ≤ 0 := by simp [w', hre]
  have hw'im : |w'.im| ≤ π := by
    have : w'.im = w.im - 2 * π := by simp [w']
    rw [abs_le, this]; constructor <;> linarith
  have hexp : cexp w' = cexp w := by
    simp only [w']
    rw [Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
  have hB := n49_B_left hx0 hxn hcone hw're hw'im
  rw [hexp] at hB
  have hf : ‖n29_f x w ((0 : ℕ) : ℤ)‖ ≤ 2 := by
    rw [n29_f]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have : ((w - 2 * π * I * (((0 : ℕ) : ℤ) : ℂ) - π * I) / (x : ℂ)).re = w.re / x := by
      simp [Complex.div_ofReal_re]
    rw [this]
    have : Real.exp (w.re / x) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hre
      hx.le)
    linarith
  calc ‖cexp (-fadInt (x : ℂ) w' (1 / 2))‖ * ‖n29_f x w ((0 : ℕ) : ℤ)‖ ≤
        (Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) * 2 :=
        mul_le_mul hB hf (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **(L2), the bound**: `|Ψ(w/(2πb))| ≤ 2e^{63π}|e^{Li₂(−e^w)/t}|` on the strip
`−π < Im w ≤ π` and on `Re w ≤ 0`, `π ≤ Im w ≤ 2π`. -/
theorem n51_g_Psi_bound {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {w : ℂ}
    (hw : (-π < w.im ∧ w.im ≤ π) ∨ (w.re ≤ 0 ∧ π ≤ w.im ∧ w.im ≤ 2 * π)) :
    ‖n29_Psi x (n29_c x) (w / (2 * π * z9_b x))‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hN := norm_nonneg (cexp (Li2c (-cexp w) / (-2 * π * I * x)))
  rcases hw with ⟨h1, h2⟩ | ⟨hre, h1, h2⟩
  · obtain ⟨hx0, hxn, hcone, -, -⟩ := n51_g_x_conds hx hx4
    rw [n51_g_Psi_strip hx hx4 h1 h2]
    refine (n49_lemmaB_i_cone hx0 hxn hcone (abs_le.2 ⟨h1.le, h2⟩)).trans ?_
    nlinarith [Real.exp_pos (63 * π)]
  · refine (n51_g_Psi_up hx hx4 hre h1 h2).trans ?_
    gcongr; linarith

/-- The Gaussian factor: `e^{−πiy² + 2πuy} = e^{Q(w)/t}` at `y = w/(2πb)`, `u = (a−1)/b`. -/
lemma n51_g_gauss {x : ℝ} (hx : 0 < x) (a : ℝ) (w : ℂ) :
    -(π * I * (w / (2 * π * z9_b x)) ^ 2) + 2 * π * ((a - 1) / z9_b x) *
      (w / (2 * π * z9_b x)) = (-(w ^ 2 / 2) - 2 * π * I * (a - 1) * w) / (-2 * π * I * x) := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  generalize z9_b x = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma n51_g_E_eq {x : ℝ} (hx : 0 < x) (a : ℝ) (w : ℂ) :
    n51_gE x ((a - 1) / z9_b x) w =
      cexp ((-(w ^ 2 / 2) - 2 * π * I * (a - 1) * w) / (-2 * π * I * x)) *
        n29_Psi x (n29_c x) (w / (2 * π * z9_b x)) := by
  rw [n51_gE, n51_g_gauss hx]

lemma n51_g_exp_V (a : ℝ) (x : ℝ) (w : ℂ) :
    cexp (n51_gV a w / (-2 * π * I * x)) =
      cexp ((-(w ^ 2 / 2) - 2 * π * I * (a - 1) * w) / (-2 * π * I * x)) *
        cexp (Li2c (-cexp w) / (-2 * π * I * x)) := by
  rw [← Complex.exp_add, n51_gV, add_div]

/-- **(L2)** for the integrand: `|n51_gE x ((a−1)/b) w| ≤ 2e^{63π}|e^{V(w)/t}|`. -/
theorem n51_g_E_bound {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (a : ℝ) {w : ℂ}
    (hw : (-π < w.im ∧ w.im ≤ π) ∨ (w.re ≤ 0 ∧ π ≤ w.im ∧ w.im ≤ 2 * π)) :
    ‖n51_gE x ((a - 1) / z9_b x) w‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  rw [n51_g_E_eq hx, n51_g_exp_V, norm_mul, norm_mul]
  have := n51_g_Psi_bound hx hx4 hw
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * (a - 1) * w) / (-2 * π * I * x))‖ *
        (2 * Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
    _ = _ := by ring

/-- **(L2) near the saddle** (Lemma B (ii)): for `0 < ε` there is `C` with
`|n51_gE x ((a−1)/b) w − e^{V(w)/t}| ≤ C|t|·|e^{V(w)/t}|` for `|Im w| ≤ π − ε`. -/
theorem n51_g_E_near {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → ∀ (a : ℝ) (w : ℂ), |w.im| ≤ π - ε →
      ‖n51_gE x ((a - 1) / z9_b x) w - cexp (n51_gV a w / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * (x : ℂ)‖ * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  obtain ⟨C, hC, h⟩ := n49_lemmaB_ii_cone hε
  refine ⟨C, hC, fun x hx hx4 a w hw ↦ ?_⟩
  obtain ⟨hx0, hxn, hcone, -, -⟩ := n51_g_x_conds hx hx4
  have hw1 : -π < w.im := by have := (abs_le.1 hw).1; linarith
  have hw2 : w.im ≤ π := by have := (abs_le.1 hw).2; linarith
  rw [n51_g_E_eq hx, n51_g_Psi_strip hx hx4 hw1 hw2, n51_g_exp_V, ← mul_sub, norm_mul,
    norm_mul (cexp _) (cexp (Li2c _ / _))]
  have := h x hx0 hxn hcone w hw
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * (a - 1) * w) / (-2 * π * I * x))‖ *
        (C * ‖-2 * π * I * (x : ℂ)‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
    _ = _ := by ring

end MockTheta.N51
