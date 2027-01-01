module

public import MockTheta.N77Q20Gen
import Mathlib.Tactic

/-!
# v280 Lemma P387: the one-bend half-blocks

* `n77_q20_bentR`: a one-bend right contour `R₁ ∪ R₂` with Q9's certified descent
  (`n77_q9_BentR`) carries `|H̃_a(s)| ≤ K_B e^{−κ|s|}` (Lemma P386 (3)(c) through
  `n77_q12_contour_bd`) and its integral equals that over the right half of any admissible `Γ_δ`
  (Lemma P386 (3)(b), `n77_q19_homG`, then a rotation);
* `n77_q20_bentLJh`: the same for the one-bend left contour of `J-half` (`α₁ = 87°`, `r_c = 2`,
  `α₂ = 73.5°` on `[149.5°, 161°]`; Lemma P386 (2), `n77_q14_contour_bd`, `n77_q18_homL`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

set_option maxHeartbeats 1600000 in
-- many angle inequalities in one declaration
/-- **A one-bend right half-block** `n77_q9_BentR γ₀ r_c ψ u_c e₀ e₁ a₀ κ` (the rational conditions
of `n77_q13_sec_bent` on the parameters): for `a ≤ a₀`, small `x` with `ε ∈ [e₀°, e₁°]`,
`|H_{a+1}(s)| ≤ Ce^{−κ|s|}` on `R₁ ∪ R₂`, and the integral over `R₁ ∪ R₂` equals the integral
over the right half of any admissible `Γ_δ`. -/
theorem n77_q20_bentR {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {κ : ℝ}
    (hκ : 0 < κ) {γ0 rc ψ uc e0 e1 a0 : ℝ} (hB : n77_q9_BentR γ0 rc ψ uc e0 e1 a0 κ)
    (he0 : -60 ≤ e0) (he1 : e1 ≤ 0) (hb1 : 0 < γ0) (hb2 : γ0 ≤ 88) (hb3 : 90 ≤ γ0 - e0)
    (hb4 : -45 ≤ ψ) (hb5 : 2 * ψ < e0) (hrc : 0 < rc) (huc : 0 ≤ uc)
    (hb6 : 0 ≤ 1 + uc * ψ / 180) (hG8 : rc + 1 / 2 ≤ 157 / 50 * (1 + uc * ψ / 180))
    (hG9 : 1 / 10 ≤ rc * (-((γ0 - e0 - 90) * (63 / 20) / 180)) +
      uc * (1 - (ψ * (63 / 20) / 180) ^ 2 / 2))
    {a C : ℝ} (ha : a ≤ a0) (hC : n77_q12_KB rc uc n77_q10_A ≤ C) {x : ℂ} (hx : x ≠ 0)
    (hxs : ‖x‖ ≤ x0) (hx640 : ‖x‖ ≤ 1 / 640) (hxr : n77_q20_inR (.bentR γ0 rc ψ e0 e1) x) :
    (∀ s : ℂ, n77_q20_onR (.bentR γ0 rc ψ e0 e1) x s →
      ‖n77_m9_H x (a + 1) s‖ ≤ C * Real.exp (-(κ * ‖s‖))) ∧
    ∀ δ : ℝ, n77_q20_adm x δ →
      n77_q20_hR (n77_m9_H x (a + 1)) x (.bentR γ0 rc ψ e0 e1) =
        n77_q20_rR (n77_m9_H x (a + 1)) x δ := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  simp only [n77_q20_inR, n77_q20_lo, n77_q20_hi] at hxr
  obtain ⟨h1, h2⟩ := hxr
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hA := n77_q20_A_eq
  have hE := n77_q20_E_eq
  set ε := arg x with hεdef
  set ψr := ψ * π / 180 with hψr
  set γr := γ0 * π / 180 with hγr
  -- angle facts
  have m0 := n77_q13_mono he0; have m1 := n77_q13_mono he1
  have m2 := n77_q13_mono hb2; have m3 := n77_q13_smono hb1
  have m4 := n77_q13_mono hb4; have m5 := n77_q13_smono hb5
  have m6 := n77_q13_mono hb3
  simp only [zero_mul, zero_div] at m1 m3
  have e2 : (2 * ψ) * π / 180 = 2 * ψr := by rw [hψr]; ring
  rw [e2] at m5
  have e3 : (γ0 - e0) * π / 180 = γr - e0 * π / 180 := by rw [hγr]; ring
  rw [e3] at m6
  have h90 : (90 : ℝ) * π / 180 = π / 2 := by ring
  rw [h90] at m6
  have hε : |ε| ≤ n77_q10_E := by rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hε3 : |ε| ≤ π / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsψ : Real.sin ψr < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hcψ : 2 / 3 ≤ Real.cos ψr := n77_q13_cos45 hb4 (by linarith)
  have hsψ1 : -Real.sin ψr ≤ 1 := by linarith [Real.neg_one_le_sin ψr]
  -- G8 and G9
  have g8 : -(π - 1 / 2) ≤ rc * Real.sin (ε - γr) + uc * Real.sin ψr := by
    have s1 : -1 ≤ Real.sin (ε - γr) := Real.neg_one_le_sin _
    have s2 : ψr ≤ Real.sin ψr := by
      have := Real.sin_le (x := -ψr) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have k1 : -rc ≤ rc * Real.sin (ε - γr) := by
      have := mul_le_mul_of_nonneg_left s1 hrc.le; linarith
    have k2 : uc * ψr ≤ uc * Real.sin ψr := mul_le_mul_of_nonneg_left s2 huc
    have k3 : rc + 1 / 2 ≤ π * (1 + uc * ψ / 180) := by
      have h157 : (157 / 50 : ℝ) ≤ π := by norm_num at hp1 ⊢; linarith
      have := mul_le_mul_of_nonneg_right h157 hb6; linarith
    have k4 : π * (1 + uc * ψ / 180) = π + uc * ψr := by rw [hψr]; ring
    linarith
  have g9 : 1 / 10 ≤ rc * Real.cos (ε - γr) + uc * Real.cos ψr := by
    have c1 : Real.cos (γr - e0 * π / 180) ≤ Real.cos (ε - γr) := by
      rw [← Real.cos_neg (ε - γr), neg_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have c2 : -(γr - e0 * π / 180 - π / 2) ≤ Real.cos (γr - e0 * π / 180) := by
      have : Real.cos (γr - e0 * π / 180) = -Real.sin (γr - e0 * π / 180 - π / 2) := by
        rw [Real.sin_sub_pi_div_two]; ring
      rw [this]
      linarith [Real.sin_le (x := γr - e0 * π / 180 - π / 2) (by linarith)]
    have c3 : 1 - ψr ^ 2 / 2 ≤ Real.cos ψr := Real.one_sub_sq_div_two_le_cos
    have q0 : 0 ≤ γ0 - e0 - 90 := by linarith
    have q1 : -((γ0 - e0 - 90) * (63 / 20) / 180) ≤ -(γr - e0 * π / 180 - π / 2) := by
      have : γr - e0 * π / 180 - π / 2 = (γ0 - e0 - 90) * π / 180 := by rw [hγr]; ring
      rw [this]
      have h63 : π ≤ 63 / 20 := by norm_num at hp2 ⊢; linarith
      have := mul_le_mul_of_nonneg_left h63 q0
      linarith
    have q2 : ψr ^ 2 ≤ (ψ * (63 / 20) / 180) ^ 2 := by
      have hψ0 : ψ ≤ 0 := by linarith
      have h63 : π ≤ 63 / 20 := by norm_num at hp2 ⊢; linarith
      have u1 : ψ * (63 / 20) ≤ ψ * π := mul_le_mul_of_nonpos_left h63 hψ0
      have u2 : ψ * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hψ0 hpi.le
      have := sq_le_sq' (a := ψr) (b := -(ψ * (63 / 20) / 180)) (by rw [hψr]; linarith)
        (by rw [hψr]; linarith)
      rwa [neg_sq] at this
    have q3 : rc * (-((γ0 - e0 - 90) * (63 / 20) / 180)) ≤ rc * Real.cos (ε - γr) := by
      apply mul_le_mul_of_nonneg_left _ hrc.le; linarith
    have q4 : uc * (1 - (ψ * (63 / 20) / 180) ^ 2 / 2) ≤ uc * Real.cos ψr := by
      apply mul_le_mul_of_nonneg_left _ huc; linarith
    linarith
  have hπc := mul_le_mul_of_nonneg_left hcψ (by linarith : (0 : ℝ) ≤ π - 1 / 2)
  have hsc1 : 1 / 10 * -Real.sin ψr ≤ (π - 1 / 2) * Real.cos ψr := by linarith
  have hsc2 : 2 * -Real.sin ψr ≤ 30 * Real.cos ψr := by linarith
  have hBH : n77_q12_BH x a κ γr ψr rc uc (1 / 10) 30 n77_q10_A := by
    obtain ⟨d1, d2, d3⟩ := hB a ε ha h1 h2
    refine ⟨⟨Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith), hsψ,
      by linarith, hrc, huc, by norm_num, by norm_num, g8, g9, hsc1⟩,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩, n77_q10_A_lt,
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith), by norm_num,
      by linarith, hsc2, d1, ?_, ?_⟩
    · intro u hu hu'; exact d2 u hu hu'
    · intro u hu; exact d3 u hu
  have hX : n77_q12_XS x (1 / 10) 30 :=
    ⟨hx, by linarith, hε3, by linarith, by norm_num; linarith⟩
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx)
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rintro s ⟨c, u, hc0, hc1, hu, hcu, hs⟩
    have h := n77_q12_contour_bd hBH hX hc0 hc1 hu hcu hs
    have hsl := n77_q20_s_le hs
    rw [abs_of_nonneg (mul_nonneg hc0 hrc.le), abs_of_nonneg hu] at hsl
    have hexp : -(κ * (c * rc + u)) / ‖n62_s_t x‖ ≤ -(κ * ‖s‖) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ htn]
      have := mul_le_mul_of_nonneg_left hsl hκ.le
      linarith
    have hKB := (n77_q12_KB_pos (rc := rc) (uc := uc) hAc).le
    calc ‖n77_m9_H x (a + 1) s‖
        ≤ n77_q12_KB rc uc n77_q10_A * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) := h
      _ ≤ n77_q12_KB rc uc n77_q10_A * Real.exp (-(κ * ‖s‖)) := by gcongr
      _ ≤ C * Real.exp (-(κ * ‖s‖)) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  · have hBG : n77_q19_BG x γr ψr rc uc (1 / 10) 30 n77_q10_A := by
      obtain ⟨g, b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -, -⟩ := hBH
      exact ⟨g, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    have hG : ∀ c u : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ u → ∀ s : ℂ,
        2 * π * x * s = ((c * rc : ℝ) : ℂ) * n77_q12_E (arg x - γr) + (u : ℂ) * n77_q12_E ψr →
        DifferentiableAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) s ∧
          ‖(fun _ : ℂ ↦ (1 : ℂ)) s‖ ≤ 1 * Real.exp (0 * (c * rc + u) / ‖n62_s_t x‖) :=
      fun c u _ _ _ s _ ↦ ⟨differentiableAt_const _, by simp⟩
    have e := n77_q19_homG hBG hX a zero_le_one le_rfl hG δ
    simp only [mul_one] at e
    have e' : n77_q20_hR (n77_m9_H x (a + 1)) x (.bentR γ0 rc ψ e0 e1) -
        n77_q20_rL (n77_m9_H x (a + 1)) x δ =
        n77_q20_rR (n77_m9_H x (a + 1)) x (ε / 2 - ψr) -
          n77_q20_rL (n77_m9_H x (a + 1)) x δ := e
    rw [sub_left_injective e']
    have had : n77_q20_adm x (ε / 2 - ψr) := by
      refine ⟨by linarith, ?_, ?_⟩
      · rw [show ε / 2 - (ε / 2 - ψr) = ψr by ring, hA]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [show ε / 2 + (ε / 2 - ψr) = ε - ψr by ring, hA]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    exact (n77_q20_rot hC0 hΦ hx hxs hε had hδ (a + 1)).1

set_option maxHeartbeats 800000 in
-- many angle inequalities in one declaration
/-- **The one-bend left half-block of `J-half`** (`n77_q9_Jh_L6_blk`: `α₁ = 87°`, `r_c = 2`,
`α₂ = 73.5°`, `ε ∈ [149.5°, 161°]`): for `a ≥ ½`, `|H_a(s)| ≤ Ce^{−3|s|/100}` on `L₁ ∪ L₂`, and the
integral over `L₁ ∪ L₂` equals the integral over the left half of any admissible `Γ_δ`. -/
theorem n77_q20_bentLJh {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {a C : ℝ}
    (ha : 1 / 2 ≤ a) (hC : n77_q14_KB n77_q10_A ≤ C) {x : ℂ} (hx : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx800 : ‖x‖ ≤ 1 / 800) (hxr : n77_q20_inR (.bentL 87 2 (147 / 2) (299 / 2) 161) x) :
    (∀ s : ℂ, n77_q20_onL (.bentL 87 2 (147 / 2) (299 / 2) 161) x s →
      ‖n77_m9_H x a s‖ ≤ C * Real.exp (-(3 / 100 * ‖s‖))) ∧
    ∀ δ : ℝ, n77_q20_adm x δ →
      n77_q20_hL (n77_m9_H x a) x (.bentL 87 2 (147 / 2) (299 / 2) 161) =
        n77_q20_rL (n77_m9_H x a) x δ := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  simp only [n77_q20_inR, n77_q20_lo, n77_q20_hi] at hxr
  obtain ⟨h1, h2⟩ := hxr
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hA := n77_q20_A_eq
  have hE := n77_q20_E_eq
  set ε := arg x with hεdef
  set α1 : ℝ := 87 * π / 180 with hα1
  set α2 : ℝ := (147 / 2) * π / 180 with hα2
  have hc87 := n77_q14_cos87
  have hμ1 : 1 / 20 * Real.sin α1 ≤ Real.cos α1 := by
    have := Real.sin_le_one α1; linarith
  have hμ2 : 1 / 20 * Real.sin α2 ≤ Real.cos α2 := by
    have := Real.sin_le_one α2
    have : Real.cos α1 ≤ Real.cos α2 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have him : x.im = ‖x‖ * Real.sin ε := by
    rw [hεdef, Complex.sin_arg]; field_simp
  have hsin : 1 / 4 ≤ Real.sin ε := by
    rw [← Real.sin_pi_sub]
    refine n77_q14_sin19.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by linarith) (by linarith))
  have hXh : n77_q14_Xh (1 / 4) x :=
    ⟨hx, by norm_num, by norm_num, by linarith, by rw [him]; nlinarith⟩
  have hg : n77_q14_GL x α1 α2 2 n77_q10_A :=
    ⟨hXh, by positivity, by linarith, by linarith, by norm_num,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩,
      by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩, n77_q10_A_lt,
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith), hμ1, hμ2⟩
  obtain ⟨d1, d2⟩ := n77_q9_Jh_L6_blk a ε ha h1 h2
  have hB : n77_q14_BHL x a (3 / 100) α1 α2 2 n77_q10_A := ⟨hg, d1, d2⟩
  have hε : |ε| ≤ n77_q10_E := by rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx)
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · rintro s ⟨c, u, hc0, hc1, hu, hcu, hs⟩
    have h := n77_q14_contour_bd hB hc0 hc1 hu hcu hs
    have hsl := n77_q20_s_le hs
    rw [abs_neg, abs_neg, abs_of_nonneg (mul_nonneg hc0 (by norm_num : (0 : ℝ) ≤ 2)),
      abs_of_nonneg hu] at hsl
    have hexp : -(3 / 100 * (c * 2 + u)) / ‖n62_s_t x‖ ≤ -(3 / 100 * ‖s‖) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ htn]
      linarith
    have hKB := (n77_q14_KB_pos hAc).le
    calc ‖n77_m9_H x a s‖
        ≤ n77_q14_KB n77_q10_A * Real.exp (-(3 / 100 * (c * 2 + u)) / ‖n62_s_t x‖) := h
      _ ≤ n77_q14_KB n77_q10_A * Real.exp (-(3 / 100 * ‖s‖)) := by gcongr
      _ ≤ C * Real.exp (-(3 / 100 * ‖s‖)) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  · have hgs : n77_q18_GLs (1 / 4) (1 / 20) x α1 α2 2 n77_q10_A := by
      obtain ⟨hX, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hg
      exact ⟨hX, by norm_num, by norm_num, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
    have e := (n77_q18_homL hgs a δ).1
    have e' : n77_q20_rR (n77_m9_H x a) x δ -
        n77_q20_hL (n77_m9_H x a) x (.bentL 87 2 (147 / 2) (299 / 2) 161) =
        n77_q20_rR (n77_m9_H x a) x δ - n77_q20_rL (n77_m9_H x a) x (ε / 2 - α2) := e
    rw [sub_right_injective e']
    have had : n77_q20_adm x (ε / 2 - α2) := by
      refine ⟨by linarith, ?_, ?_⟩
      · rw [show ε / 2 - (ε / 2 - α2) = α2 by ring, hA]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [show ε / 2 + (ε / 2 - α2) = ε - α2 by ring, hA]
        exact abs_le.2 ⟨by linarith, by linarith⟩
    exact (n77_q20_rot hC0 hΦ hx hxs hε had hδ a).2

end MockTheta.N77
