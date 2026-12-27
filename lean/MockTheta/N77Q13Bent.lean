module

public import MockTheta.N77Q13Gen
import Mathlib.Tactic

/-!
# The remainder bound on a range with a one-bend right half (for v280 Theorem 316)

`n77_q13_sec_bent`: on `e₀° ≤ arg x ≤ e₁° ≤ 0°`, a straight left half-block `n77_q9_LRay` and a
one-bend right contour `n77_q9_BentR` (Q9's certified descent on `R₁ ∪ R₂`) give the remainder
bound `n77_q13_SecRem` for `H̃_a = H_{a+1}`, through `n77_q12_rem_bent` with `X₀ = 1/10`,
`K₁ = 30`; the geometric conditions `n77_q12_BRg` and the sign conditions of `n77_q12_BH` are
reduced to two rational inequalities in the block parameters (`π ∈ (3.14, 3.15)`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

lemma n77_q13_mono {u v : ℝ} (h : u ≤ v) : u * π / 180 ≤ v * π / 180 :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h Real.pi_pos.le) (by norm_num)

lemma n77_q13_smono {u v : ℝ} (h : u < v) : u * π / 180 < v * π / 180 :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h Real.pi_pos) (by norm_num)

/-- `cos ψ ≥ 2/3` for `|ψ| ≤ 45°`. -/
lemma n77_q13_cos45 {ψ : ℝ} (h1 : -45 ≤ ψ) (h2 : ψ ≤ 0) : 2 / 3 ≤ Real.cos (ψ * π / 180) := by
  have hp := Real.pi_lt_d2
  have hp' := Real.pi_pos
  have l := Real.one_sub_sq_div_two_le_cos (x := ψ * π / 180)
  have a1 := n77_q13_mono h1
  have a2 := n77_q13_mono h2
  have : (ψ * π / 180) ^ 2 ≤ (45 * π / 180) ^ 2 := by
    exact sq_le_sq' (by linarith) (by linarith)
  have : (45 * π / 180) ^ 2 ≤ 2 / 3 := by nlinarith
  linarith

set_option maxHeartbeats 800000 in
-- many angle inequalities in one declaration
/-- **The remainder bound from a left straight half-block and a one-bend right contour.** -/
theorem n77_q13_sec_bent {S : Set ℝ} {κ : ℝ} (hκ : 0 < κ) {γL e0L e1L c0L : ℝ}
    (hL : n77_q9_LRay γL e0L e1L c0L κ) {γ0 rc ψ uc e0B e1B a0 : ℝ}
    (hB : n77_q9_BentR γ0 rc ψ uc e0B e1B a0 κ) {e0 e1 : ℝ}
    (hSc : ∀ a ∈ S, c0L ≤ a + 1 ∧ a ≤ a0) (he0L : e0L ≤ e0) (he1L : e1 ≤ e1L)
    (he0B : e0B ≤ e0) (he1B : e1 ≤ e1B) (he0 : -60 ≤ e0) (he1 : e1 ≤ 0)
    (hL1 : e1 < 2 * γL) (hL2 : -88 ≤ e0 - γL) (hL3 : e1 - γL ≤ 88) (hL4 : -88 ≤ γL)
    (hL5 : γL ≤ 88) (hb1 : 0 < γ0) (hb2 : γ0 ≤ 88) (hb3 : 90 ≤ γ0 - e0) (hb4 : -45 ≤ ψ)
    (hb5 : 2 * ψ < e0) (hrc : 0 < rc) (huc : 0 ≤ uc) (hb6 : 0 ≤ 1 + uc * ψ / 180)
    (hG8 : rc + 1 / 2 ≤ 157 / 50 * (1 + uc * ψ / 180))
    (hG9 : 1 / 10 ≤ rc * (-((γ0 - e0 - 90) * (63 / 20) / 180)) +
      uc * (1 - (ψ * (63 / 20) / 180) ^ 2 / 2)) :
    n77_q13_SecRem S (fun a ↦ a + 1) κ (e0 * π / 180) (e1 * π / 180) := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set C := C0 * n77_m9_cK n77_q10_A
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos hAc
  have hKB := n77_q12_KB_pos (rc := rc) (uc := uc) hAc
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨2 * C / κ + 4 * n77_q12_KB rc uc n77_q10_A / κ,
    min (n77_m9_c1 (1 / 20) κ / 4) (min (2 * π * x0) (2 * π / 640)),
    by positivity, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun a ha x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, hx640, hN, -⟩ := n77_q13_small hκ hx ht
  obtain ⟨hcL, haB⟩ := hSc a ha
  set ε := arg x with hεdef
  set ψr := ψ * π / 180 with hψr
  set γr := γ0 * π / 180 with hγr
  -- angle facts
  have m0 := n77_q13_mono he0; have m1 := n77_q13_mono he1
  have m2 := n77_q13_mono hb2; have m3 := n77_q13_smono hb1
  have m4 := n77_q13_mono hb4; have m5 := n77_q13_smono hb5
  have m6 := n77_q13_mono hb3
  have m7 := n77_q13_mono he0L; have m8 := n77_q13_mono he1L
  have m9 := n77_q13_mono he0B; have m10 := n77_q13_mono he1B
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
    -- `cos(ε − γ₀) ≥ cos(e₀ − γ₀) = −sin(γ₀ − e₀ − 90°) ≥ −(γ₀ − e₀ − 90°)`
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
    obtain ⟨d1, d2, d3⟩ := hB a ε haB (by linarith) (by linarith)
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
  -- the left ray
  have hδL : 0 < γL * π / 180 - ε / 2 := by
    have := n77_q13_smono hL1; rw [show (2 * γL) * π / 180 = 2 * (γL * π / 180) by ring] at this
    linarith
  have l2 := n77_q13_mono hL2; have l3 := n77_q13_mono hL3
  have l4 := n77_q13_mono hL4; have l5 := n77_q13_mono hL5
  have e4 : (e0 - γL) * π / 180 = e0 * π / 180 - γL * π / 180 := by ring
  have e5 : (e1 - γL) * π / 180 = e1 * π / 180 - γL * π / 180 := by ring
  rw [e4] at l2; rw [e5] at l3
  have hαL : |ε - γL * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγL : |γL * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hHL : ∀ r : ℝ, r ≤ 0 →
      ‖n77_m9_H x (a + 1) (r * n62_s_eg x (γL * π / 180 - ε / 2))‖ ≤
        C * Real.exp (-(κ * |r|)) := fun r hr ↦
    n77_q13_HL hC0 hΦ hL hcL hx hxs (by linarith) (by linarith) hε hδL hαL hγL hr
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) κ := by
    have := n77_q10_cos88; linarith
  have h := n77_q12_rem_bent hC0 hΦ hBH hX hxs hδ hδ1 hδ2 hδL
    (by rwa [show ε / 2 - (γL * π / 180 - ε / 2) = ε - γL * π / 180 by ring])
    (by rwa [show ε / 2 + (γL * π / 180 - ε / 2) = γL * π / 180 by ring])
    (by linarith) (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩) hκ hHL
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc (by linarith) hLc
  exact h

end MockTheta.N77
