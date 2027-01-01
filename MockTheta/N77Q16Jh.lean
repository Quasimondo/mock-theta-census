module

public import MockTheta.N77Q16BentR
public import MockTheta.N77Q14Jh
import Mathlib.Tactic

/-!
# Theorem 316 (1), the `ψ₀*` parts: `J` on `[−164°, −19°]`, `J − I` on `[−16°, −10.5°]`

The `ψ₀*` target at `a = c + x` (`c = ½` for `J`, `c = 3/2` for `J − I`) is the shifted
integrand `H_c·e^{its}`.  The remainder bounds (`n77_q16_SR`) come from the same certified blocks
of Q9 as the `ψ₁*` parts (`n77_q14_remJh`, `n77_q13_remh`), the decay `κ` of `H_c` halved by the
factor `|e^{its}| ≤ e^{|t||s|}`.  Gevrey bounds on the closed sectors and Nevanlinna–Sokal
(`n77_q16_BS_of`) give the Borel summability of the cut-plane functions
`P q^{1/2} J(b + 1/(2b))` and `P q^{1/2}(J − I)(b + 1/(2b))`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N49 MockTheta.N62

set_option maxHeartbeats 800000 in
-- many angle inequalities in one declaration
/-- **The `ψ₀*` remainder bound on `[149.5°, 161°]`** for `H_{1/2}·E`, from the one-bend left
contour `n77_q9_Jh_L6_blk` and the right half-block `n77_q9_Jh_R6_blk`. -/
theorem n77_q16_remJhB : n77_q16_SR (1 / 2) (3 / 200)
    ((299 / 2) * π / 180) (161 * π / 180) := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hκ : (0 : ℝ) < 3 / 100 := by norm_num
  have hκ2 : (0 : ℝ) < 3 / 100 / 2 := by norm_num
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ2
  set C := C0 * n77_m9_cK n77_q10_A
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos hAc
  have hKB := n77_q14_KB_pos hAc
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  rw [show (3 / 200 : ℝ) = 3 / 100 / 2 by norm_num]
  refine ⟨4 * C / (3 / 100) + 8 * n77_q14_KB n77_q10_A / (3 / 100),
    min (min (n77_m9_c1 (1 / 20) (3 / 100 / 2) / 4) (min (2 * π * x0) (2 * π / 640)))
      (min (2 * π / 800) (3 / 400)),
    by positivity, lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (by norm_num)), fun x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, -, hN, -⟩ := n77_q13_small hκ2 hx (ht.trans (min_le_left _ _))
  have ht2 := ht.trans (min_le_right _ _)
  have htk : ‖n62_s_t x‖ ≤ 3 / 100 / 4 := by
    have := ht2.trans (min_le_right _ _); linarith
  have ht1 : ‖n62_s_t x‖ ≤ 1 := by linarith
  have hx800 : ‖x‖ ≤ 1 / 800 := by
    have := ht2.trans (min_le_left _ _)
    rw [n62_s_norm_t] at this
    nlinarith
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
  obtain ⟨d1, d2⟩ := n77_q9_Jh_L6_blk (1 / 2) ε le_rfl h1 h2
  have hB : n77_q14_BHL x (1 / 2) (3 / 100) α1 α2 2 n77_q10_A := ⟨hg, d1, d2⟩
  have hδR : 0 < (163 / 2) * π / 180 - ε / 2 := by linarith
  have hαR : |ε - (163 / 2) * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγR : |(163 / 2) * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hε : |ε| ≤ n77_q10_E := by rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hHR : ∀ r : ℝ, 0 < r →
      ‖n77_m9_H x (1 / 2) (r * n62_s_eg x ((163 / 2) * π / 180 - ε / 2))‖ ≤
        C * Real.exp (-(3 / 100 * |r|)) := fun r hr ↦
    n77_q13_HR hC0 hΦ n77_q9_Jh_R6_blk (by norm_num) hx hxs h1 h2 hε hδR hαR hγR hr
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) (3 / 100 / 2) := by
    have := n77_q10_cos88; linarith
  have hdX : (1 / 20 : ℝ) ≤ π * Real.cos α1 - n77_m9_c1 (1 / 20) (3 / 100 / 2) := by
    have : Real.cos n77_q10_A ≤ Real.cos α1 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [hA]; linarith)
        (by rw [hA]; linarith)
    nlinarith
  have h := n77_q16_rem_bentL hC0 hΦ hB hxs hε hδ hδ1 hδ2 hδR
    (by rwa [show ε / 2 - ((163 / 2) * π / 180 - ε / 2) = ε - (163 / 2) * π / 180 by ring])
    (by rwa [show ε / 2 + ((163 / 2) * π / 180 - ε / 2) = (163 / 2) * π / 180 by ring])
    (by linarith) (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩) hκ htk ht1 hHR
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc hdX hLc
  exact h

/-- **The `ψ₀*` remainder bound on `[−164°, 161°]`** for `H_{1/2}·E`. -/
theorem n77_q16_remJh : n77_q16_SR (1 / 2) (3 / 200) ((-164) * π / 180) (161 * π / 180) := by
  have hS : (1 / 2 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 - 1 / 2 := by norm_num
  have e : (3 / 200 : ℝ) = 3 / 100 / 2 := by norm_num
  rw [e]
  have v0 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L0_blk n77_q9_Jh_R0_blk (e0 := -164)
    (e1 := -155) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v1 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L1_blk n77_q9_Jh_R1_blk (e0 := -156)
    (e1 := -139) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L2_blk n77_q9_Jh_R2_blk (e0 := -140)
    (e1 := -107) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L3_blk n77_q9_Jh_R3_blk (e0 := -108)
    (e1 := -43) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v4 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L4_blk n77_q9_Jh_R4_blk (e0 := -44)
    (e1 := 85) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v5 := n77_q16_sec_V (by norm_num) n77_q9_Jh_L5_blk n77_q9_Jh_R5_blk (e0 := 82)
    (e1 := 151) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u1 := n77_q16_SR_union v0 v1 (n77_q13_deg_le (by norm_num))
  have u2 := n77_q16_SR_union u1 v2 (n77_q13_deg_le (by norm_num))
  have u3 := n77_q16_SR_union u2 v3 (n77_q13_deg_le (by norm_num))
  have u4 := n77_q16_SR_union u3 v4 (n77_q13_deg_le (by norm_num))
  have u5 := n77_q16_SR_union u4 v5 (n77_q13_deg_le (by norm_num))
  rw [← e] at u5 ⊢
  exact n77_q16_SR_union u5 n77_q16_remJhB (n77_q13_deg_le (by norm_num))

/-- **The `ψ₀*` remainder bound on `[−16°, 169.5°]`** for `H_{3/2}·E`. -/
theorem n77_q16_remJIh : n77_q16_SR (3 / 2) (1 / 80) ((-16) * π / 180)
    ((339 / 2) * π / 180) := by
  have e : (1 / 80 : ℝ) = 1 / 40 / 2 := by norm_num
  have e3 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [e]
  have b1 := n77_q16_sec_bent (a := 1 / 2) (by norm_num) n77_q9_JIh_L0_blk n77_q9_JIh_R0_blk
    (e0 := -16) (e1 := 0) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rw [← e3] at b1
  have hS : (3 / 2 : ℝ) ≤ 3 / 2 ∧ (-1 / 2 : ℝ) ≤ 1 - 3 / 2 := by norm_num
  have v1 := n77_q16_sec_V (c := 3 / 2) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R1_blk (e0 := -1 / 2) (e1 := 5) hS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q16_sec_V (c := 3 / 2) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R2a_blk (e0 := 2) (e1 := 90) hS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v3 := n77_q16_sec_V (c := 3 / 2) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R2b_blk (e0 := 179 / 2) (e1 := 168) hS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v4 := n77_q16_sec_V (c := 3 / 2) (by norm_num) n77_q9_JIh_L2_blk
    n77_q9_JIh_R2b_blk (e0 := 166) (e1 := 339 / 2) hS (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have u1 := n77_q16_SR_union b1 v1 (n77_q13_deg_le (by norm_num))
  have u2 := n77_q16_SR_union u1 v2 (n77_q13_deg_le (by norm_num))
  have u3 := n77_q16_SR_union u2 v3 (n77_q13_deg_le (by norm_num))
  exact n77_q16_SR_union u3 v4 (n77_q13_deg_le (by norm_num))

lemma n77_q16_cz_half : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]

lemma n77_q16_cz_three : cexp (2 * π * I * ((3 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((3 / 2 : ℝ) : ℂ) = π * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]

/-- The Gevrey bound for `P q^{1/2} J(b + 1/(2b))` on `[−164°, 161°]`. -/
theorem n77_q16_gevJ : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
    n77_q10_hd (-328) ≤ arg x → arg x ≤ n77_q10_hd 322 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ‖n77_q16_GJ x - ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := n77_q16_gev n77_q16_cz_half (by norm_num)
    (by rw [hE]; linarith) (by rw [hE]; linarith) n77_q16_remJh
  refine ⟨A, B, t₀, hA, hB, ht₀, fun x hx h1 h2 ht K ↦ ?_⟩
  rw [n77_q13_hd_two (r := -164) (by norm_num)] at h1
  rw [n77_q13_hd_two (r := 161) (by norm_num)] at h2
  rw [← n77_q16_Gc_half hx]
  exact h x hx h1 h2 ht K

/-- The Gevrey bound for `P q^{1/2}(J − I)(b + 1/(2b))` on `[−16°, 169.5°]`. -/
theorem n77_q16_gevJI : ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ x : ℂ, x ≠ 0 →
    n77_q10_hd (-32) ≤ arg x → arg x ≤ n77_q10_hd 339 → ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ‖n77_q16_GJI x - ∑ k ∈ Finset.range K, n62_s_a0 k * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  obtain ⟨A, B, t₀, hA, hB, ht₀, h⟩ := n77_q16_gev n77_q16_cz_three (by norm_num)
    (by rw [hE]; linarith) (by rw [hE]; linarith) n77_q16_remJIh
  refine ⟨A, B, min t₀ π, hA, hB, lt_min ht₀ hpi, fun x hx h1 h2 ht K ↦ ?_⟩
  rw [n77_q13_hd_two (r := -16) (by norm_num)] at h1
  rw [n77_q13_hd_two (r := 339 / 2) (by norm_num)] at h2
  have hxn : ‖x‖ < 1 := by
    have := ht.trans (min_le_right _ _)
    rw [n62_s_norm_t] at this
    nlinarith
  have hsec : x ∈ n77_q10_sec 1 (-359) 359 := by
    have l1 : n77_q10_hd (-359) < arg x := by
      unfold n77_q10_hd; push_cast; linarith
    have l2 : arg x < n77_q10_hd 359 := by
      unfold n77_q10_hd; push_cast; linarith
    refine ⟨?_, hxn, l1, l2⟩
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨by linarith, hx⟩
  have e : n77_q16_GJI x = n77_q16_Gc (3 / 2) x := by
    rw [n77_q16_Gc_three hx, n77_q16_GJI, n77_q16_JmI hsec]; ring
  rw [e]
  exact h x hx h1 h2 (ht.trans (min_le_left _ _)) K

/-- **v280 Theorem 316 (1), `J` part for `ψ₀*`**: for every `θ₀ ∈ [−164°, −19°]` the Borel
transform `B` of `Φ₀` (coefficients `n62_s_a0`) continues to the strip of width `1/σ` around the
ray with the Nevanlinna–Sokal bound, and `q·ψ₀*`'s `J` part `P q^{1/2} J(b + 1/(2b))` equals
`𝒮_{θ₀}[B](t)` on `C_R(θ₀)` (`x = it/(2π)`).
Scope: the target is the cut-plane function `n77_q16_GJ` directly (no patch function); the
remainder bound on `[149.5°, 161°]` uses the one-bend left contour (`n77_q16_rem_bentL`).  The
Schwarz reflection is not covered here.
[formalises: v280 Theorem 316 (1, the J identity for ψ₀* on −164° to −19°)] -/
theorem n77_q16_thm316_one_J0 :
    n77_q16_BS n77_q16_GJ (n77_m9_deg (-164)) (n77_m9_deg (-19)) := by
  refine n77_q16_BS_of n77_q16_GJ_diff (by norm_num) (by norm_num) n77_q16_gevJ
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- **v280 Theorem 316 (1), `J − I` part for `ψ₀*`**: for every `θ₀ ∈ [−16°, −10.5°]` the Borel
transform of `Φ₀` continues with the Nevanlinna–Sokal bound and
`P q^{1/2}(J − I)(b + 1/(2b)) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)`.
Scope: the target is the cut-plane function `n77_q16_GJI` directly; on the sector it equals
`−P q^{1/2} J(b + 3/(2b))` (`n77_q16_JmI`), the shifted integrand `H_{3/2}·e^{its}`.  The Schwarz
reflection is not covered here.
[formalises: v280 Theorem 316 (1, the J − I identity for ψ₀* on −16° to −10.5°)] -/
theorem n77_q16_thm316_one_JI0 :
    n77_q16_BS n77_q16_GJI (n77_m9_deg (-16)) (n77_q10_hd (-21)) := by
  refine n77_q16_BS_of n77_q16_GJI_diff (by norm_num) (by norm_num) n77_q16_gevJI
    ?_ (by rw [← n77_q10_hd_deg]; norm_num) ?_
  · rw [← n77_q10_hd_deg]; exact n77_q10_hd_le (by norm_num)
  · rw [← n77_q10_hd_360, ← n77_q10_hd_add]; exact n77_q10_hd_le (by norm_num)

end MockTheta.N77
