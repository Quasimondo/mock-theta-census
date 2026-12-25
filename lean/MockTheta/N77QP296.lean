module

public import MockTheta.N76QP296
public import MockTheta.N77QV
import Mathlib.Tactic

/-!
# v229 Lemma P296 whole: `P̂_±` to 12 digits

`N76QPts` encloses `P_±` in discs of the radius `2³¹/2⁶⁴` because the ball of `A₁ = iV/2` used
there has the radius `5·10⁻¹²`. With `V` to `3·10⁻¹⁹` (`N77QV`) the ball of `A₁` has the radius
`4/2⁶⁴`, and the same root test (`f(c)`, `f(c + r) − f(c)` and a bound for `f″` in ball
arithmetic, `QSeries.Analytic.exists_root_of_ball`) succeeds with the radius `2²⁰/2⁶⁴ < 5.7·10⁻¹⁴`.
So `|Re P̂_± − a|, |Im P̂_± − b| ≤ 5·10⁻¹³` for the text's 12-digit values `a + bi`, which is
Lemma P296 (b) to the stated digits.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 MockTheta.N76
  QSeries.Ball QSeries.Ball.CBall

/-- `A₁ = iV/2` as a ball of the radius `4/2⁶⁴`. -/
def n77_qq_A1B : CBall := ⟨0, 9361184031599265137, 4⟩

lemma n77_qq_mem_A1 : Mem V211.A1 n77_qq_A1B := by
  obtain ⟨h1, h2⟩ := n77_qq_V_bounds
  unfold Mem
  have e : V211.A1 - n77_qq_A1B.c =
      (((V210.Vcl / 2 - 9361184031599265137 / S : ℝ)) : ℂ) * I := by
    apply Complex.ext <;> simp [V211.A1, n77_qq_A1B, c]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [n77_qq_A1B, S]
  constructor <;> push_cast <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `f(u) = A₁ + u²/2 − Li₂(e^{iû})/2` on the ball `U`, with the ball `n77_qq_A1B`. -/
def n77_qq_fcB (U : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (li2eB (add U n76_kk_hpB) ρ N).map fun L ↦
    add (add n77_qq_A1B (divInt (mulH U U) 2)) (neg (divInt L 2))

lemma n77_qq_mem_fcB {u : ℂ} {U y : CBall} (hu : Mem u U) {ρ : ℤ} {N : ℕ}
    (h : n77_qq_fcB U ρ N = some y) : Mem (n76_o_fc u) y := by
  unfold n77_qq_fcB at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hLm := mem_li2eB (mem_add hu n76_kk_mem_hp) hL
  rw [n76_gd_li2e_eq] at hLm
  have := mem_add (mem_add n77_qq_mem_A1 (mem_divInt (mem_mulH hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLm (d := 2) (by norm_num)))
  convert this using 1
  rw [n76_o_fc, n76_gp_Phi]; ring

/-- The check for a solution of `f(w) = v₀` in `|w − c| ≤ rS/S`, `c = (re + im·i)/S`. -/
def n77_qq_rootOK (re im rS ρ0 : ℤ) (N0 : ℕ) (ρ1 : ℤ) (N1 : ℕ) : Bool :=
  match n77_qq_fcB ⟨re, im, 0⟩ ρ0 N0, n77_qq_fcB ⟨re + rS, im, 0⟩ ρ1 N1,
      n76_q_f2B (add ⟨re, im, rS⟩ n76_kk_hpB) with
  | some F0, some F1, some F2 =>
    decide (2 * (normHi (add n76_q_v0B (neg F0)) + (add n76_q_v0B (neg F0)).rad) * S * S <
      (normLo (add F1 (neg F0)) - (add F1 (neg F0)).rad) * S * S -
        2 * (normHi F2 + F2.rad) * rS * rS)
  | _, _, _ => false

lemma n77_qq_rootOK_sound {re im rS ρ0 ρ1 : ℤ} {N0 N1 : ℕ} (hr : 0 < rS)
    (h : n77_qq_rootOK re im rS ρ0 N0 ρ1 N1 = true)
    (hst : ∀ z ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((rS : ℝ) / S), z ∈ n71_b_strip) :
    ∃ w ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((rS : ℝ) / S), n71_fi w = n76_o_v0 := by
  have hS := S_pos
  set c0 := CBall.c ⟨re, im, 0⟩
  set r : ℝ := (rS : ℝ) / S
  have hr' : 0 < r := div_pos (by exact_mod_cast hr) hS
  unfold n77_qq_rootOK at h
  split at h
  · next F0 F1 F2 h0 h1 h2 =>
    simp only [decide_eq_true_eq] at h
    have hW : ∀ z ∈ closedBall c0 r, z + π / 2 ∈ n76_W := fun z hz ↦ by
      have := hst z hz
      simp only [n71_b_strip, mem_ofPred_eq] at this
      simp only [n76_W, mem_ofPred_eq, add_re, div_ofNat_re, ofReal_re, abs_lt]
      constructor <;> linarith [this.1, this.2]
    have hc0 : c0 ∈ closedBall c0 r := mem_closedBall_self hr'.le
    have hcr : c0 + (r : ℂ) ∈ closedBall c0 r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr'.le]
    have m0 : Mem c0 ⟨re, im, 0⟩ := by simp [Mem, c0]
    have m1 : Mem (c0 + (r : ℂ)) ⟨re + rS, im, 0⟩ := by
      unfold Mem; simp only [c0, c, r]
      rw [show ((⟨((re : ℤ) : ℝ) / S, ((im : ℤ) : ℝ) / S⟩ : ℂ) + (((rS : ℝ) / S : ℝ) : ℂ)) -
        ⟨((re + rS : ℤ) : ℝ) / S, ((im : ℤ) : ℝ) / S⟩ = 0 by
          apply Complex.ext <;> simp [add_div]]
      simp
    have F0m := n77_qq_mem_fcB m0 h0
    have F1m := n77_qq_mem_fcB m1 h1
    rw [n76_o_fc_eq (hW _ hc0)] at F0m
    rw [n76_o_fc_eq (hW _ hcr)] at F1m
    have hY0 := n76_q_norm_le (mem_add n76_q_mem_v0 (mem_neg F0m))
    have hY1 := n76_q_norm_ge (mem_add F1m (mem_neg F0m))
    set K0 := normHi (add n76_q_v0B (neg F0)) + (add n76_q_v0B (neg F0)).rad
    set K1 := normLo (add F1 (neg F0)) - (add F1 (neg F0)).rad
    set K2 := normHi F2 + F2.rad
    have hM : ∀ z ∈ closedBall c0 r, ‖n76_q_f2 z‖ ≤ (K2 : ℝ) / S := fun z hz ↦ by
      have mz : Mem (z + π / 2) (add ⟨re, im, rS⟩ n76_kk_hpB) := by
        refine mem_add ?_ n76_kk_mem_hp
        unfold Mem; simp only [c]
        have := mem_closedBall.1 hz
        rw [dist_eq_norm] at this
        simpa [c0, c] using this
      rw [n76_q_f2_eq]
      exact n76_q_norm_le (n76_q_mem_f2B mz h2)
    refine QSeries.Analytic.exists_root_of_ball (f1 := n71_b_fD) (f2 := n76_q_f2)
      (M := (K2 : ℝ) / S) (A := (K1 : ℝ) / S) hr'
      (fun z hz ↦ n71_b_hasDerivAt_fi (hst z hz)) (fun z hz ↦ n71_b_hasDerivAt_fD (hst z hz))
      hM hY1 ?_
    have hh : ((2 * K0 * S * S : ℤ) : ℝ) < ((K1 * S * S - 2 * K2 * rS * rS : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hh
    have : 2 * ‖n76_o_v0 - n71_fi c0‖ ≤ 2 * ((K0 : ℝ) / S) := by
      have := hY0; rw [sub_eq_add_neg]; linarith
    calc 2 * ‖n76_o_v0 - n71_fi c0‖ ≤ 2 * ((K0 : ℝ) / S) := this
      _ < (K1 : ℝ) / S - 2 * ((K2 : ℝ) / S) * r ^ 2 := by
        simp only [r]
        rw [show 2 * ((K0 : ℝ) / S) = 2 * K0 * S * S / (S * S * S) by field_simp,
          show (K1 : ℝ) / S - 2 * ((K2 : ℝ) / S) * ((rS : ℝ) / S) ^ 2 =
            (K1 * S * S - 2 * K2 * rS * rS) / (S * S * S) by field_simp]
        exact div_lt_div_of_pos_right hh (by positivity)
  · cases h

/-- The radius `2²⁰` (in units of `2⁻⁶⁴`). -/
def n77_qq_rS : ℤ := 1048576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okP : n77_qq_rootOK 6625887947771658239 6911823218948966146 n77_qq_rS
    12683439813760362496 91 12683439813760362496 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n77_qq_okM : n77_qq_rootOK (-26188647025809278710) (-3099842217975933878) n77_qq_rS
    15594918044007155712 204 15594918044007155712 204 = true := by
  decide +kernel

lemma n77_qq_cb_bounds {re im : ℤ} {z : ℂ}
    (hz : z ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((n77_qq_rS : ℝ) / S)) :
    |z.re - (re : ℝ) / S| ≤ (n77_qq_rS : ℝ) / S ∧
      |z.im - (im : ℝ) / S| ≤ (n77_qq_rS : ℝ) / S := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm _).trans hz
  have h2 := (Complex.abs_im_le_norm _).trans hz
  simp only [sub_re, sub_im, c] at h1 h2
  exact ⟨h1, h2⟩

lemma n77_qq_rS_val : (n77_qq_rS : ℝ) = 1048576 := by norm_num [n77_qq_rS]

lemma n77_qq_Pp_close :
    ‖n76_o_Pp - CBall.c ⟨6625887947771658239, 6911823218948966146, 0⟩‖ ≤
      (n77_qq_rS : ℝ) / S := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hb := fun z hz ↦ n77_qq_cb_bounds (re := 6625887947771658239)
    (im := 6911823218948966146) (z := z) hz
  obtain ⟨w, hw, hfw⟩ := n77_qq_rootOK_sound (by norm_num [n77_qq_rS]) n77_qq_okP fun z hz ↦ by
    obtain ⟨h1, -⟩ := hb z hz
    rw [abs_le, n76_q_S_val, n77_qq_rS_val] at h1
    simp only [n71_b_strip, mem_ofPred_eq]
    constructor <;> push_cast at h1 ⊢ <;> norm_num at h1 <;> linarith [h1.1, h1.2]
  obtain ⟨h1, h2⟩ := hb w hw
  rw [abs_le, n76_q_S_val, n77_qq_rS_val] at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  have hG : w ∈ n75_c2_G := by
    simp only [n75_c2_G, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have := n76_q_ident_p hG hfw (by linarith)
  rw [← this, ← dist_eq_norm]
  exact hw

lemma n77_qq_Pm_close :
    ‖n76_o_Pm - CBall.c ⟨-26188647025809278710, -3099842217975933878, 0⟩‖ ≤
      (n77_qq_rS : ℝ) / S := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hb := fun z hz ↦ n77_qq_cb_bounds (re := -26188647025809278710)
    (im := -3099842217975933878) (z := z) hz
  obtain ⟨w, hw, hfw⟩ := n77_qq_rootOK_sound (by norm_num [n77_qq_rS]) n77_qq_okM fun z hz ↦ by
    obtain ⟨h1, -⟩ := hb z hz
    rw [abs_le, n76_q_S_val, n77_qq_rS_val] at h1
    simp only [n71_b_strip, mem_ofPred_eq]
    constructor <;> push_cast at h1 ⊢ <;> norm_num at h1 <;> linarith [h1.1, h1.2]
  obtain ⟨h1, h2⟩ := hb w hw
  rw [abs_le, n76_q_S_val, n77_qq_rS_val] at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  have hG : w ∈ n75_c2_G := by
    simp only [n75_c2_G, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have := n76_q_ident_m hG hfw (by linarith)
  rw [← this, ← dist_eq_norm]
  exact hw

/-- Real and imaginary parts of `P_±` to `5.7·10⁻¹⁴`. -/
lemma n77_qq_P_bounds :
    |n76_o_Pp.re - 6625887947771658239 / 18446744073709551616| ≤ 5.7e-14 ∧
    |n76_o_Pp.im - 6911823218948966146 / 18446744073709551616| ≤ 5.7e-14 ∧
    |n76_o_Pm.re - (-26188647025809278710) / 18446744073709551616| ≤ 5.7e-14 ∧
    |n76_o_Pm.im - (-3099842217975933878) / 18446744073709551616| ≤ 5.7e-14 := by
  have hp := n77_qq_Pp_close
  have hm := n77_qq_Pm_close
  have a1 := (Complex.abs_re_le_norm _).trans hp
  have a2 := (Complex.abs_im_le_norm _).trans hp
  have a3 := (Complex.abs_re_le_norm _).trans hm
  have a4 := (Complex.abs_im_le_norm _).trans hm
  simp only [sub_re, sub_im, c] at a1 a2 a3 a4
  rw [n76_q_S_val, n77_qq_rS_val] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  refine ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3.trans (by norm_num),
    a4.trans (by norm_num)⟩

/-- **Lemma P296 (b)**, the values to 12 digits: `P̂₊ = 1.929986432176 + 0.374690687491i` and
`P̂₋ = 0.151106926803 − 0.168042783355i`, each part within `5·10⁻¹³`. -/
theorem n77_qq_P_vals :
    |(n76_o_Pp + π / 2).re - 1.929986432176| ≤ 5e-13 ∧
    |(n76_o_Pp + π / 2).im - 0.374690687491| ≤ 5e-13 ∧
    |(n76_o_Pm + π / 2).re - 0.151106926803| ≤ 5e-13 ∧
    |(n76_o_Pm + π / 2).im - (-0.168042783355)| ≤ 5e-13 := by
  obtain ⟨a1, a2, a3, a4⟩ := n77_qq_P_bounds
  have hpi := Real.pi_gt_d20
  have hpi' := Real.pi_lt_d20
  simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
  rw [abs_le] at a1 a2 a3 a4 ⊢
  rw [abs_le, abs_le, abs_le]
  norm_num at a1 a2 a3 a4 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

/-- **Lemma P296** of v229: (a) the lifts `u(yε)`, `|y| ≤ r₀`, lie in `G′` at the distance
`≥ 0.004` from `e^{iψ₀}ℝ` and `≥ 0.17` from `2π + e^{iψ₀}ℝ`, with `Im u` of the sign of `y`;
(b) `P̂_± = P_± + π/2` to 12 digits, and the distances `1.6528`, `0.2027` of `Γ_±` from the line
`e^{iψ₀}ℝ` (and more than `4` from `2π + e^{iψ₀}ℝ`); (c) the ray inequality for `ψ₀ ≤ φ ≤ π/2`.

Scope: as `N76.n76_q_P296` (`G′ = n75_c2_G` for `G″`, (a) without statement (K) of v225), with
(b) to the text's 12 digits: each of the real and imaginary parts within `5·10⁻¹³`; the
distances to the text's 4 digits (`5·10⁻⁵`).
[formalises: v229 Lemma P296] -/
theorem n77_qq_P296 :
    (∀ y ∈ Icc (-n76_o_r0) n76_o_r0, n76_o_lift y ∈ n75_c2_G ∧
      0.004 ≤ n76_o_d (n76_o_lift y + π / 2) ∧
      0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_lift y + π / 2) ∧
      N48.n48_fLine 0.004 n76_nl_psi (n76_o_lift y + π / 2) ∧
      (y ≠ 0 → 0 < (n76_o_lift y).im / y)) ∧
    ((|(n76_o_Pp + π / 2).re - 1.929986432176| ≤ 5e-13 ∧
      |(n76_o_Pp + π / 2).im - 0.374690687491| ≤ 5e-13 ∧
      |(n76_o_Pm + π / 2).re - 0.151106926803| ≤ 5e-13 ∧
      |(n76_o_Pm + π / 2).im - (-0.168042783355)| ≤ 5e-13) ∧
      (∀ r : ℝ, |n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2) - 1.6528| ≤ 5e-5 ∧
        4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2)) ∧
      (∀ r : ℝ, |n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2) - 0.2027| ≤ 5e-5 ∧
        4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2))) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ φ ∈ Icc n76_nl_psi (π / 2),
      0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pp + r * n76_nl_om) - n76_o_v0)).re ∧
      0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pm - r * n76_nl_om) - n76_o_v0)).re) := by
  obtain ⟨ha, ⟨-, -, hd⟩, hc⟩ := n76_q_P296
  exact ⟨ha, ⟨n77_qq_P_vals, hd⟩, hc⟩

end MockTheta.N77
