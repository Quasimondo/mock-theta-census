module

public import MockTheta.N77Q14BLR
public import MockTheta.N77Q13JIh
public import MockTheta.N77Q9Pa
public import MockTheta.N77Q9Pb
import Mathlib.Tactic

/-!
# Theorem 316 (1), the `J` part for `ψ₁*` (`a = ½`) on `[−164°, −19°]`

The patch function is `F(½; ·) = n77_q10_Fp n77_q14_PJ (1/2)`, the integral of `H_{1/2}` over a
straight symmetric block of the six-block list `n77_q14_PJ` covering the `ε`-sector
`[−164°, 161°]`.  The Gevrey bound on the closed sector comes from the remainder bound
`n77_q13_SecRem`, assembled from Q9's certified blocks: straight half-blocks
`n77_q9_Jh_L0..L5`, `n77_q9_Jh_R0..R5` on `[−164°, 151°]` (`n77_q13_sec_V`) and the one-bend left
contour `n77_q9_Jh_L6_blk` with the straight right half-block `n77_q9_Jh_R6_blk` on
`[149.5°, 161°]` (`n77_q14_rem_bentL`, Lemma P386 (2)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- `sin 19° ≥ 1/4`. -/
lemma n77_q14_sin19 : 1 / 4 ≤ Real.sin (19 * π / 180) := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have h := Real.sin_gt_sub_cube (x := 19 * π / 180) (by positivity)
  have hy : 19 * π / 180 ≤ 34 / 100 := by linarith
  have h3 : (19 * π / 180) ^ 3 ≤ (34 / 100) ^ 3 := pow_le_pow_left₀ (by positivity) hy 3
  nlinarith

/-- `cos 87° ≥ 1/20`. -/
lemma n77_q14_cos87 : 1 / 20 ≤ Real.cos (87 * π / 180) := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  rw [show 87 * π / 180 = π / 2 - π / 60 by ring, Real.cos_pi_div_two_sub]
  have h := Real.sin_gt_sub_cube (x := π / 60) (by positivity)
  have hy : π / 60 ≤ 1 / 10 := by linarith
  have h3 : (π / 60) ^ 3 ≤ (1 / 10) ^ 3 := pow_le_pow_left₀ (by positivity) hy 3
  nlinarith

set_option maxHeartbeats 800000 in
-- many angle inequalities in one declaration
/-- **The remainder bound on `[149.5°, 161°]`** for `H_{1/2}`, from the one-bend left contour
`n77_q9_Jh_L6_blk` (`α₁ = 87°`, `r_c = 2`, `α₂ = 73.5°`) and the right half-block
`n77_q9_Jh_R6_blk` (`γ = 81.5°`). -/
theorem n77_q14_remJhB : n77_q13_SecRem n77_q13_Sh (fun a ↦ a) (3 / 100)
    ((299 / 2) * π / 180) (161 * π / 180) := by
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hκ : (0 : ℝ) < 3 / 100 := by norm_num
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set C := C0 * n77_m9_cK n77_q10_A
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos hAc
  have hKB := n77_q14_KB_pos hAc
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨2 * C / (3 / 100) + 4 * n77_q14_KB n77_q10_A / (3 / 100),
    min (min (n77_m9_c1 (1 / 20) (3 / 100) / 4) (min (2 * π * x0) (2 * π / 640)))
      (2 * π / 800),
    by positivity, lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (by positivity), fun a ha x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, -, hN, -⟩ := n77_q13_small hκ hx (ht.trans (min_le_left _ _))
  have hx800 : ‖x‖ ≤ 1 / 800 := by
    have := ht.trans (min_le_right _ _)
    rw [n62_s_norm_t] at this
    nlinarith
  have ha' : a = 1 / 2 := le_antisymm ha.2 ha.1
  set ε := arg x with hεdef
  set α1 : ℝ := 87 * π / 180 with hα1
  set α2 : ℝ := (147 / 2) * π / 180 with hα2
  -- the cone constants
  have hc87 := n77_q14_cos87
  have hμ1 : 1 / 20 * Real.sin α1 ≤ Real.cos α1 := by
    have := Real.sin_le_one α1; linarith
  have hμ2 : 1 / 20 * Real.sin α2 ≤ Real.cos α2 := by
    have := Real.sin_le_one α2
    have : Real.cos α1 ≤ Real.cos α2 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
    linarith
  -- `Im x ≥ |x|/4`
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
  obtain ⟨d1, d2⟩ := n77_q9_Jh_L6_blk a ε ha.1 h1 h2
  have hB : n77_q14_BHL x a (3 / 100) α1 α2 2 n77_q10_A := ⟨hg, d1, d2⟩
  -- the right ray
  have hδR : 0 < (163 / 2) * π / 180 - ε / 2 := by linarith
  have hαR : |ε - (163 / 2) * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hγR : |(163 / 2) * π / 180| ≤ n77_q10_A := by
    rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hε : |ε| ≤ n77_q10_E := by rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hHR : ∀ r : ℝ, 0 < r →
      ‖n77_m9_H x a (r * n62_s_eg x ((163 / 2) * π / 180 - ε / 2))‖ ≤
        C * Real.exp (-(3 / 100 * |r|)) := fun r hr ↦
    n77_q13_HR hC0 hΦ n77_q9_Jh_R6_blk (by linarith [ha.2]) hx hxs h1 h2 hε hδR hαR hγR hr
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) (3 / 100) := by
    have := n77_q10_cos88; linarith
  have hdX : (1 / 20 : ℝ) ≤ π * Real.cos α1 - n77_m9_c1 (1 / 20) (3 / 100) := by
    have : Real.cos n77_q10_A ≤ Real.cos α1 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [hA]; linarith)
        (by rw [hA]; linarith)
    nlinarith
  have h := n77_q14_rem_bentL hC0 hΦ hB hxs hε hδ hδ1 hδ2 hδR
    (by rwa [show ε / 2 - ((163 / 2) * π / 180 - ε / 2) = ε - (163 / 2) * π / 180 by ring])
    (by rwa [show ε / 2 + ((163 / 2) * π / 180 - ε / 2) = (163 / 2) * π / 180 by ring])
    (by linarith) (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩)
    (by rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩) hκ hHR
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc hdX hLc
  exact h

/-- **The remainder bound on `[−164°, 161°]`** for `H_{1/2}`. -/
theorem n77_q14_remJh : n77_q13_SecRem n77_q13_Sh (fun a ↦ a) (3 / 100)
    ((-164) * π / 180) (161 * π / 180) := by
  have hS : ∀ a ∈ n77_q13_Sh, 1 / 2 ≤ (fun a : ℝ ↦ a) a ∧ 1 / 2 ≤ 1 - (fun a : ℝ ↦ a) a :=
    fun a ha ↦ ⟨ha.1, by simp only; linarith [ha.2]⟩
  have v0 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L0_blk n77_q9_Jh_R0_blk (e0 := -164)
    (e1 := -155) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v1 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L1_blk n77_q9_Jh_R1_blk (e0 := -156)
    (e1 := -139) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L2_blk n77_q9_Jh_R2_blk (e0 := -140)
    (e1 := -107) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L3_blk n77_q9_Jh_R3_blk (e0 := -108)
    (e1 := -43) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v4 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L4_blk n77_q9_Jh_R4_blk (e0 := -44)
    (e1 := 85) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v5 := n77_q13_sec_V (by norm_num) n77_q9_Jh_L5_blk n77_q9_Jh_R5_blk (e0 := 82)
    (e1 := 151) hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u1 := n77_q13_SecRem_union v0 v1 (n77_q13_deg_le (by norm_num))
  have u2 := n77_q13_SecRem_union u1 v2 (n77_q13_deg_le (by norm_num))
  have u3 := n77_q13_SecRem_union u2 v3 (n77_q13_deg_le (by norm_num))
  have u4 := n77_q13_SecRem_union u3 v4 (n77_q13_deg_le (by norm_num))
  have u5 := n77_q13_SecRem_union u4 v5 (n77_q13_deg_le (by norm_num))
  exact n77_q13_SecRem_union u5 n77_q14_remJhB (n77_q13_deg_le (by norm_num))

/-- The blocks of the `J-half` patch (half degrees `(2γ, 2α₁, 2α₂)`), covering `[−328, 322]`. -/
def n77_q14_PJ : List (ℤ × ℤ × ℤ) :=
  [(-153, -175, -157), (-137, -175, -141), (-105, -175, -109), (-41, -175, -45),
    (87, -175, 83), (170, -10, 152)]

lemma n77_q14_okPJ : ∀ b ∈ n77_q14_PJ, n77_q10_blkOK b := by decide

lemma n77_q14_T307FJh :
    n77_q10_T307F n77_q14_PJ n77_q13_Sh (fun a ↦ a) n77_m9_tgtJ (-328) 322 := by
  have hP : ∀ b ∈ n77_q14_PJ, n77_q10_hd (-328) ≤ n77_q10_hd (b.1 + b.2.1) ∧
      n77_q10_hd (b.1 + b.2.2) ≤ n77_q10_hd 322 := by
    intro b hb
    simp only [n77_q14_PJ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨n77_q10_hd_le (by norm_num), n77_q10_hd_le (by norm_num)⟩
  have hR : n77_q13_SecRem n77_q13_Sh (fun a ↦ a) (3 / 100) (n77_q10_hd (-328))
      (n77_q10_hd 322) := by
    rw [n77_q13_hd_two (r := -164) (by norm_num), n77_q13_hd_two (r := 161) (by norm_num)]
    exact n77_q14_remJh
  have hT := n77_q13_T307_of n77_q14_okPJ (by norm_num) hR hP fun _ _ ↦ rfl
  exact n77_q10_T307F_of n77_q14_okPJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) hT (g0 := 87) (lo0 := -175) (hi0 := 83) (by simp [n77_q14_PJ]) (by norm_num)
    (by norm_num) fun _ _ _ _ _ ↦ rfl

/-- **v280 Theorem 316 (1), `J` part for `ψ₁*`**: on the patch `J-half` (`a = ½`), for every
`θ₀ ∈ [−164°, −19°]` the Borel transform `B` of `Φ` at `z = e^{2πi·½} = −1` continues to the
strip of width `1/σ` around the ray with the Nevanlinna–Sokal bound, `F(½; t) = 𝒮_{θ₀}[B](t)` on
`C_R(θ₀)`, and `iPe^{−πi/2}J(1/(2b)) = 𝒮_{θ₀}[B](t)` at real `0 < 2πx < R cos(θ₀ + 90°)`.
Scope: `F(½; ·) = n77_q10_Fp n77_q14_PJ (1/2)`; the remainder bound on `[149.5°, 161°]` uses the
one-bend left contour of Lemma P386 (2) (`n77_q14_rem_bentL`) with Q9's certified block
`n77_q9_Jh_L6_blk`; the `ψ₀*` identities and the Schwarz reflection are not covered here.
[formalises: v280 Theorem 316 (1, the J identity for ψ₁* on −164° to −19°)] -/
theorem n77_q14_thm316_one_Jh : n77_q10_T308F n77_q14_PJ n77_q13_Sh (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-164)) (n77_m9_deg (-19)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q14_T307FJh
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

end MockTheta.N77
