module

public import MockTheta.N76QLift
public import MockTheta.N76QRayC
public import MockTheta.N76OP297
import Mathlib.Tactic

/-!
# v229 Lemma P296; Lemma P297, Theorem 239 and Corollary 94 unconditional

* `n76_q_P296`: Lemma P296 (a), (b), (c) of v229, from `N76QLift` ((a)), `N76QPts` ((b)) and
  `N76QRayC` ((c)), with the reduction to the two directions `φ = ψ₀`, `π/2` (`n76_q_dir_comb`);
* `n76_q_P296h`: the predicate `n76_o_P296h` of `N76OSetup`;
* `n76_q_P297`, `n76_q_T239`, `n76_q_C94`: Lemma P297, Theorem 239 and Corollary 94 of v229
  without hypotheses (`n76_o_P297`, `n76_o_T239`, `n76_o_C94` with `n76_q_P296h`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 MockTheta.N48
  QSeries.Ball QSeries.Ball.CBall

/-! ### The reduction to two directions -/

lemma n76_q_re_em (x : ℝ) (X : ℂ) :
    (cexp (-((x : ℂ) * I)) * X).re = Real.cos x * X.re + Real.sin x * X.im := by
  rw [← neg_mul, ← ofReal_neg, mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- For `ψ₀ ≤ φ ≤ π/2`, `Re(e^{−iφ}X)` is a combination of `Re(e^{−iψ₀}X)` and `Re(e^{−iπ/2}X)`
with non-negative coefficients of sum `≥ 1` (as in Lemma P293 of v228). -/
lemma n76_q_dir_comb {φ : ℝ} (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) (X : ℂ) {m : ℝ}
    (hm : 0 ≤ m) (ha : m ≤ (cexp (-((n76_nl_psi : ℂ) * I)) * X).re)
    (hb : m ≤ (cexp (-(((π / 2 : ℝ) : ℂ) * I)) * X).re) :
    m ≤ (cexp (-((φ : ℂ) * I)) * X).re := by
  have hp0 := n76_nl_psi_pos
  have hp1 := n76_nl_psi_lt
  have hpi := Real.pi_pos
  set ψ := n76_nl_psi
  rw [n76_q_re_em] at ha hb ⊢
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hb
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set A := Real.cos φ / Real.cos ψ
  set B := Real.sin (φ - ψ) / Real.cos ψ
  have hA : 0 ≤ A := div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩) hc.le
  have hB : 0 ≤ B := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)) hc.le
  have hAB : 1 ≤ A + B := by
    rw [← add_div, le_div_iff₀ hc, one_mul]
    have e1 : Real.sin (φ - ψ) = Real.cos (π / 2 + ψ - φ) := by
      rw [← Real.cos_pi_div_two_sub]; congr 1; ring
    have e2 := Real.cos_add_cos (x := φ) (y := π / 2 + ψ - φ)
    have e3 := Real.cos_add_cos (x := ψ) (y := π / 2)
    rw [Real.cos_pi_div_two, add_zero] at e3
    rw [e1, e2, e3]
    have hc7 : 0 < Real.cos ((ψ + π / 2) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e4 : |(ψ - π / 2) / 2| = (π / 2 - ψ) / 2 := by
      rw [abs_of_neg (by linarith)]; ring
    have h5 : |(φ - (π / 2 + ψ - φ)) / 2| ≤ (π / 2 - ψ) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hmono : Real.cos ((ψ - π / 2) / 2) ≤ Real.cos ((φ - (π / 2 + ψ - φ)) / 2) := by
      rw [← Real.cos_abs ((ψ - π / 2) / 2), ← Real.cos_abs ((φ - (π / 2 + ψ - φ)) / 2), e4]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h5
    rw [show (φ + (π / 2 + ψ - φ)) / 2 = (ψ + π / 2) / 2 by ring]
    nlinarith
  have hdec : Real.cos φ * X.re + Real.sin φ * X.im =
      A * (Real.cos ψ * X.re + Real.sin ψ * X.im) + B * (0 * X.re + 1 * X.im) := by
    simp only [A, B]
    rw [Real.sin_sub]
    field_simp
    ring
  rw [hdec]
  have t1 := mul_le_mul_of_nonneg_left ha hA
  have t2 := mul_le_mul_of_nonneg_left hb hB
  nlinarith

/-! ### The rays -/

lemma n76_q_sin_pos : 0.92 ≤ Real.sin n76_nl_psi := by linarith [n76_q_cs_bounds.2.2.1]

lemma n76_q_rayP_dir {e : ℂ} {eB : CBall} (he : Mem e eB) (hen : ‖e‖ = 1)
    (hc : 0.36 ≤ (e * n76_nl_om ^ 2).re)
    (h1 : n76_q_rayFirst eB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR 262144
      10056085952966830080 56 = true)
    (h2 : n76_q_chain (n76_q_rayBox eB n76_q_PpB n76_q_omB n76_q_om2B n76_q_DR) 262144
      n76_q_LP = true)
    (h3 : n76_q_rayTwo eB n76_q_PpB n76_q_omB n76_q_DR 122201236467598704 8 = true)
    (r : ℝ) (hr : 0 ≤ r) :
    0.01 * r ≤ (e * (n76_o_fc (n76_o_Pp + r * n76_nl_om) - n76_o_v0)).re := by
  have hs := n76_q_sin_pos
  have hP := n76_q_Pp_im
  have him : ∀ x : ℝ, 0 ≤ x → (n76_o_Pp + x * n76_nl_om).im ≠ 0 := fun x hx ↦ by
    clear h1 h2 h3; rw [n76_q_imP]; nlinarith
  have htail : ∀ x : ℝ, 5 ≤ x → 4 ≤ |(n76_o_Pp + x * n76_nl_om + π / 2).im| := fun x hx ↦ by
    clear h1 h2 h3
    rw [show (n76_o_Pp + x * n76_nl_om + π / 2).im = (n76_o_Pp + x * n76_nl_om).im by simp,
      n76_q_imP, abs_of_pos (by nlinarith)]
    nlinarith
  have hL : n76_q_LP ≠ [] := by simp [n76_q_LP]
  exact n76_q_ray_all he n76_q_mem_Pp n76_q_mem_om n76_q_mem_om2 him n76_o_fc_Pp hen
    n76_q_om_norm hc htail h1 hL h2 n76_q_lastP h3 r hr

lemma n76_q_rayM_dir {e : ℂ} {eB : CBall} (he : Mem e eB) (hen : ‖e‖ = 1)
    (hc : 0.36 ≤ (e * n76_nl_om ^ 2).re) {b0 ρ0 : ℤ} {N0 : ℕ} {L : List (ℤ × ℤ × ℕ)}
    (hL : L ≠ []) (hl : n76_q_last b0 L = 6 * n76_q_DR)
    (h1 : n76_q_rayFirst eB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR b0 ρ0 N0 = true)
    (h2 : n76_q_chain (n76_q_rayBox eB n76_q_PmB (neg n76_q_omB) n76_q_om2B n76_q_DR) b0
      L = true)
    (h3 : n76_q_rayTwo eB n76_q_PmB (neg n76_q_omB) n76_q_DR 150252474279979712 8 = true)
    (r : ℝ) (hr : 0 ≤ r) :
    0.01 * r ≤ (e * (n76_o_fc (n76_o_Pm - r * n76_nl_om) - n76_o_v0)).re := by
  have hs := n76_q_sin_pos
  have hP := n76_q_Pm_im
  have hc' : 0.36 ≤ (e * (-n76_nl_om) ^ 2).re := by rwa [neg_sq]
  have hn : ‖-n76_nl_om‖ = 1 := by rw [norm_neg, n76_q_om_norm]
  have him : ∀ x : ℝ, 0 ≤ x → (n76_o_Pm + x * -n76_nl_om).im ≠ 0 := fun x hx ↦ by
    clear h1 h2 h3; rw [n76_q_imM]; nlinarith
  have htail : ∀ x : ℝ, 5 ≤ x → 4 ≤ |(n76_o_Pm + x * -n76_nl_om + π / 2).im| := fun x hx ↦ by
    clear h1 h2 h3
    rw [show (n76_o_Pm + x * -n76_nl_om + π / 2).im = (n76_o_Pm + x * -n76_nl_om).im by simp,
      n76_q_imM, abs_of_neg (by nlinarith)]
    nlinarith
  have := n76_q_ray_all he n76_q_mem_Pm (mem_neg n76_q_mem_om) n76_q_mem_om2m him n76_o_fc_Pm
    hen hn hc' htail h1 hL h2 hl h3 r hr
  simpa [n76_q_g, n76_q_F, sub_eq_add_neg] using this

/-- **Lemma P296 (c)**: `Re[e^{−iφ}(f(u) − v₀)] ≥ 0.01r` on `Γ_±` for `ψ₀ ≤ φ ≤ π/2`. -/
theorem n76_q_P296c (r : ℝ) (hr : 0 ≤ r) (φ : ℝ) (hφ : φ ∈ Icc n76_nl_psi (π / 2)) :
    0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pp + r * n76_nl_om) - n76_o_v0)).re ∧
    0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pm - r * n76_nl_om) - n76_o_v0)).re := by
  have hm : 0 ≤ 0.01 * r := by positivity
  obtain ⟨a1, a2, a3⟩ := n76_q_certPa
  obtain ⟨b1, b2, b3⟩ := n76_q_certPb
  obtain ⟨c1, c2, c3⟩ := n76_q_certMa
  obtain ⟨d1, d2, d3⟩ := n76_q_certMb
  have hcb : 0.36 ≤ (cexp (-(((π / 2 : ℝ) : ℂ) * I)) * n76_nl_om ^ 2).re := n76_q_c_b
  constructor
  · exact n76_q_dir_comb hφ.1 hφ.2 _ hm
      (n76_q_rayP_dir n76_q_mem_omc n76_q_emn n76_q_c_a a1 a2 a3 r hr)
      (n76_q_rayP_dir n76_q_mem_emb n76_q_emn hcb b1 b2 b3 r hr)
  · exact n76_q_dir_comb hφ.1 hφ.2 _ hm
      (n76_q_rayM_dir n76_q_mem_omc n76_q_emn n76_q_c_a (by simp [n76_q_LMa]) n76_q_lastMa
        c1 c2 c3 r hr)
      (n76_q_rayM_dir n76_q_mem_emb n76_q_emn hcb (by simp [n76_q_LMb]) n76_q_lastMb
        d1 d2 d3 r hr)

/-! ### (a) and (b) -/

/-- **Lemma P296 (a)**: the lifts lie in `G′`, at the distance `≥ ℓ₀ = 0.004` from `e^{iψ₀}ℝ`
(even `≥ 3/64`) and `≥ 0.17` from `2π + e^{iψ₀}ℝ` (even `≥ 3`), so the line condition with
`ℓ₀` holds; `Im u` has the sign of `y` for `y ≠ 0`. -/
theorem n76_q_P296a {y : ℝ} (hy : y ∈ Icc (-n76_o_r0) n76_o_r0) :
    n76_o_lift y ∈ n75_c2_G ∧ 0.004 ≤ n76_o_d (n76_o_lift y + π / 2) ∧
    0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_lift y + π / 2) ∧
    n48_fLine 0.004 n76_nl_psi (n76_o_lift y + π / 2) ∧
    (y ≠ 0 → 0 < (n76_o_lift y).im / y) := by
  have hy' : |y| ≤ n76_o_r0 := abs_le.2 hy
  have hG := (n76_q_lift_E hy').1
  have h1 := n76_q_lift_d hy'
  have h2 := n76_q_d_le hG
  refine ⟨hG, by linarith, by linarith, ?_, fun h0 ↦ n76_q_lift_im hy' h0⟩
  exact n76_o_line (by linarith [n76_q_sin_pos]) (by norm_num) (by unfold n76_o_d at h1; linarith)
    (by unfold n76_o_d at h2; linarith)

lemma n76_q_sq_bounds : 0.371390676 ≤ Real.cos n76_nl_psi ∧ Real.cos n76_nl_psi ≤ 0.371390677 ∧
    0.928476690 ≤ Real.sin n76_nl_psi ∧ Real.sin n76_nl_psi ≤ 0.928476691 := by
  rw [n76_q_cos_psi, n76_q_sin_psi]
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩,
    Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

/-- **Lemma P296 (b)**: `P̂_±` to `3·10⁻¹⁰`; the rays `Γ_±` (parallel to `e^{iψ₀}`) at the
distances `1.6528`, `0.2027` (to `5·10⁻⁵`) from `e^{iψ₀}ℝ` and more than `4` from
`2π + e^{iψ₀}ℝ`. -/
theorem n76_q_P296b :
    ‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 3e-10 ∧
    ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 3e-10 ∧
    (∀ r : ℝ, |n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2) - 1.6528| ≤ 5e-5 ∧
      4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2)) ∧
    (∀ r : ℝ, |n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2) - 0.2027| ≤ 5e-5 ∧
      4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2)) := by
  obtain ⟨a1, a2, a3, a4⟩ := n76_q_P_bounds
  obtain ⟨c1, c2, s1, s2⟩ := n76_q_sq_bounds
  have hpi := Real.pi_gt_d20
  have hpi' := Real.pi_lt_d20
  rw [abs_le] at a1 a2 a3 a4
  norm_num at a1 a2 a3 a4
  refine ⟨n76_q_Pp_val, n76_q_Pm_val, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [show n76_o_Pp + r * n76_nl_om + π / 2 = n76_o_Pp + π / 2 + r * n76_nl_om by ring,
      n76_o_d_add_om]
    simp only [n76_o_d, add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
    rw [abs_le]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩
  · rw [show n76_o_Pm - r * n76_nl_om + π / 2 = n76_o_Pm + π / 2 + (-r : ℝ) * n76_nl_om by
      push_cast; ring, n76_o_d_add_om]
    simp only [n76_o_d, add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
    rw [abs_le]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-! ### The combining theorems -/

/-- The predicate `n76_o_P296h` (the parts of Lemma P296 used in the proof of Lemma P297). -/
theorem n76_q_P296h : n76_o_P296h :=
  ⟨fun y hy ↦ ⟨(n76_q_P296a hy).2.1, (n76_q_P296a hy).2.2.1⟩,
    ⟨n76_q_P296b.1.trans (by norm_num), n76_q_P296b.2.1.trans (by norm_num)⟩,
    fun r hr φ hφ ↦ n76_q_P296c r hr φ hφ⟩

/-- **Lemma P296** of v229: (a) the lifts `u(yε)`, `|y| ≤ r₀`, lie in `G′` at the distance
`≥ 0.004` from `e^{iψ₀}ℝ` and `≥ 0.17` from `2π + e^{iψ₀}ℝ`, with `Im u` of the sign of `y`;
(b) `P̂_±` and the distances of `Γ_±`; (c) the ray inequality for `ψ₀ ≤ φ ≤ π/2`.

Scope: (b) gives `P̂_±` to `3·10⁻¹⁰`, not to 12 digits (the ball of `V` used for `iV/2`,
`n71_c_A1B`, has the radius `5·10⁻¹²`); `P_±` are identified as the solutions of `f = v₀` in
discs of the radius `1.2·10⁻¹⁰` (`N76QPts`). (a) is proved without statement (K) of v225: on
the segment `d(û) = 3/64` of `G′`, `e^{−iψ₀}f ∉ [0, 0.39]` (`N76QLift`). `G′ = n75_c2_G`
replaces `G″`; the lifts' points meet the real axis only at `x₀` (`Im u/y > 0` for `y ≠ 0`).

[formalises: v229 Lemma P296 (with P̂± to 3·10⁻¹⁰ instead of 12 digits)] -/
theorem n76_q_P296 :
    (∀ y ∈ Icc (-n76_o_r0) n76_o_r0, n76_o_lift y ∈ n75_c2_G ∧
      0.004 ≤ n76_o_d (n76_o_lift y + π / 2) ∧
      0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_lift y + π / 2) ∧
      n48_fLine 0.004 n76_nl_psi (n76_o_lift y + π / 2) ∧
      (y ≠ 0 → 0 < (n76_o_lift y).im / y)) ∧
    (‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 3e-10 ∧
      ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 3e-10 ∧
      (∀ r : ℝ, |n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2) - 1.6528| ≤ 5e-5 ∧
        4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pp + r * n76_nl_om + π / 2)) ∧
      (∀ r : ℝ, |n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2) - 0.2027| ≤ 5e-5 ∧
        4 < 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_Pm - r * n76_nl_om + π / 2))) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ φ ∈ Icc n76_nl_psi (π / 2),
      0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pp + r * n76_nl_om) - n76_o_v0)).re ∧
      0.01 * r ≤ (cexp (-(φ * I)) * (n76_o_fc (n76_o_Pm - r * n76_nl_om) - n76_o_v0)).re) :=
  ⟨fun _ hy ↦ n76_q_P296a hy, n76_q_P296b, fun r hr φ hφ ↦ n76_q_P296c r hr φ hφ⟩

/-- **Lemma P297** of v229: for `τ ∈ 𝒰₀`,
`K₊ + i·K₋ = c₀e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + ε]`, `|ε| ≤ C|τ|e^{−γ₀𝗄}`.

Scope: `n76_nl_P297` (`τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`); `n76_o_P297` with
Lemma P296 (`n76_q_P296h`).

[formalises: v229 Lemma P297] -/
theorem n76_q_P297 : n76_nl_P297 := n76_o_P297 n76_q_P296h

/-- **Theorem 239** of v229: (a), (b) and (c).

Scope: `n76_T239` with Lemma P297 discharged by `n76_q_P297`.

[formalises: v229 Theorem 239] -/
theorem n76_q_T239 : type_of% (n76_T239 n76_q_P297) := n76_T239 n76_q_P297

/-- **Corollary 94** of v229: (a), (b) and (c).

Scope: `n76_C94` with Lemma P297 discharged by `n76_q_P297`.

[formalises: v229 Corollary 94] -/
theorem n76_q_C94 : type_of% (n76_C94 n76_q_P297) := n76_C94 n76_q_P297

end MockTheta.N76
