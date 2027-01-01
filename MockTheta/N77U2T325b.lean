module

public import MockTheta.N77P9C6
public import MockTheta.N62URay
import Mathlib.Tactic

/-!
# v282 Theorem 325 (2): positive volume-driven growth on `[10°, 17°]`

`a ↦ r_g(a, ε)` is concave on `(0, 1)` (its derivative `2π(r₀ cos ε + η₀ sin ε)` decreases),
so on `[½, 1)` it is at least the smaller of `r_g(½, ε) = v₃ cos ε − (π²/3) sin ε` and the
limit `(π²/60) sin ε` at `1⁻` (`n77_u2_theorem325_2`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N46 MockTheta.N53 MockTheta.N62 MockTheta.V189

/-- `r_g(·, ε)` is concave on `(0, 1)` for `0 < ε < 90°`. -/
lemma n77_u2_rg_concave {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    ConcaveOn ℝ (Ioo 0 1) fun a ↦ n77_p9_rg a ε := by
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hd : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun a ↦ n77_p9_rg a ε)
      (Real.cos ε * (2 * π * n46_r0 a) + Real.sin ε * (2 * π * n46_eta0 a)) a := by
    intro a ha
    have h1 := (n53_vv_hasDerivAt_Vol ha.1 ha.2).const_mul (Real.cos ε)
    have h2 := ((n53_vv_hasDerivAt_reV ha.1 ha.2).add_const (π ^ 2 / 12)).const_mul
      (Real.sin ε)
    exact h1.add h2
  have hio : interior (Ioo (0 : ℝ) 1) = Ioo 0 1 := interior_Ioo
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun a ha ↦ (hd a ha).continuousAt.continuousWithinAt
  · rw [hio]; exact fun a ha ↦ (hd a ha).differentiableAt.differentiableWithinAt
  · rw [hio]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    have h1 := n46_lemmaP342_1b.2.2.1.antitoneOn ha hb hab
    have h2 := n46_lemmaP342_1b.2.2.2.1.antitoneOn ha hb hab
    have hpi := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hs.le]

lemma n77_u2_rg_lim1 (ε : ℝ) :
    Tendsto (fun a ↦ n77_p9_rg a ε) (𝓝[<] 1) (𝓝 (Real.sin ε * (π ^ 2 / 60))) := by
  have h := (n53_vv_tendsto_Vol_one.const_mul (Real.cos ε)).add
    (n77_p9_Rg_lim1.const_mul (Real.sin ε))
  rw [mul_zero, zero_add] at h
  exact h

lemma n77_u2_rg_half (ε : ℝ) :
    n77_p9_rg (1 / 2) ε = Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε := by
  rw [n77_p9_rg, n53_vv_Vol_half, n77_p9_Rg_half]; ring

/-- `r_g(a, ε) ≥ min(r_g(½, ε), (π²/60) sin ε)` for `½ ≤ a < 1`, `0 < ε < 90°`. -/
lemma n77_u2_rg_ge_min {a ε : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a < 1) (hε0 : 0 < ε)
    (hε1 : ε < π / 2) :
    min (n77_p9_rg (1 / 2) ε) (Real.sin ε * (π ^ 2 / 60)) ≤ n77_p9_rg a ε := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0
  · exact min_le_left _ _
  have hconc := n77_u2_rg_concave hε0 hε1
  set m := min (n77_p9_rg (1 / 2) ε) (Real.sin ε * (π ^ 2 / 60))
  -- for `b ∈ (a, 1)`: `r_g(a) ≥ λ r_g(½) + (1 − λ) r_g(b)`, `λ = (b − a)/(b − ½)`
  have hkey : ∀ b ∈ Ioo a 1, (b - a) / (b - 1 / 2) * n77_p9_rg (1 / 2) ε +
      (a - 1 / 2) / (b - 1 / 2) * n77_p9_rg b ε ≤ n77_p9_rg a ε := by
    intro b hb
    have hb2 : 0 < b - 1 / 2 := by linarith [hb.1]
    have h := hconc.2 (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
      (show b ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hb.1], hb.2⟩)
      (div_nonneg (by linarith [hb.1]) hb2.le) (div_nonneg (by linarith) hb2.le)
      (show (b - a) / (b - 1 / 2) + (a - 1 / 2) / (b - 1 / 2) = 1 by
        rw [← add_div, div_eq_one_iff_eq hb2.ne']; ring)
    have e : (b - a) / (b - 1 / 2) * (1 / 2 : ℝ) + (a - 1 / 2) / (b - 1 / 2) * b = a := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hb2.ne']; ring
    simp only [smul_eq_mul] at h
    rwa [e] at h
  have hlim : Tendsto (fun b ↦ (b - a) / (b - 1 / 2) * n77_p9_rg (1 / 2) ε +
      (a - 1 / 2) / (b - 1 / 2) * n77_p9_rg b ε) (𝓝[<] 1)
      (𝓝 ((1 - a) / (1 - 1 / 2) * n77_p9_rg (1 / 2) ε +
        (a - 1 / 2) / (1 - 1 / 2) * (Real.sin ε * (π ^ 2 / 60)))) := by
    have hid : Tendsto (fun b : ℝ ↦ b) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine ((((hid.sub_const a).div (hid.sub_const (1 / 2)) (by norm_num)).mul_const _).add
      (((tendsto_const_nhds).div (hid.sub_const (1 / 2)) (by norm_num)).mul
        (n77_u2_rg_lim1 ε)))
  have hge : (1 - a) / (1 - 1 / 2) * n77_p9_rg (1 / 2) ε +
      (a - 1 / 2) / (1 - 1 / 2) * (Real.sin ε * (π ^ 2 / 60)) ≤ n77_p9_rg a ε := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ha1] with b hb using hkey b hb
  have h1 : m ≤ n77_p9_rg (1 / 2) ε := min_le_left _ _
  have h2 : m ≤ Real.sin ε * (π ^ 2 / 60) := min_le_right _ _
  have : m = (1 - a) / (1 - 1 / 2) * m + (a - 1 / 2) / (1 - 1 / 2) * m := by field_simp; ring
  rw [this]
  refine le_trans ?_ hge
  gcongr

/-- `v₃ cos ε − (π²/3) sin ε > 0` for `0 ≤ ε ≤ 17°`. -/
lemma n77_u2_lam_pos {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 17 * π / 180) :
    0 < Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hCl := n62_u_Cl_ge
  set x := 17 * π / 180 with hx
  have hx0 : 0.2967058 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ 0.2967061 := by rw [hx]; linarith
  have hcos : Real.cos x ≤ Real.cos ε :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have hsin : Real.sin ε ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have hsb := Real.sin_bound (x := x) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [abs_of_pos (show 0 < x by linarith)] at hsb
  have hs := (abs_le.1 hsb).2
  have hx2 : x ^ 2 ≤ 0.0880345 := by nlinarith
  have hx3 : 0.02612 ≤ x ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx0 3]
  have hx5 : x ^ 5 ≤ 0.0023 := by nlinarith [pow_le_pow_left₀ (by linarith) hx1 5]
  have hsx : Real.sin x ≤ 0.29278 := by linarith
  have hcx : 0.95598 ≤ Real.cos x := by linarith
  have hp2 : π ^ 2 / 3 ≤ 3.28987 := by nlinarith
  have hs0 : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc0 : 0 ≤ Real.cos ε := by linarith
  nlinarith [mul_le_mul hCl (hcx.trans hcos) (by norm_num) (by linarith),
    mul_le_mul hp2 (hsin.trans hsx) hs0 (by norm_num)]

/-- **v282 Theorem 325 (2).** For `½ ≤ a < 1` and `10° ≤ ε ≤ 17°`,
`r_g(a, ε) ≥ min(v₃ cos ε − (π²/3) sin ε, (π²/60) sin ε) > 0`; for `0 < a ≤ ½` and the same
`ε`, `r_g(1 − a, ε) > 0` (the exponent on the ray `arg x = 180° − ε`, Theorem 325 (1)).

Scope: `r_g = n77_p9_rg`, `v₃ = Cl2 (π/3)`; the value at `a = 1` enters as the one-sided limit.
[formalises: v282 Theorem 325 (2)] -/
theorem n77_u2_theorem325_2 :
    (∀ a ε : ℝ, 1 / 2 ≤ a → a < 1 → π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε) ≤
        n77_p9_rg a ε ∧
      0 < min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε)) ∧
    (∀ a ε : ℝ, 0 < a → a ≤ 1 / 2 → π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      0 < n77_p9_rg (1 - a) ε) := by
  have hpi := Real.pi_pos
  have main : ∀ a ε : ℝ, 1 / 2 ≤ a → a < 1 → π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε) ≤
        n77_p9_rg a ε ∧
      0 < min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε) := by
    intro a ε ha0 ha1 hε0 hε1
    have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
    have hε1' : ε < π / 2 := by linarith
    have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0' (by linarith)
    have h := n77_u2_rg_ge_min ha0 ha1 hε0' hε1'
    rw [n77_u2_rg_half, mul_comm (Real.sin ε)] at h
    exact ⟨h, lt_min (n77_u2_lam_pos hε0'.le hε1) (by positivity)⟩
  refine ⟨main, fun a ε ha0 ha1 hε0 hε1 ↦ ?_⟩
  obtain ⟨h1, h2⟩ := main (1 - a) ε (by linarith) (by linarith) hε0 hε1
  linarith

end MockTheta.N77
