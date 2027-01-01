module

public import MockTheta.N62VHeight
import Mathlib.Tactic

/-!
# v22 Theorem 13 (b): the integrand on the tilted contour `C′` at complex `x` (condition (L2))

Notation of `N62GBound`: `x ≠ 0`, `b = √x`, `t = −2πix`, `y = w/(2πb)`,
`F(w) = n54_s_F x ((a−1)/b) w` the integrand of `I((a−1)/b)` in the variable `w = 2πby`,
`V = n51_gV a`, `T > 0` the tilt of `C′`.

* `n62_v_Psi_pi`: on the line `Im w = π`, `Ψ(y) = e^{−Λ(w)}` (one step of the shift relation
  `n29_T_succ`, as in `N51.n51_g_Psi_strip`), so the strip formula holds on `−π < Im w ≤ π`;
* `n62_v_F_strip`: `|F(w)| ≤ e^{63π}·|e^{V(w)/t}|` for `−π < Im w ≤ π` (Lemma B (i));
* `n62_v_F_up`: `|F(w)| ≤ 2e^{63π}·|e^{V(w)/t}|` for `π ≤ Im w ≤ 2π`, `Re w ≤ −(Im w − π)·T`,
  when `Im x ≤ T·Re x` (Lemma B (iii) in the form `N62.n62_g_Psi_up`; v22 §3, "Bound");
* `n62_v_bound`: (L2) on `C′`, `|F(γ(s))| ≤ 2e^{63π}·|e^{V(γ(s))/t}|`;
* `n62_v_near`: (L2) near the saddle, `|F(γ(s)) − e^{V(γ(s))/t}| ≤ C|t|·|e^{V(γ(s))/t}|`
  (Lemma B (ii)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N54 QSeries.Analytic

/-- On the line `Im w = π`: `Ψ(w/(2πb)) = e^{−Λ(w)}` (`Re x > 0`, `Re(1/x) > ½`). -/
lemma n62_v_Psi_pi {x : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) {w : ℂ}
    (h : w.im = π) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) = cexp (-fadInt x w (1 / 2)) := by
  have hb := n29_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  have hN : n29_N w = 0 + 1 := by
    rw [n29_N, h, Int.floor_eq_iff]
    have : π / (2 * π) = 1 / 2 := by field_simp
    rw [this]; norm_num
  rw [n29_Psi, hw', hN, n29_T_succ hx (by norm_num) (by norm_num) hcx (by
      rw [h]; simp only [Int.cast_zero, mul_zero, sub_zero, sub_self, abs_zero]
      exact mul_pos Real.pi_pos hx), n29_T]
  simp [n29_P]

/-- `e^{(−w²/2 − 2πi(a−1)w)/t}·e^{Li₂(−e^w)/t} = e^{V(w)/t}`. -/
lemma n62_v_expV (a : ℝ) (x w : ℂ) :
    cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x)) *
      cexp (Li2c (-cexp w) / (-2 * π * I * x)) = cexp (n51_gV a w / (-2 * π * I * x)) := by
  rw [← Complex.exp_add]; congr 1; simp only [n51_gV]; ring

/-- The strip formula on `−π < Im w ≤ π`. -/
lemma n62_v_F_strip_eq {x : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) (a : ℝ)
    {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    n54_s_F x (((a : ℂ) - 1) / z9_b x) w =
      cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x)) *
        cexp (-fadInt x w (1 / 2)) := by
  rw [n62_g_F_eq hx hcx _ h1]
  congr 1
  rcases h2.lt_or_eq with h2 | h2
  · exact n49_Psi_strip hx (abs_lt.2 ⟨h1, h2⟩)
  · exact n62_v_Psi_pi hx hcx h2

/-- **(L2) in the strip** `−π < Im w ≤ π`: `|F(w)| ≤ e^{63π}·|e^{V(w)/t}|`. -/
theorem n62_v_F_strip {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    (a : ℝ) {w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      Real.exp (63 * π) * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  rw [n62_v_F_strip_eq hxr hcx a h1 h2, ← n62_v_expV, norm_mul, norm_mul]
  have hB := n49_lemmaB_i_cone hx0 hx hcone (w := w) (abs_le.2 ⟨h1.le, h2⟩)
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x))‖ *
        (Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by gcongr
    _ = _ := by ring

/-- **(L2) above the strip** (v22 §3, "Bound"): for `π ≤ Im w ≤ 2π`, `Re w ≤ −(Im w − π)·T`
and `0 ≤ Im x ≤ T·Re x`: `|F(w)| ≤ 2e^{63π}·|e^{V(w)/t}|`. -/
theorem n62_v_F_up {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 ≤ x.im) {T : ℝ} (hT : 0 ≤ T) (hxT : x.im ≤ T * x.re) (a : ℝ) {w : ℂ}
    (h1 : π ≤ w.im) (h2 : w.im ≤ 2 * π) (hre : w.re ≤ -((w.im - π) * T)) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) w‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hwre : w.re ≤ 0 := by nlinarith
  have hc : ((w - π * I) / x).re ≤ 0 := by
    rw [div_re]
    simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
      mul_one, sub_zero, add_zero]
    rw [← add_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
    have h3 : 0 ≤ w.im - π := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hre hxr.le, mul_le_mul_of_nonneg_left hxT h3]
  obtain ⟨hP, hN0, hN⟩ := n62_g_Psi_up hx0 hx harg hxi hwre (by linarith) hc
  have h2N : (2 : ℝ) ^ (n29_N w).toNat ≤ 2 := by
    have hN1 : n29_N w ≤ 1 := by
      have : (n29_N w : ℝ) < 2 := by
        have : w.im / (2 * π) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      exact_mod_cast (show (n29_N w : ℝ) ≤ 1 by
        have h := Int.lt_iff_add_one_le.1 (show n29_N w < 2 by exact_mod_cast this)
        exact_mod_cast (by omega : n29_N w ≤ 1))
    have : (n29_N w).toNat ≤ 1 := by omega
    calc (2 : ℝ) ^ (n29_N w).toNat ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) this
      _ = 2 := by norm_num
  rw [n62_g_F_eq hxr hcx _ (by linarith), ← n62_v_expV, norm_mul, norm_mul]
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / (-2 * π * I * x))‖ *
        (Real.exp (63 * π) * 2 * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by
        gcongr
        refine hP.trans ?_
        gcongr
    _ = _ := by ring

/-- **(L2) on `C′`**: `|F(γ(s))| ≤ 2e^{63π}·|e^{V(γ(s))/t}|` for `0 ≤ arg x ≤ 60°`,
`|x| ≤ ¼`, `Im x ≤ T·Re x`, `T = n53_vc_T a`. -/
theorem n62_v_bound {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4)
    (harg0 : 0 ≤ arg x) (harg : arg x ≤ π / 3) (hxT : x.im ≤ n53_vc_T a * x.re) (s : ℝ) :
    ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s)‖ ≤
      2 * Real.exp (63 * π) * ‖cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have harg' : |arg x| ≤ π / 3 := by rw [abs_of_nonneg harg0]; exact harg
  have hcone := n49_cone_of_arg harg'
  have hxi : 0 ≤ x.im := Complex.arg_nonneg_iff.1 harg0
  have he0 := n53_vv_eta0_pos h0 h1
  have he1 := n53_vv_eta0_lt h0 h1
  have hT := (n53_vc_facts h0 h1).T0
  set r₀ := n46_r0 a
  set η₀ := n46_eta0 a
  set T := n53_vc_T a
  have hE : Real.exp (63 * π) ≤ 2 * Real.exp (63 * π) := by linarith [Real.exp_pos (63 * π)]
  have hN := norm_nonneg (cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x)))
  have hstrip : -π < (n62_v_ga a s).im → (n62_v_ga a s).im ≤ π →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s)‖ ≤
        2 * Real.exp (63 * π) * ‖cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ :=
    fun h1 h2 ↦ (n62_v_F_strip hx0 hx hcone a h1 h2).trans (by nlinarith)
  unfold n62_v_ga at hstrip ⊢
  rcases le_or_gt s (η₀ - 2 * π - 1) with c1 | c1
  · rw [(n62_v_gam_C1 c1).1]
    refine n62_v_F_up hx0 hx harg' hxi hT.le hxT a (by simp; linarith) (by simp) ?_
    simp; nlinarith
  rcases le_or_gt s (η₀ - π - 1) with c2 | c2
  · rw [(n62_v_gam_C2 c1 c2).1]
    refine n62_v_F_up hx0 hx harg' hxi hT.le hxT a (by simp; linarith) (by simp; linarith) ?_
    simp [T]
  rcases le_or_gt s (η₀ - π) with c3 | c3
  · rw [(n62_v_gam_C3 c2 c3).1] at hstrip ⊢
    exact hstrip (by simp; linarith) (by simp)
  rcases le_or_gt s η₀ with c4 | c4
  · rw [(n62_v_gam_C4 c3 c4).1] at hstrip ⊢
    exact hstrip (by simp; linarith) (by simp; linarith)
  · rw [(n62_v_gam_C5 c4).1] at hstrip ⊢
    exact hstrip (by simp; linarith) (by simp; linarith)

/-- **(L2) near the saddle** (Lemma B (ii)): with `ρ = min(η₀, π − η₀)/2`,
`|F(γ(s)) − e^{V(γ(s))/t}| ≤ C|t|·|e^{V(γ(s))/t}|` for `|s| ≤ ρ`. -/
theorem n62_v_near {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ C > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → ‖x‖ ≤ 2 * x.re → ∀ s : ℝ,
      |s| ≤ min (n46_eta0 a) (π - n46_eta0 a) / 2 →
      ‖n54_s_F x (((a : ℂ) - 1) / z9_b x) (n62_v_ga a s) -
          cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ ≤
        C * ‖(-2 * π * I * x : ℂ)‖ * ‖cexp (n51_gV a (n62_v_ga a s) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have he0 := n53_vv_eta0_pos h0 h1
  have he1 := n53_vv_eta0_lt h0 h1
  set η₀ := n46_eta0 a
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone (ε := (π - η₀) / 2) (by linarith)
  refine ⟨C, hC, fun x hx0 hx hcone s hs ↦ ?_⟩
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hm1 := min_le_left η₀ (π - η₀)
  have hm2 := min_le_right η₀ (π - η₀)
  have hs1 : |s| ≤ η₀ := by linarith [abs_nonneg s, min_le_left η₀ (π - η₀)]
  have hs2 : |s| < π - η₀ := by
    have : 0 < min η₀ (π - η₀) := lt_min he0 (by linarith)
    linarith
  unfold n62_v_ga
  rw [(n62_v_gam_near hs1 hs2).1]
  set w := (n46_r0 a : ℂ) + (η₀ : ℂ) * I - I * s
  have hwim : w.im = η₀ - s := by simp [w]
  rw [abs_le] at hs
  have hw1 : -π < w.im := by rw [hwim]; linarith
  have hw2 : w.im ≤ π := by rw [hwim]; linarith
  have hw3 : |w.im| ≤ π - (π - η₀) / 2 := by rw [hwim, abs_le]; constructor <;> linarith
  set t : ℂ := -2 * π * I * x
  rw [n62_v_F_strip_eq hxr hcx a hw1 hw2, ← n62_v_expV, ← mul_sub, norm_mul,
    norm_mul (cexp _)]
  have := hB x hx0 hx hcone w hw3
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * ((a : ℂ) - 1) * w) / t)‖ *
        (C * ‖t‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by gcongr
    _ = _ := by ring

end MockTheta.N62
