module

public import MockTheta.N53VLi2
public import MockTheta.N53V280A
public import MockTheta.N51GrowDefs
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# Uniform Taylor bounds at the growing saddle, and the root of the main term

Notation of v267: `V = n51_gV a`, `V′ = n53_vc_Vp a`, `V″ = n53_vc_V2`.

* `n76_h_slit`: `1 + e^w` lies in the slit plane for `|Im w| < π`;
* `n76_h_one_add_exp`: `|1 + e^w| ≥ sin ρ` for `|Im w| ≤ π − ρ` (`0 < ρ ≤ π/2`);
* `n76_h_taylor`: **uniform cubic Taylor bound** at a critical point `w₀` of `V` with
  `|w₀| ≤ B`, `|Im w₀| ≤ π − 2ρ`, `0 ≤ a ≤ 1`: `V(w₀ + u) = V(w₀) + ½V″(w₀)u² + A₃u³ + O(|u|⁴)` for
  `|u| ≤ ρ/2`, with `|V″(w₀)|`, `|A₃|` and the constant depending only on `ρ`, `B`;
* `n76_h_root`: the Laplace root `(−d)·(2πt/(−V″d²))^{1/2}` along a direction `d` of the second
  quadrant equals `−i·(2πt/V″)^{1/2}` (the root of v22 Theorem 13), `V″ = −(1 + 2W)/(1 + W)`,
  `Im W ≥ 0`, `t = −2πix`, `Im x > 0`, `Re x > 0`, whenever `Re(2πt/(−V″d²)) > 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N51 MockTheta.N53

lemma n76_h_gV_eq (a : ℝ) : n51_gV a = n53_V a := by
  funext w; simp only [n51_gV, n53_V, n53_Va]; push_cast; ring

lemma n76_h_slit {w : ℂ} (hw : |w.im| < π) : 1 + cexp w ∈ slitPlane := by
  rcases eq_or_ne (Real.sin w.im) 0 with h | h
  · have h0 : w.im = 0 := by
      rw [abs_lt] at hw
      exact (Real.sin_eq_zero_iff_of_lt_of_lt hw.1 hw.2).1 h
    left
    simp [Complex.exp_re, h0, Real.exp_pos]
    positivity
  · right
    simp [Complex.exp_im, h, (Real.exp_pos _).ne']

/-- `|1 + e^w| ≥ sin ρ` for `|Im w| ≤ π − ρ`, `0 < ρ ≤ π/2`. -/
lemma n76_h_one_add_exp {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ π / 2) {w : ℂ}
    (hw : |w.im| ≤ π - ρ) : Real.sin ρ ≤ ‖1 + cexp w‖ := by
  have hpi := Real.pi_pos
  have hs0 : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ (by linarith)
  have hs1 : Real.sin ρ ≤ 1 := Real.sin_le_one ρ
  set y := Real.exp w.re
  set c := Real.cos w.im
  set s := Real.sin w.im
  have hy : 0 < y := Real.exp_pos _
  have hcs : c ^ 2 + s ^ 2 = 1 := by simp only [c, s]; rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hn2 : ‖1 + cexp w‖ ^ 2 = (1 + y * c) ^ 2 + (y * s) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_re, Complex.exp_im, y, c, s]; ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [hn2]
  rcases le_or_gt 0 c with hc | hc
  · have : 1 ≤ (1 + y * c) ^ 2 := by nlinarith [mul_nonneg hy.le hc]
    nlinarith [sq_nonneg (y * s)]
  · -- `(1 + yc)² + y²s² − s² = (y + c)²`
    have hkey : (1 + y * c) ^ 2 + (y * s) ^ 2 - s ^ 2 = (y + c) ^ 2 := by
      linear_combination (y ^ 2 - 1) * hcs
    have hsabs : Real.sin ρ ≤ |s| := by
      have hv : π / 2 < |w.im| := by
        by_contra h
        push Not at h
        have := Real.cos_nonneg_of_mem_Icc (x := w.im) ⟨by linarith [neg_abs_le w.im],
          by linarith [le_abs_self w.im]⟩
        simp only [c] at hc; linarith
      have e : |s| = Real.sin (π - |w.im|) := by
        rw [Real.sin_pi_sub]
        rcases le_total 0 w.im with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
            linarith [le_abs_self w.im]))]
        · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -w.im) (by linarith)
              (by linarith [neg_abs_le w.im, abs_of_nonpos h])
            rw [Real.sin_neg] at this; linarith)]
      rw [e]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have : Real.sin ρ ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ hs0.le hsabs 2
    nlinarith [sq_nonneg (y + c)]

/-- `|log z| ≤ |log |z|| + π`. -/
lemma n76_h_norm_log (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  gcongr
  exact abs_le.2 ⟨by linarith [Complex.neg_pi_lt_arg z], Complex.arg_le_pi z⟩

set_option maxHeartbeats 800000 in
-- one long Cauchy estimate
/-- **Uniform cubic Taylor bound** at a critical point of `V`. -/
theorem n76_h_taylor {ρ B : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ π / 2) (hB : 0 ≤ B) :
    ∃ C₄ Φ3 A : ℝ, 0 ≤ C₄ ∧ 0 ≤ Φ3 ∧ 0 < A ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ w₀ : ℂ, ‖w₀‖ ≤ B →
      |w₀.im| ≤ π - 2 * ρ → n53_vc_Vp a w₀ = 0 →
      ‖n53_vc_V2 w₀‖ ≤ A ∧ ∃ A3 : ℂ, ‖A3‖ ≤ Φ3 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ / 2 →
        ‖n51_gV a (w₀ + u) - n51_gV a w₀ - n53_vc_V2 w₀ / 2 * u ^ 2 - A3 * u ^ 3‖ ≤
          C₄ * ‖u‖ ^ 4 := by
  have hpi := Real.pi_pos
  have hs0 : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ (by linarith)
  set B₁ : ℝ := (B + ρ) + 2 * π + (-Real.log (Real.sin ρ) + Real.log (1 + Real.exp (B + ρ))) +
    π with hB₁
  set Bs : ℝ := B₁ * ρ with hBs
  have hlogs : 0 ≤ -Real.log (Real.sin ρ) := by
    have := Real.log_nonpos hs0.le (Real.sin_le_one ρ); linarith
  have hlog1 : 0 ≤ Real.log (1 + Real.exp (B + ρ)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (B + ρ)])
  have hB₁0 : 0 ≤ B₁ := by simp only [B₁]; positivity
  refine ⟨2 * Bs / ρ ^ 4, 3 * Bs / ρ ^ 3, 1 + Real.exp B / Real.sin ρ, by positivity,
    by positivity, by positivity, fun a ha0 ha1 w₀ hw₀ hwim hcrit ↦ ?_⟩
  -- facts on the closed ball of radius `ρ`
  have hball : ∀ w : ℂ, ‖w - w₀‖ ≤ ρ → |w.im| ≤ π - ρ ∧ ‖w‖ ≤ B + ρ := by
    intro w hw
    constructor
    · have h1 := abs_im_le_norm (w - w₀)
      rw [sub_im] at h1
      have := abs_sub_abs_le_abs_sub w.im w₀.im
      linarith
    · have := norm_le_insert' w w₀
      linarith [norm_sub_rev w w₀]
  have hVd : ∀ w : ℂ, ‖w - w₀‖ ≤ ρ → HasDerivAt (n53_V a) (n53_vc_Vp a w) w := by
    intro w hw
    have hs := n76_h_slit (w := w) (by linarith [(hball w hw).1])
    exact n53_vl_hasDerivAt_V a hs
  have hVp : ∀ w : ℂ, ‖w - w₀‖ ≤ ρ → ‖n53_vc_Vp a w‖ ≤ B₁ := by
    intro w hw
    obtain ⟨h1, h2⟩ := hball w hw
    have hlo := n76_h_one_add_exp hρ hρ2 h1
    have hhi : ‖1 + cexp w‖ ≤ 1 + Real.exp (B + ρ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, Complex.norm_exp]
      gcongr
      exact (re_le_norm w).trans h2
    have hlog : |Real.log ‖1 + cexp w‖| ≤
        -Real.log (Real.sin ρ) + Real.log (1 + Real.exp (B + ρ)) := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log hs0 hlo; linarith
      · have := Real.log_le_log (hs0.trans_le hlo) hhi; linarith
    unfold n53_vc_Vp
    calc ‖-w - 2 * π * I * (a - 1) - Complex.log (1 + cexp w)‖
        ≤ ‖w‖ + ‖2 * π * I * ((a : ℂ) - 1)‖ + ‖Complex.log (1 + cexp w)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ (B + ρ) + 2 * π + (|Real.log ‖1 + cexp w‖| + π) := by
          gcongr
          · rw [show (2 : ℂ) * π * I * ((a : ℂ) - 1) = ((2 * π * (a - 1) : ℝ) : ℂ) * I by
              push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]
            nlinarith
          · exact n76_h_norm_log _
      _ ≤ B₁ := by simp only [B₁]; linarith
  -- the function `f(u) = V(w₀ + u) − V(w₀)` on the disc of radius `ρ`
  set f : ℂ → ℂ := fun u ↦ n53_V a (w₀ + u) - n53_V a w₀ with hf
  have hfd : ∀ u : ℂ, ‖u‖ ≤ ρ → HasDerivAt f (n53_vc_Vp a (w₀ + u)) u := fun u hu ↦ by
    have h := hVd (w₀ + u) (by simpa using hu)
    simpa [f] using (HasDerivAt.comp_const_add w₀ u h).sub_const (n53_V a w₀)
  have hdiff : DifferentiableOn ℂ f (closedBall 0 ρ) := fun u hu ↦ by
    rw [mem_closedBall, dist_zero_right] at hu
    exact (hfd u hu).differentiableAt.differentiableWithinAt
  have hbound : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ Bs := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hmv := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun u ↦ n53_vc_Vp a (w₀ + u)) (C := B₁)
      (fun u hu ↦ (hfd u (by
        rw [mem_closedBall, dist_zero_right] at hu; exact hu)).hasDerivWithinAt)
      (fun u hu ↦ hVp (w₀ + u) (by
        rw [mem_closedBall, dist_zero_right] at hu; simpa using hu))
      (x := 0) (y := z) (by simp [hρ.le]) (by simp [mem_closedBall, hz])
    simp only [f, add_zero, sub_self, sub_zero] at hmv
    simp only [f, Bs]
    rw [hz] at hmv; exact hmv
  -- the derivatives at `0`
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ < ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with u hu
    simpa using hu
  have hd0 : iteratedDeriv 0 f 0 = 0 := by simp [f]
  have hd1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hfd 0 (by simp [hρ.le])).deriv, add_zero, hcrit]
  have hd2 : iteratedDeriv 2 f 0 = n53_vc_V2 w₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv f =ᶠ[𝓝 0] fun u ↦ n53_vc_Vp a (w₀ + u) := by
      filter_upwards [hU] with u hu
      exact (hfd u hu.le).deriv
    rw [hev.deriv_eq]
    have h := n53_vc_hasDerivAt_Vp a (n76_h_slit (w := w₀) (by linarith))
    have h' : HasDerivAt (n53_vc_Vp a) (n53_vc_V2 w₀) (w₀ + 0) := by simpa using h
    have h2 := HasDerivAt.comp_const_add w₀ 0 h'
    rw [h2.deriv]
  set A3 : ℂ := iteratedDeriv 3 f 0 / 6 with hA3
  have hT4 : ∀ u : ℂ, ‖u‖ ≤ ρ / 2 →
      ‖f u - n53_vc_V2 w₀ / 2 * u ^ 2 - A3 * u ^ 3‖ ≤ 2 * Bs * (‖u‖ / ρ) ^ 4 := by
    intro u hu
    have hT := QSeries.Analytic.norm_sub_taylor_le_of_sphere hρ hdiff hbound 4 hu
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd0, hd1, hd2] at hT
    refine le_of_eq_of_le ?_ hT
    congr 1
    simp only [A3, Nat.factorial]
    push_cast
    ring
  have hT3 : ∀ u : ℂ, ‖u‖ ≤ ρ / 2 →
      ‖f u - n53_vc_V2 w₀ / 2 * u ^ 2‖ ≤ 2 * Bs * (‖u‖ / ρ) ^ 3 := by
    intro u hu
    have hT := QSeries.Analytic.norm_sub_taylor_le_of_sphere hρ hdiff hbound 3 hu
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd0, hd1, hd2] at hT
    refine le_of_eq_of_le ?_ hT
    congr 1
    simp only [Nat.factorial]
    push_cast
    ring
  -- `|A₃| ≤ 3Bs/ρ³`
  have hA3b : ‖A3‖ ≤ 3 * Bs / ρ ^ 3 := by
    set u : ℂ := ((ρ / 2 : ℝ) : ℂ)
    have hu : ‖u‖ = ρ / 2 := by
      simp only [u, Complex.norm_real, Real.norm_eq_abs]; rw [abs_of_pos (by positivity)]
    have h4 := hT4 u hu.le
    have h3 := hT3 u hu.le
    have e : A3 * u ^ 3 = (f u - n53_vc_V2 w₀ / 2 * u ^ 2) -
        (f u - n53_vc_V2 w₀ / 2 * u ^ 2 - A3 * u ^ 3) := by ring
    have hle : ‖A3 * u ^ 3‖ ≤ 2 * Bs * (‖u‖ / ρ) ^ 3 + 2 * Bs * (‖u‖ / ρ) ^ 4 := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add h3 h4)
    rw [norm_mul, norm_pow, hu] at hle
    have hr : ρ / 2 / ρ = 1 / 2 := by field_simp
    rw [hr] at hle
    have hBs0 : 0 ≤ Bs := by simp only [Bs]; positivity
    rw [le_div_iff₀ (by positivity)]
    have hρ3 : 0 < (ρ / 2) ^ 3 := by positivity
    have : ‖A3‖ * (ρ / 2) ^ 3 ≤ 2 * Bs * (1 / 8) + 2 * Bs * (1 / 16) := by
      norm_num at hle ⊢; linarith
    nlinarith
  refine ⟨?_, A3, hA3b, fun u hu ↦ ?_⟩
  · -- `|V″(w₀)| ≤ 1 + e^B/sin ρ`
    have hlo := n76_h_one_add_exp hρ hρ2 (w := w₀) (by linarith)
    unfold n53_vc_V2
    calc ‖-1 - cexp w₀ / (1 + cexp w₀)‖ ≤ 1 + ‖cexp w₀‖ / ‖1 + cexp w₀‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg, norm_one, norm_div]
      _ ≤ 1 + Real.exp B / Real.sin ρ := by
          gcongr
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.2 ((re_le_norm w₀).trans hw₀)
  · have h := hT4 u hu
    rw [n76_h_gV_eq]
    refine le_of_eq_of_le (by simp only [f]) (h.trans (le_of_eq ?_))
    field_simp

/-- **The root of the main term.** For `d` in the closed second quadrant (`|d| = 1`), `Im W ≥ 0`,
`Re x > 0`, `Im x > 0`, `t = −2πix`, `L = −(1 + 2W)/(1 + W)`: if `Re(2πt/(−Ld²)) > 0`, then
`(2πt/(−Ld²))^{1/2}·(−d) = −i·(2πt/L)^{1/2}` (principal roots). -/
theorem n76_h_root {W d x : ℂ} (hWi : 0 ≤ W.im) (h1W : 1 + W ≠ 0) (h2W : 1 + 2 * W ≠ 0)
    (hd : ‖d‖ = 1) (hdre : d.re ≤ 0) (hdim : 0 ≤ d.im) (hxr : 0 < x.re) (hxi : 0 < x.im)
    (hadm : 0 < (2 * π * (-2 * π * I * x) / (-(-(1 + 2 * W) / (1 + W)) * d ^ 2)).re) :
    (2 * π * (-2 * π * I * x) / (-(-(1 + 2 * W) / (1 + W)) * d ^ 2)) ^ (1 / 2 : ℂ) * (-d) =
      -I * (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  set L : ℂ := -(1 + 2 * W) / (1 + W) with hL
  have hL0 : L ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  set S : ℂ := 2 * π * (-2 * π * I * x) / L with hS
  have hS0 : S ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp [S, hL0, this, hx0, I_ne_zero]
  -- `d = i·e^{iψ}`, `0 ≤ ψ ≤ π/2`
  set u : ℂ := -I * d with hu
  have hu1 : ‖u‖ = 1 := by simp [u, hd]
  have hure : 0 ≤ u.re := by simp [u, hdim]
  have huim : 0 ≤ u.im := by simp [u]; linarith
  set ψ := arg u
  have hψ0 : 0 ≤ ψ := arg_nonneg_iff.2 huim
  have hψ1 : ψ ≤ π / 2 := (abs_le.1 (abs_arg_le_pi_div_two_iff.2 hure)).2
  have hue : cexp (ψ * I) = u := by
    have := norm_mul_exp_arg_mul_I u
    rw [hu1, ofReal_one, one_mul] at this; exact this
  have hdu : d = I * cexp (ψ * I) := by
    rw [hue, hu, ← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul]
  -- `2πt/(−Ld²) = S·e^{−2iψ}`
  have hd2 : -L * d ^ 2 = L * cexp (ψ * I) ^ 2 := by rw [hdu, mul_pow, I_sq]; ring
  have hE2 : cexp (-(2 * ψ * I)) = (cexp (ψ * I) ^ 2)⁻¹ := by
    rw [Complex.exp_neg, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hE : 2 * π * (-2 * π * I * x) / (-L * d ^ 2) = S * cexp (-(2 * ψ * I)) := by
    have hne : cexp (ψ * I) ≠ 0 := Complex.exp_ne_zero _
    rw [hd2, hE2]
    simp only [S]
    field_simp
  rw [hE] at hadm ⊢
  -- `arg S > −π/2`
  have hargS : -(π / 2) < arg S := by
    set Y : ℂ := (1 + W) / (1 + 2 * W)
    have hYi : Y.im ≤ 0 := by
      have e : Y.im = -W.im / normSq (1 + 2 * W) := by
        simp only [Y, div_im]
        simp [normSq_apply]; ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)
    have hSY : S = ((4 * π ^ 2 : ℝ) : ℂ) * (x * (I * Y)) := by
      simp only [S, L, Y]; push_cast
      field_simp
      ring_nf
    set Z : ℂ := I * Y
    have hZre : 0 ≤ Z.re := by simp [Z]; linarith
    have hpos : (0 : ℝ) < 4 * π ^ 2 := by positivity
    rw [hSY, arg_real_mul _ hpos]
    by_cases hz : 0 ≤ (x * Z).im
    · have := arg_nonneg_iff.2 hz; linarith
    · push Not at hz
      have hZi : Z.im < 0 := by
        simp only [mul_im] at hz
        by_contra h; push Not at h
        nlinarith
      have hre : 0 < (x * Z).re := by
        simp only [mul_re]; nlinarith
      have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      linarith [(abs_lt.1 this).1]
  -- the logarithm
  set Lg := Complex.log S
  have hLgim : Lg.im = arg S := Complex.log_im S
  have hexpS : cexp (Lg - 2 * ψ * I) = S * cexp (-(2 * ψ * I)) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hS0]
  have himL : (Lg - 2 * ψ * I).im = arg S - 2 * ψ := by
    simp [hLgim]
  have hlow : -π < arg S - 2 * ψ := by
    -- `Re(S·e^{−2iψ}) > 0` forces `cos(arg S − 2ψ) > 0`
    rw [← hexpS, Complex.exp_re, himL] at hadm
    have hcos : 0 < Real.cos (arg S - 2 * ψ) := by
      have := Real.exp_pos (Lg - 2 * ψ * I).re
      exact pos_of_mul_pos_right hadm this.le
    by_contra h
    push Not at h
    have h1 : -(3 * π / 2) < arg S - 2 * ψ := by linarith
    have : Real.cos (arg S - 2 * ψ) ≤ 0 := by
      rw [← Real.cos_neg]
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith
    linarith
  have hupp : arg S - 2 * ψ ≤ π := by linarith [arg_le_pi S]
  have hlog : Complex.log (S * cexp (-(2 * ψ * I))) = Lg - 2 * ψ * I := by
    rw [← hexpS, Complex.log_exp (by rw [himL]; exact hlow) (by rw [himL]; exact hupp)]
  have hS' : S * cexp (-(2 * ψ * I)) ≠ 0 := mul_ne_zero hS0 (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hS', Complex.cpow_def_of_ne_zero hS0, hlog, hdu]
  have e1 : (Lg - 2 * ψ * I) * (1 / 2 : ℂ) = Lg * (1 / 2) + (-(ψ * I)) := by ring
  rw [e1, Complex.exp_add]
  have e2 : cexp (-(ψ * I)) * cexp (ψ * I) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-I * cexp (Lg * (1 / 2))) * e2

end MockTheta.N76
