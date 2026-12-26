module

public import MockTheta.N77P9T313a
public import MockTheta.N76HTaylor
public import MockTheta.N77JT302
public import MockTheta.N53L1
import Mathlib.Tactic

/-!
# v279 Theorem 313 (1) uniformly in `a` on compact subsets of `(0, 1)`

The proof of `N77P9T313a` with constants uniform in `a ∈ [a₀, a₂] ⊂ (0, 1)`, for the root
`W = W_k(a) = −1 − W₀(a)` (`n46_W1`) of `W² + W = e^{−2πia}` with `Im W < 0`:

* `n77_p9_taylor_k`: the uniform cubic Taylor bound of `N76HTaylor` for the kernel potential
  (`V = n51_gV (a + 1)`, `1 ≤ a + 1 ≤ 2`);
* `n77_p9_L1r`, `n77_p9_L1c`: (L1) with the explicit constant `μ/294` (`μ ≤ −Im W`, `|W| ≤ 2`);
* `n77_p9_upper_gen`: the Laplace step with all constants as parameters;
* `n77_p9_unif_data`: `arg W_k(a) ≥ −π + 4ρ`, `−Im W_k(a) ≥ μ` on `[a₀, a₂]` (compactness);
* `n77_p9_upper_unif`: the asymptotics for `Im x > 0`, uniform in `a`;
* the real axis by continuity in `x` (`n77_p9_M_contAt`, `n77_jj_FI_contAt`);
* `n77_p9_thm313_1u` (tagged).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39
  MockTheta.N46 MockTheta.N49 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N76
  MockTheta.V189 QSeries.Analytic

theorem n77_p9_taylor_k {ρ B : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ π / 2) (hB : 0 ≤ B) :
    ∃ C₄ Φ3 A : ℝ, 0 ≤ C₄ ∧ 0 ≤ Φ3 ∧ 0 < A ∧ ∀ a : ℝ, 1 ≤ a → a ≤ 2 → ∀ w₀ : ℂ, ‖w₀‖ ≤ B →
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
              Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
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


/-- (L1) on the line `Im w = η₁` with the explicit constant `μ/294` (`n51_dv_L1`). -/
theorem n77_p9_L1r {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) {μ : ℝ} (hμ : 0 < μ) (hμW : μ ≤ -W.im) (hWn : ‖W‖ ≤ 2) :
    ∀ s : ℝ, μ / 147 / 2 * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im := by
  set g' : ℝ → ℝ := fun σ ↦
    (-1 - cexp (Complex.log W + σ) / (1 + cexp (Complex.log W + σ))).im
  have hg'e : ∀ σ : ℝ, g' σ = Real.exp σ * (-W.im) / normSq (1 + Real.exp σ * W) := by
    intro σ
    simp only [g', sub_im, neg_im, one_im, neg_zero, zero_sub, n51_dv_div_im, n51_dw_exp hWi]
    rw [im_ofReal_mul]; ring
  set m : ℝ := μ / 147
  have hm : 0 < m := by positivity
  intro s
  have h := n51_dv_L1_gen (φ := fun σ ↦ (n51_dV a (Complex.log W + σ)).im)
    (g := fun σ ↦ (n51_dV1 a (Complex.log W + σ)).im) (g' := g') hm
    (fun σ ↦ n51_dv_im_line (n51_dv_hasDeriv a (n51_dw_strip hWi σ)))
    (fun σ ↦ n51_dv_im_line (n51_dv1_hasDeriv a (n51_dw_strip hWi σ)))
    (by
      have hc := n51_dw_crit ha0 ha1 hW hWi
      simp only [ofReal_zero, add_zero, n51_dV1]
      rw [Complex.exp_log (n51_dw_ne hWi), show -Complex.log W - 2 * π * I * a -
        Complex.log (1 + W) = -(Complex.log W + 2 * π * I * a + Complex.log (1 + W)) by ring,
        hc]; simp)
    (fun σ ↦ by
      rw [hg'e]
      have : 0 < -W.im := by linarith
      have : 0 ≤ normSq (1 + Real.exp σ * W) := normSq_nonneg _
      positivity)
    (fun σ hσ ↦ by
      rw [hg'e]
      rw [abs_le] at hσ
      have hW0 : 0 < -W.im := by linarith
      have he1 : 1 / 3 ≤ Real.exp σ := by
        have h1 : Real.exp (-1) ≤ Real.exp σ := Real.exp_le_exp.2 hσ.1
        have h2 : 1 / 3 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
        linarith
      have he3 : Real.exp σ ≤ 3 := by
        have h1 : Real.exp σ ≤ Real.exp 1 := Real.exp_le_exp.2 hσ.2
        linarith [Real.exp_one_lt_three]
      have hN : normSq (1 + Real.exp σ * W) ≤ (1 + 3 * ‖W‖) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        have : ‖1 + (Real.exp σ : ℂ) * W‖ ≤ 1 + 3 * ‖W‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos σ).le]
          gcongr
        gcongr
      have hNp : 0 < normSq (1 + Real.exp σ * W) := by
        refine normSq_pos.2 fun h0 ↦ ?_
        have := congrArg Complex.im h0
        simp only [add_im, one_im, zero_add, im_ofReal_mul, zero_im] at this
        have : 0 < Real.exp σ * (-W.im) := by positivity
        linarith
      simp only [m]
      rw [div_le_div_iff₀ (by positivity) hNp]
      have h49 : (1 + 3 * ‖W‖) ^ 2 ≤ 49 := by nlinarith [norm_nonneg W]
      have : μ * normSq (1 + Real.exp σ * W) ≤ μ * 49 :=
        mul_le_mul_of_nonneg_left (hN.trans h49) hμ.le
      have : μ * 49 ≤ Real.exp σ * -W.im * 147 := by nlinarith
      linarith) s
  simpa only [ofReal_zero, add_zero] using h

/-- (L1) for complex `t` from (L1) for real `t` with a given constant. -/
theorem n77_p9_L1c {κ : ℝ} (hκ : 2 ≤ κ) {a : ℝ} {W : ℂ}
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {c : ℝ} (hc : 0 < c)
    (hL : ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im) :
    ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ κ * x.re → 0 ≤ x.im → ∀ s : ℝ,
      ((n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c / κ * min (s ^ 2) |s|) := by
  obtain ⟨-, -, hV⟩ := n54_a_lemmaV hW hWi
  intro x hx0 hcone hxi s
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set z := n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) with hz
  have hre : z.re ≤ 0 := by
    rcases eq_or_ne s 0 with h | h
    · simp [hz, h]
    · have e : Complex.log W + s = (((Complex.log W).re + s : ℝ) : ℂ) +
          (Complex.log W).im * I := by
        apply Complex.ext <;> simp
      have := hV ((Complex.log W).re + s) (by intro h'; apply h; linarith)
      rw [hz, sub_re, e]; linarith
  have him := hL s
  rw [n54_s_u hx0]
  have e2 : (z * ((x.im + x.re * I) / ((‖x‖ : ℝ) : ℂ))).re =
      (x.im * z.re - x.re * z.im) / ‖x‖ := by
    rw [mul_div_assoc', Complex.div_ofReal_re]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  rw [e2, div_le_iff₀ hn]
  have hm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
  have h1 : x.im * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hre
  have hxr0 : 0 ≤ x.re := by
    by_contra h; push Not at h
    nlinarith [norm_nonneg x, mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < κ) h]
  have h2 : x.re * (c * min (s ^ 2) |s|) ≤ x.re * z.im :=
    mul_le_mul_of_nonneg_left (by simpa [hz] using him) hxr0
  have h3 : ‖x‖ * (c * min (s ^ 2) |s|) ≤ κ * x.re * (c * min (s ^ 2) |s|) :=
    mul_le_mul_of_nonneg_right hcone (by positivity)
  have h4 : c / κ * min (s ^ 2) |s| * ‖x‖ ≤ x.re * (c * min (s ^ 2) |s|) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  nlinarith



set_option maxHeartbeats 1000000 in -- the assembly of the Laplace hypotheses is long
/-- The Laplace step of `n77_p9_upper` with all constants as parameters. -/
theorem n77_p9_upper_gen {κ c r C₄ Φ3 A C₂ ε : ℝ} (hκ : 2 ≤ κ) (hc : 0 < c) (hr : 0 < r)
    (hC₄ : 0 ≤ C₄) (hΦ3 : 0 ≤ Φ3) (hA : 0 < A) (hC₂ : 0 < C₂)
    (hB2 : ∀ x : ℂ, x ≠ 0 → 2 * κ * ‖x‖ ≤ 1 → ‖x‖ ≤ κ * x.re → ∀ w : ℂ, |w.im| ≤ π - ε →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        C₂ * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ (a : ℝ) (W : ℂ), 0 < a → a < 1 →
      W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 → ε ≤ π + arg W →
      (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ κ * x.re → 0 ≤ x.im → ∀ s : ℝ,
        ((n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W)) *
          (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
          -(c * min (s ^ 2) |s|)) →
      (∃ A3 : ℂ, ‖A3‖ ≤ Φ3 ∧ ∀ s : ℝ, |s| ≤ r →
        ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
          (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      ‖-(1 + 2 * W) / (1 + W)‖ ≤ A → ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ κ * x.re → ‖x‖ ≤ x₁ →
      ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a W x‖ ≤ C * ‖x‖ * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  set C : ℝ := Real.exp ((30 * κ + 3) * π) + C₂ + 1 with hCdef
  have hE1 := Real.exp_pos ((30 * κ + 3) * π)
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  have hCe : Real.exp ((30 * κ + 3) * π) ≤ C := by simp only [C]; linarith
  have hCC : C₂ ≤ C := by simp only [C]; linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := c) (r := r) (C₄ := C₄) (Φ3 := Φ3)
    (C := C) (G0 := 1) (G1 := 0) (L := 0) (A := A) (γ := 1) hc hr hC₄
    hΦ3 (by linarith) zero_le_one le_rfl le_rfl hA one_pos
  refine ⟨K * (2 * π), min (1 / (2 * κ)) (T₀ / (2 * π)),
    lt_min (div_pos one_pos (by linarith)) (by positivity),
    fun a W ha0 ha1 hW hWi hεW hL1 hTay' hAW x hxi hcone hx₁ δ hδ hδ' ↦ ?_⟩
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨A3, hA3, hTay⟩ := hTay'
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  have hx4 : 2 * κ * ‖x‖ ≤ 1 := by
    have := hx₁.trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx4 hcone
  obtain ⟨hGi, hshift⟩ := n77_p9_sshift hxi hκ hx4 hcone ha0.le (η := η) hηn.le hη1.le hη0 hδ hδ'
  set F := n54_s_F x ((a : ℂ) / z9_b x) with hF
  set f : ℝ → ℂ := fun s ↦ F (w₁ + s) with hf
  set r₁ := w₁.re
  have hw : w₁ = (r₁ : ℂ) + η * I := by
    rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
  have hfG : ∀ s : ℝ, f s = F (((r₁ + s : ℝ) : ℂ) + η * I) := by
    intro s; simp only [f]; congr 1; rw [hw]; push_cast; ring
  have hfi : Integrable f := by
    refine (hGi.comp_add_left r₁).congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s : ℝ, F (s + η * I) = ∫ s, f s := by
    simp_rw [hfG]
    exact (integral_add_left_eq_self (fun s : ℝ ↦ F ((s : ℂ) + η * I)) r₁).symm
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (-fadInt x (w₁ + s) (1 / 2)) := fun s ↦ n54_s_F_strip hxr hcx a (hstrip s)
  have hVe : ∀ s : ℝ, cexp (V s / t) =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (Li2c (-cexp (w₁ + s)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hEx : ∀ s : ℝ, 1 ≤ Real.exp (C * |s|) := fun s ↦
    Real.one_le_exp (by positivity)
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 1 0 V f (fun _ ↦ 1) hA2ne hAW
    (by simp) hA3 (by simp) (by simp)
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    measurable_const hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s hs)
    (fun s ↦ hL1 x hx0 hcone hxi.le s)
    (fun s _ ↦ by simp)
    (fun s ↦ by
      rw [norm_one]; nlinarith [hEx s])
    (fun s ↦ by
      rw [hfe, norm_mul, hVe, norm_mul]
      have hB := n77_p9_lemmaB_i_sector hx0 hκ hx4 hcone (w := w₁ + s) (hstrip s).le
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2))‖
          ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (Real.exp ((30 * κ + 3) * π) * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = Real.exp ((30 * κ + 3) * π) * 1 *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * Real.exp (C * |s|) *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            gcongr
            exact hEx s)
    (fun s _ ↦ by
      rw [hfe, hVe, mul_one]
      have e : cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
          cexp (-fadInt x (w₁ + s) (1 / 2)) -
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t) =
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)) := by ring
      rw [e]
      have hB := hB2 x hx0 hx4 hcone (w₁ + s) (by
        rw [add_im, ofReal_im, add_zero, log_im, abs_of_neg hηn]; linarith)
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t))‖
          = ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)‖ :=
            norm_mul _ _
        _ ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (C₂ * ‖t‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C₂ * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C * ‖t‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by rw [norm_mul (cexp _)])
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    simp only [A2, t]; field_simp
  rw [hroot, mul_one] at hmain
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) * M' := by
    simp only [n54_s_M, M', t]; ring
  rw [hshift, hint, hM, ← mul_sub, norm_mul, norm_mul]
  calc ‖1 / (2 * π * z9_b x)‖ * ‖(∫ s, f s) - M'‖ ≤
      ‖1 / (2 * π * z9_b x)‖ * (K * ‖t‖ * ‖M'‖) := by gcongr
    _ = K * (2 * π) * ‖x‖ * (‖1 / (2 * π * z9_b x)‖ * ‖M'‖) := by rw [hnt]; ring



lemma n77_p9_Wk_eq (a : ℝ) : n46_W1 a ^ 2 + n46_W1 a = cexp (-(2 * π * I * a)) := by
  have h := n46_W_eq a
  rw [show -(2 * π * I * (a : ℂ)) = -(2 * π * a * I) by ring, ← h, n46_W1]; ring

lemma n77_p9_Wk_im {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : (n46_W1 a).im < 0 := by
  have := n46_W_im_pos h0 h1
  simp [n46_W1]; linarith

lemma n77_p9_Wk_norm (a : ℝ) : 1 / 3 ≤ ‖n46_W1 a‖ ∧ ‖n46_W1 a‖ ≤ 2 := by
  set W := n46_W1 a
  have hW := n77_p9_Wk_eq a
  have h1 : ‖W‖ * ‖1 + W‖ = 1 := by
    rw [← norm_mul, show W * (1 + W) = W ^ 2 + W by ring, hW, Complex.norm_exp]
    simp
  have h2 : ‖W‖ ^ 2 ≤ 1 + ‖W‖ := by
    have : W ^ 2 = cexp (-(2 * π * I * a)) - W := by rw [← hW]; ring
    have h := norm_sub_le (cexp (-(2 * π * I * (a : ℂ)))) W
    rw [← this, norm_pow, Complex.norm_exp] at h
    simp at h; linarith
  have hn := norm_nonneg W
  have h3 : ‖1 + W‖ ≤ 1 + ‖W‖ := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]
  constructor <;> nlinarith

lemma n77_p9_Wk_cont {a0 a2 : ℝ} (h0 : 0 < a0) (h2 : a2 < 1) :
    ContinuousOn n46_W1 (Icc a0 a2) := fun a ha ↦
  (continuousAt_const.sub (n46_hasDerivAt_W (a := a) (by linarith [ha.1])
    (by linarith [ha.2])).continuousAt).continuousWithinAt

/-- **Uniform data on `[a₀, a₂]`**: `arg W_k(a) ≥ m > −π` and `−Im W_k(a) ≥ μ > 0`. -/
lemma n77_p9_unif_data {a0 a2 : ℝ} (h0 : 0 < a0) (h02 : a0 ≤ a2) (h2 : a2 < 1) :
    ∃ m μ : ℝ, -π < m ∧ 0 < μ ∧ ∀ a ∈ Icc a0 a2, m ≤ arg (n46_W1 a) ∧
      μ ≤ -(n46_W1 a).im := by
  have hne : (Icc a0 a2).Nonempty := nonempty_Icc.2 h02
  have hc := n77_p9_Wk_cont h0 h2
  have harg : ContinuousOn (fun a ↦ arg (n46_W1 a)) (Icc a0 a2) := fun a ha ↦
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inr
      (n77_p9_Wk_im (by linarith [ha.1]) (by linarith [ha.2])).ne))).comp_continuousWithinAt
      (hc a ha)
  have him : ContinuousOn (fun a ↦ -(n46_W1 a).im) (Icc a0 a2) :=
    (continuous_im.comp_continuousOn hc).neg
  obtain ⟨a1, ha1, hm⟩ := isCompact_Icc.exists_isMinOn hne harg
  obtain ⟨a3, ha3, hμ⟩ := isCompact_Icc.exists_isMinOn hne him
  refine ⟨arg (n46_W1 a1), -(n46_W1 a3).im, neg_pi_lt_arg _, ?_, fun a ha ↦ ⟨hm ha, hμ ha⟩⟩
  have := n77_p9_Wk_im (by linarith [ha3.1]) (by linarith [ha3.2] : a3 < 1)
  linarith

lemma n77_p9_dV_gV (a : ℝ) (w : ℂ) : n51_dV a w = n51_gV (a + 1) w := by
  simp only [n51_dV, n51_gV]; push_cast; ring

/-- **v19 Theorem 7 for `Im x > 0`, uniformly in `a ∈ [a₀, a₂]`.** -/
theorem n77_p9_upper_unif {κ : ℝ} (hκ : 2 ≤ κ) {a0 a2 : ℝ} (h0 : 0 < a0) (h02 : a0 ≤ a2)
    (h2 : a2 < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 a2, ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ κ * x.re → ‖x‖ ≤ x₁ →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
        C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨m, μ, hm, hμ, hdat⟩ := n77_p9_unif_data h0 h02 h2
  set ρ : ℝ := min ((π + m) / 4) (π / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ2 : ρ ≤ π / 2 := min_le_right _ _
  have hρm : 4 * ρ ≤ π + m := by have := min_le_left ((π + m) / 4) (π / 2); linarith
  set B : ℝ := Real.log 3 + π
  have hB : 0 ≤ B := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity
  obtain ⟨C₄, Φ3, A, hC₄, hΦ3, hA, hT⟩ := n77_p9_taylor_k hρ hρ2 hB
  obtain ⟨C₂, hC₂, hB2⟩ := n77_p9_lemmaB_ii_sector hκ (ε := 2 * ρ) (by positivity)
  have hcpos : 0 < μ / 147 / 2 := by positivity
  obtain ⟨C, x₁, hx₁, hmain⟩ := n77_p9_upper_gen (c := μ / 147 / 2 / κ) (r := ρ / 2) hκ
    (div_pos hcpos (by linarith)) (by positivity) hC₄ hΦ3 hA hC₂ hB2
  refine ⟨C, x₁, hx₁, fun a ha x hxi hcone hxx δ hδ hδ' ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  set W := n46_W1 a with hWdef
  have hW := n77_p9_Wk_eq a
  have hWi := n77_p9_Wk_im ha0 ha1
  obtain ⟨hmW, hμW⟩ := hdat a ha
  obtain ⟨hW3, hW2⟩ := n77_p9_Wk_norm a
  have hargn := (n51_dw_arg hWi).2
  -- the data at `a`
  have hL1 := n77_p9_L1c hκ hW hWi hcpos (n77_p9_L1r ha0 ha1 hW hWi hμ hμW hW2)
  have hW0 := n51_dw_ne hWi
  have h1W := n51_dw_one_ne hWi
  have hlogn : ‖Complex.log W‖ ≤ B := by
    have h1 : ‖Complex.log W‖ ≤ |(Complex.log W).re| + |(Complex.log W).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    rw [log_re, log_im] at h1
    have h2 : |Real.log ‖W‖| ≤ Real.log 3 := by
      rw [abs_le]; constructor
      · have := Real.log_le_log (by norm_num) hW3
        rw [one_div, Real.log_inv] at this; linarith
      · exact Real.log_le_log (by linarith) (by linarith)
    have h3 : |arg W| ≤ π := abs_le.2 ⟨by linarith [neg_pi_lt_arg W], arg_le_pi W⟩
    linarith
  have hcrit : n53_vc_Vp (a + 1) (Complex.log W) = 0 := by
    have hc := n51_dw_crit ha0 ha1 hW hWi
    rw [n53_vc_Vp, Complex.exp_log hW0]; push_cast; linear_combination -hc
  have himw : |(Complex.log W).im| ≤ π - 2 * ρ := by
    rw [log_im, abs_of_neg hargn]; linarith
  obtain ⟨hV2, A3, hA3, hTu⟩ := hT (a + 1) (by linarith) (by linarith) _ hlogn himw hcrit
  have hV2e : n53_vc_V2 (Complex.log W) = -(1 + 2 * W) / (1 + W) := by
    rw [n53_vc_V2, Complex.exp_log hW0, eq_div_iff h1W, sub_mul, div_mul_cancel₀ _ h1W]; ring
  refine hmain a W ha0 ha1 hW hWi (by linarith) hL1 ⟨A3, hA3, fun s hs ↦ ?_⟩ (hV2e ▸ hV2)
    x hxi hcone hxx δ hδ hδ'
  have hsn : ‖(s : ℂ)‖ ≤ ρ / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := hTu s hsn
  rw [hV2e, Complex.norm_real, Real.norm_eq_abs, pow_abs, abs_of_nonneg (by positivity)] at h
  simpa only [n77_p9_dV_gV] using h

/-- `Re((1 + W)/(1 + 2W)) > 0` whenever `|W|·|1 + W| = 1`. -/
lemma n77_p9_q_re {W : ℂ} (hW : ‖W‖ * ‖1 + W‖ = 1) : 0 < ((1 + W) / (1 + 2 * W)).re := by
  have h2W : 1 + 2 * W ≠ 0 := by
    intro h
    have e : W = -1 / 2 := by linear_combination h / 2
    rw [e] at hW; norm_num at hW
  have hN : normSq W * normSq (1 + W) = 1 := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow, hW, one_pow]
  rw [normSq_apply, normSq_apply] at hN
  simp only [add_re, add_im, one_re, one_im, zero_add] at hN
  rw [Complex.div_re, ← add_div]
  apply div_pos _ (normSq_pos.2 h2W)
  simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, zero_add]
  norm_num
  nlinarith [sq_nonneg (W.re * W.re + W.im * W.im - 1 / 2), mul_self_nonneg W.re,
    mul_self_nonneg W.im]

/-- The main term `M(x)` is continuous at a real point `r > 0`. -/
lemma n77_p9_M_contAt {a : ℝ} {W : ℂ} (hW : ‖W‖ * ‖1 + W‖ = 1) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (n54_s_M a W) (r : ℂ) := by
  have hpi := Real.pi_pos
  have hrre : 0 < (r : ℂ).re := by simpa using hr
  have hb := n29_differentiableAt_b hrre
  have hb0 := n29_b_ne hrre
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hq := n77_p9_q_re hW
  have hbase : (2 * π * (-2 * π * I * (r : ℂ)) * (1 + W) / (1 + 2 * W)).im ≠ 0 := by
    have e : 2 * π * (-2 * π * I * (r : ℂ)) * (1 + W) / (1 + 2 * W) =
        ((4 * π ^ 2 * r : ℝ) : ℂ) * (-I * ((1 + W) / (1 + 2 * W))) := by
      push_cast; ring
    rw [e, Complex.im_ofReal_mul]
    simp only [neg_mul, neg_im, Complex.I_mul_im]
    have : 0 < 4 * π ^ 2 * r := by positivity
    nlinarith
  unfold n54_s_M
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · refine continuousAt_const.div (continuousAt_const.mul hb.continuousAt) ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi0) hb0
  · have hc : ContinuousAt (fun x : ℂ ↦ 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W))
        (r : ℂ) := by fun_prop
    exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
      (continuousAt_cpow_const_of_re_pos (Or.inr hbase) (by norm_num)) hc
  · refine (continuousAt_const.div (by fun_prop) ?_).cexp
    simp [hpi0, hr0, I_ne_zero]

lemma n77_p9_W1_mul (a : ℝ) : ‖n46_W1 a‖ * ‖1 + n46_W1 a‖ = 1 := by
  rw [n53_l_one_add_W1, norm_neg, n46_W1, show (-1 : ℂ) - n46_W a = -(1 + n46_W a) by ring,
    norm_neg, mul_comm]
  exact n46_norm_W_mul a

/-- **v279 Theorem 313 (1)** (saddle formula of the kernel integral up to `90°`), uniformly in
`a ∈ [a₀, a₂] ⊂ (0, 1)`: let `0 ≤ ε_max < 90°`, `W = W_k(a) = −1 − W₀(a)` (`n46_W1`, the root of
`W² + W = e^{−2πia}` with `Im W < 0`), `w₁ = Log W`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`. There
are `C`, `x₁ > 0` with `|I(a/b) − M(x)| ≤ C·|x|·|M(x)|` for all `a ∈ [a₀, a₂]`, `x ≠ 0`,
`|x| ≤ x₁`, `0 ≤ arg x ≤ ε_max`, `0 < δ < 90° − ε_max/2`, where
`M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}` (`n54_s_M`); multiplied by `i·P·e^{−πia}`
this is `K = T_ker·(1 + O(|x|))`.

Scope: the second form `I(a/b) = M(1 + O(x))` as in `n77_p9_thm313_1` (`I = n29_FI δ x`), now with
constants uniform in `a` (compactness: `arg W_k ≥ −π + 4ρ` and `−Im W_k ≥ μ` on `[a₀, a₂]`) and
in `δ`; real `x` as the limit along `re^{iθ}`, `θ → 0⁺` (continuity of both sides).
[formalises: v279 Theorem 313 (1)] -/
theorem n77_p9_thm313_1u {a0 a2 : ℝ} (h0 : 0 < a0) (h02 : a0 ≤ a2) (h2 : a2 < 1) {εm : ℝ}
    (hεm0 : 0 ≤ εm) (hεm : εm < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 a2, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
      arg x ≤ εm → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
        C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := by
  have hpi := Real.pi_pos
  set εe : ℝ := (εm + π / 2) / 2 with hεe
  have hεe1 : εe < π / 2 := by simp only [εe]; linarith
  have hεe0 : εm < εe := by simp only [εe]; linarith
  have hκ := n77_p9_kap_ge εe
  have hcos : 0 < Real.cos εe := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεe1⟩
  obtain ⟨C, x₁, hx₁, h1⟩ := n77_p9_upper_unif hκ h0 h02 h2
  set x₂ : ℝ := min x₁ (min (1 / 4) (Real.cos εe / 2))
  have hx₂ : 0 < x₂ := lt_min hx₁ (lt_min (by norm_num) (by positivity))
  -- the bound for `Im x > 0`, `0 < arg x ≤ εe`, `δ < π/2 − arg x/2`
  have hup : ∀ a ∈ Icc a0 a2, ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ x₂ → arg x ≤ εe →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 - arg x / 2 →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
        C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ := by
    intro a ha x hxi hxx harg δ hδ hδ'
    have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
    have harg0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
    have hcone := (n77_p9_sector hεe1 (abs_le.2 ⟨by linarith, harg⟩)
      (hxx.trans (min_le_right _ _))).2
    have hb : |arg (z9_b x)| = arg x / 2 := by
      rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
    exact h1 a ha x hxi hcone (hxx.trans (min_le_left _ _)) δ hδ (by rw [hb]; exact hδ')
  refine ⟨C, x₂, hx₂, fun a ha x hx0 hxx harg0 harg1 δ hδ hδ2 ↦ ?_⟩
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · exact hup a ha x hxi hxx (by linarith) δ hδ (by linarith)
  -- real `x = r`: the limit along `re^{iθ}`, `θ → 0⁺`
  have hre : 0 < x.re := by
    rcases lt_trichotomy x.re 0 with h | h | h
    · have := arg_eq_pi_iff.2 ⟨h, hxi.symm⟩; linarith
    · exact absurd (Complex.ext h hxi.symm) hx0
    · exact h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
  rw [ofReal_re] at hre
  have hr := hre
  set M := n54_s_M a (n46_W1 a)
  set F : ℂ → ℝ := fun x ↦ ‖n29_FI δ x (a / z9_b x) - M x‖ - C * ‖x‖ * ‖M x‖ with hFdef
  have hrre : 0 < (r : ℂ).re := by simpa using hr
  have hu : ContinuousAt (fun x : ℂ ↦ (a : ℂ) / z9_b x) (r : ℂ) :=
    continuousAt_const.div (n29_differentiableAt_b hrre).continuousAt (n29_b_ne hrre)
  have hM := n77_p9_M_contAt (a := a) (n77_p9_W1_mul a) hr
  have hF : ContinuousAt F (r : ℂ) := by
    refine ContinuousAt.sub ((n77_jj_FI_contAt hδ (by linarith) hr hu).sub hM).norm ?_
    exact (continuousAt_const.mul continuousAt_id.norm).mul hM.norm
  set xθ : ℝ → ℂ := fun θ ↦ (r : ℂ) * cexp (θ * I) with hxθ
  have hxc : ContinuousAt xθ 0 := by fun_prop
  have hx00 : xθ 0 = r := by simp [xθ]
  have hlim : Tendsto (fun θ ↦ F (xθ θ)) (𝓝[>] 0) (𝓝 (F r)) := by
    have := (hF.comp_of_eq hxc hx00).tendsto
    rw [Function.comp_apply, hx00] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hθ0 : (0 : ℝ) < min εe (π - 2 * δ) := lt_min (by linarith) (by linarith)
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), F (xθ θ) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hθ0] with θ hθ
    have hθ1 := hθ.2.trans_le (min_le_left _ _)
    have hθ2 := hθ.2.trans_le (min_le_right _ _)
    have hn : ‖xθ θ‖ = r := by
      simp only [xθ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : arg (xθ θ) = θ := by
      simp only [xθ]
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hθ.1]
    have him : 0 < (xθ θ).im := by
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith)
      simp only [xθ]
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      positivity
    have hk := hup a ha (xθ θ) him
      (by rw [hn]; rwa [Complex.norm_real, Real.norm_of_nonneg hr.le] at hxx)
      (by rw [harg]; exact hθ1.le) δ hδ (by rw [harg]; linarith)
    simp only [hFdef]; linarith
  have := le_of_tendsto hlim hev
  simp only [hFdef] at this; linarith

end MockTheta.N77
