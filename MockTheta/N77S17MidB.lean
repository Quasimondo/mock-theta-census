module

public import MockTheta.N77S17Mid
import Mathlib.Tactic

/-!
# v281 Theorem 321, the middle region: the uniform bound

`n77_s17_mid`: uniformly on `ε₀ ≤ ε = arg x ≤ ε_max < 90°`, for small `|x|` and all `r` with
`rh ≤ a₁(ε) = π/(2cos ε)` (`h = 2π|x| = |t|`):
`|c_r|·|a_{−r−1}| ≤ D h^{−1/2}·|exp(−i·Cl₂/t)|·(2^{−r/2} + e^{−δ/h})`.
On `ε ≤ 45°` from Lemma P389 (3a); on `ε > 45°` from P389 (3b): where the extra exponent
`X = −2Cl₂cos ε + s·g(a/s)` is positive, `|c_r|·e^{X/h} ≤ C_c e^{(−2Cl₂cos ε + Ψ(a))/h}`
(`Ψ ≤ 0` for `sin²ε ≥ 3/4`, `Ψ ≤ sπ²/24 ≤ 0.358` otherwise, where `cos ε > 1/2`).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V118C MockTheta.N74

/-- The exponent inequality of the middle region for `ε > 45°` where `X > 0`. -/
lemma n77_s17_X_le {s a c δ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (h45 : 1 / 2 ≤ s ^ 2)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc0 : 0 ≤ c) (hcm : c₀ ≤ c) (hδ1 : δ ≤ 0.6) (hδ2 : δ ≤ 2 * c₀)
    (ha : 0 ≤ a) :
    -(2 * Cl2 (π / 3) * c) + s * n77_s10_g (a / s) - (s / 2 * a ^ 2 +
      n77_s10_I1 (2 * a * s) / (4 * s)) ≤ -δ := by
  have hCl := n74_d_Cl2_gt
  have hg := n77_s17_g_le (a := a / s) (by positivity)
  have hsg : s * n77_s10_g (a / s) ≤ s * n77_s17_F (a / s) := mul_le_mul_of_nonneg_left hg hs0.le
  have hI0 := n77_s17_I1_nonneg (u := 2 * a * s) (by positivity)
  by_cases h60 : 3 / 4 ≤ s ^ 2
  · have hP := n77_s17_Psi_le hs0 hs1 h60 ha
    unfold n77_s17_Psi at hP
    have : 2 * c ≤ 2 * Cl2 (π / 3) * c := by nlinarith
    linarith
  · push Not at h60
    have hF := n77_s17_F45 hs0 h45 ha
    have hc2 : 1 / 2 < c := by nlinarith
    have hs87 : s ≤ 0.87 := by nlinarith
    have hpi2 : π ^ 2 < 9.87 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have h1 : s * (π ^ 2 / 24) ≤ 0.36 := by
      have : s * π ^ 2 ≤ 0.87 * 9.87 := by nlinarith
      linarith
    have h2 : 1.01 ≤ 2 * Cl2 (π / 3) * c := by nlinarith
    have : 0 ≤ n77_s10_I1 (2 * a * s) / (4 * s) := by positivity
    linarith

lemma n77_s17_sin45 {ε : ℝ} (h : π / 4 < ε) (h2 : ε ≤ π / 2) : 1 / 2 ≤ Real.sin ε ^ 2 := by
  have : Real.sin (π / 4) ≤ Real.sin ε :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h.le
  rw [Real.sin_pi_div_four] at this
  have e : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ √2 / 2 := by positivity
  rw [← e]; exact pow_le_pow_left₀ h0 this 2

lemma n77_s17_fin1 {A D Z w e sh : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hsh : 0 < sh) (hsh1 : sh ≤ 1)
    (hZ : 0 ≤ Z) (hw : 0 ≤ w) (he : 0 ≤ e) : A * Z * w ≤ D / sh * Z * (w + e) := by
  have h1 : A ≤ D / sh := hAD.trans (by rw [le_div_iff₀ hsh]; nlinarith)
  calc A * Z * w ≤ D / sh * Z * w := by gcongr
    _ ≤ D / sh * Z * (w + e) := by
        have : 0 ≤ D / sh * Z := mul_nonneg (div_nonneg (hA.trans hAD) hsh.le) hZ
        exact mul_le_mul_of_nonneg_left (by linarith) this

lemma n77_s17_fin2 {A D Z u w e sh : ℝ} (hA : 0 ≤ A) (hAD : A ≤ D) (hsh : 0 < sh)
    (hZ : 0 ≤ Z) (hu : 0 ≤ u) (huw : u ≤ w + e) : A / sh * Z * u ≤ D / sh * Z * (w + e) := by
  have h0 : 0 ≤ D / sh * Z := mul_nonneg (div_nonneg (hA.trans hAD) hsh.le) hZ
  calc A / sh * Z * u ≤ D / sh * Z * u := by gcongr
    _ ≤ D / sh * Z * (w + e) := mul_le_mul_of_nonneg_left huw h0

/-- `e^{−(r²+r)hs}·e^{−I₁(2as)/(2hs)} ≤ (e^{−((s/2)a² + I₁(2as)/(4s))/h})²`, `a = rh`. -/
lemma n77_s17_Ysq {h s r : ℝ} (hh : 0 < h) (hs : 0 < s) (hr : 0 ≤ r) :
    Real.exp (-(2 * (r ^ 2 + r) * (h * s / 2))) *
      Real.exp (-(n77_s10_I1 (2 * (r * h) * s) / (2 * h * s))) ≤
    Real.exp (-((s / 2 * (r * h) ^ 2 + n77_s10_I1 (2 * (r * h) * s) / (4 * s)) / h)) ^ 2 := by
  rw [← Real.exp_add, show ∀ y, Real.exp y ^ 2 = Real.exp (y + y) from fun y ↦ by
    rw [sq, Real.exp_add], Real.exp_le_exp]
  set I := n77_s10_I1 (2 * (r * h) * s)
  have e1 : -(2 * (r ^ 2 + r) * (h * s / 2)) + -(I / (2 * h * s)) =
      -(r ^ 2 * h * s) - r * h * s - I / (2 * h * s) := by ring
  have e2 : -((s / 2 * (r * h) ^ 2 + I / (4 * s)) / h) +
      -((s / 2 * (r * h) ^ 2 + I / (4 * s)) / h) = -(r ^ 2 * h * s) - I / (2 * h * s) := by
    field_simp; ring
  rw [e1, e2]
  have : 0 ≤ r * h * s := by positivity
  linarith

set_option maxHeartbeats 1600000 in
-- the two cases of the middle region in one context
/-- **The middle region on a sector.** For `0 < ε₀`, `ε_max < 90°` there are `D ≥ 0`, `δ > 0`,
`r₀ > 0` such that for `ε₀ ≤ arg x ≤ ε_max`, `0 < |x| ≤ r₀` and every `r` with
`rh ≤ π/(2cos(arg x))` (`h = 2π|x|`):
`|c_r|·|a_{−r−1}| ≤ D/√h·|exp(−i·Cl₂/t)|·(2^{−r/2} + e^{−δ/h})`. -/
theorem n77_s17_mid {ε₀ εm : ℝ} (hε₀ : 0 < ε₀) (hεm : εm < π / 2) :
    ∃ D δ r₀ : ℝ, 0 ≤ D ∧ 0 < δ ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ r : ℕ, (r : ℝ) * (2 * π * ‖x‖) ≤ π / (2 * Real.cos (arg x)) →
        ‖n74_d_c (n74_d_p x) r‖ * ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
          D / √(2 * π * ‖x‖) * ‖n74_d_fC x‖ *
            ((1 / √2) ^ r + Real.exp (-(δ / (2 * π * ‖x‖)))) := by
  have hpi := Real.pi_pos
  rcases le_or_gt εm 0 with hεm0 | hεm0
  · exact ⟨0, 1, 1, le_rfl, one_pos, one_pos, fun x _ h1 h2 ↦ absurd (h1.trans h2) (by linarith)⟩
  obtain ⟨R₁, K₂, r₁, -, -, hr₁, hS⟩ := n77_s16_sector hε₀ hεm0 hεm
  obtain ⟨C₃, r₃, hr₃, h3a⟩ := n77_s14_P389_3a
  obtain ⟨C₄, r₄, hr₄, h3b⟩ := n77_s13_P389_3b hεm0 hεm
  set ε₁ := min ε₀ 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε₀ one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  set s₀ := Real.sin ε₁ with hs₀
  have hs₀0 : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi hε₁0 (by linarith [Real.pi_gt_three])
  have hs₀1 : s₀ ≤ 1 := Real.sin_le_one _
  have hL := n74_d_L_pos
  set E₂ := 2 * (1 + 2 / n74_d_L) with hE₂
  have hE₂0 : 0 ≤ E₂ := by positivity
  set θ := Real.exp (-s₀)
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set Cc := 4 / (1 - θ) with hCc
  have hCc0 : 0 ≤ Cc := div_nonneg (by norm_num) (by linarith)
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set A₁ := π / (2 * Real.cos εm) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  set δ := min 0.6 (2 * Real.cos εm) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  set D := Cc * E₂ * (|C₃| + |C₄| * (1 + A₁)) with hD
  refine ⟨D, δ, min (min r₁ r₃) (min r₄ (1 / (2 * π))), by positivity, hδ0,
    lt_min (lt_min hr₁ hr₃) (lt_min hr₄ (by positivity)), fun x hx0 h1 h2 hx r hra ↦ ?_⟩
  have hxr₁ : ‖x‖ ≤ r₁ := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr₃ : ‖x‖ ≤ r₃ := hx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxr₄ : ‖x‖ ≤ r₄ := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxr₅ : ‖x‖ ≤ 1 / (2 * π) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ha0, him, -, hcrt, -, -, -, -⟩ := hS x hx0 h1 h2 hxr₁
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set h := 2 * π * ‖x‖ with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hxr₅; rw [hh]; linarith
  have hsqh : 0 < √h := Real.sqrt_pos.2 hh0
  have hsqh1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1
  set ε := arg x with hεdef
  set s := Real.sin ε with hsdef
  set c := Real.cos ε with hcdef
  have hεπ : ε ≤ π / 2 := by linarith
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcεm : Real.cos εm ≤ c := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) h2
  have hs₀s : s₀ ≤ s := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
    hεπ (le_trans (min_le_left _ _) h1)
  have hs0 : 0 < s := hs₀0.trans_le hs₀s
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hcdef, hsdef]; linarith [Real.sin_sq_add_cos_sq ε]
  have hre : x.re = ‖x‖ * c := by rw [hcdef, Complex.cos_arg hx0]; field_simp
  have hime : x.im = ‖x‖ * s := by rw [hsdef, Complex.sin_arg]; field_simp
  have hre0 : 0 ≤ x.re := by rw [hre]; positivity
  have hsx : s₀ * x.re ≤ x.im := by
    rw [hre, hime]
    have : s₀ * c ≤ s := by nlinarith [Real.cos_le_one ε]
    nlinarith
  have hrc : (r : ℝ) * h * c ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_right hra hc0.le
    rwa [show π / (2 * c) * c = π / 2 by field_simp] at this
  have hr2 : (2 * (r : ℝ) - 1) * (π * x.re) ≤ π / 2 := by
    rw [hre]
    have e : (2 * (r : ℝ) - 1) * (π * (‖x‖ * c)) = r * h * c - h * c / 2 := by rw [hh]; ring
    rw [e]; have : 0 ≤ h * c := by positivity
    linarith
  obtain ⟨hc1, hc2⟩ := n77_s17_c_both him hre0 hs₀0 hs₀1 hsx hr2
  have haMN := n77_s17_a_MN him hcrt r
  set Z := ‖n74_d_fC x‖ with hZ
  have hZe : Z = Real.exp (Cl2 (π / 3) * c / h) := by rw [hZ, n74_d_fC_norm hx0]
  have hZ0 : 0 ≤ Z := norm_nonneg _
  set w := (1 / √2 : ℝ) ^ r with hw
  have hw0 : 0 ≤ w := by positivity
  set e := Real.exp (-(δ / h)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hcn := norm_nonneg (n74_d_c (n74_d_p x) r)
  have hMN0 : 0 ≤ ‖cM x (-((r : ℝ) / 2))‖ + ‖n74_d_N x (-((r : ℝ) / 2))‖ := by positivity
  have hinv : 1 ≤ 1 / √h := by rw [le_div_iff₀ hsqh]; linarith
  have ha1 : (r : ℝ) * h ≤ A₁ := hra.trans (by
    rw [hA₁]; exact div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith))
  have hra0 : 0 ≤ (r : ℝ) * h := by positivity
  have hD3 : Cc * E₂ * |C₃| ≤ D := by
    rw [hD]; have : 0 ≤ Cc * E₂ * (|C₄| * (1 + A₁)) := by positivity
    linarith [mul_add (Cc * E₂) |C₃| (|C₄| * (1 + A₁))]
  have hD4 : Cc * E₂ * (|C₄| * (1 + A₁)) ≤ D := by
    rw [hD]; have : 0 ≤ Cc * E₂ * |C₃| := by positivity
    linarith [mul_add (Cc * E₂) |C₃| (|C₄| * (1 + A₁))]
  rcases le_or_gt ε (π / 4) with h45 | h45
  · -- `ε ≤ 45°`: Lemma P389 (3a)
    have hb := h3a x hx0 ha0 h45 hxr₃ r r.cast_nonneg hra
    rw [← hεdef] at hb; rw [← hcdef, ← hh, ← hZe] at hb
    have hb' : ‖cM x (-((r : ℝ) / 2))‖ + ‖n74_d_N x (-((r : ℝ) / 2))‖ ≤ |C₃| * Z :=
      hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hZ0)
    have h1 := mul_le_mul hc1 (haMN.trans (mul_le_mul_of_nonneg_left hb' hE₂0)) (norm_nonneg _)
      (by positivity)
    refine h1.trans ?_
    have e1 : 4 / (1 - θ) * w * (E₂ * (|C₃| * Z)) = (Cc * E₂ * |C₃|) * Z * w := by
      rw [hCc]; ring
    rw [e1]
    exact n77_s17_fin1 (by positivity) hD3 hsqh hsqh1 hZ0 hw0 he0
  · -- `ε > 45°`: Lemma P389 (3b)
    have hb := h3b x hx0 h45 h2 hxr₄ r r.cast_nonneg
    rw [← hεdef] at hb; rw [← hcdef, ← hsdef, ← hh, ← hZe] at hb
    have h45s : 1 / 2 ≤ s ^ 2 := n77_s17_sin45 h45 hεπ
    set X := -(2 * Cl2 (π / 3) * c) + s * n77_s10_g (r * h / s) with hX
    have hK : C₄ / √h * (1 + r * h) ≤ |C₄| * (1 + A₁) / √h := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hsqh.le
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have hb' : ‖cM x (-((r : ℝ) / 2))‖ + ‖n74_d_N x (-((r : ℝ) / 2))‖ ≤
        |C₄| * (1 + A₁) / √h * Z * Real.exp (max 0 X / h) := by
      refine hb.trans ?_
      have := Real.exp_pos (max 0 X / h)
      gcongr
    rcases le_or_gt X 0 with hX0 | hX0
    · rw [max_eq_left hX0, zero_div, Real.exp_zero, mul_one] at hb'
      have h1 := mul_le_mul hc1 (haMN.trans (mul_le_mul_of_nonneg_left hb' hE₂0))
        (norm_nonneg _) (by positivity)
      refine h1.trans ?_
      have e1 : 4 / (1 - θ) * w * (E₂ * (|C₄| * (1 + A₁) / √h * Z)) =
          (Cc * E₂ * (|C₄| * (1 + A₁))) / √h * Z * w := by rw [hCc]; ring
      rw [e1]
      exact n77_s17_fin2 (by positivity) hD4 hsqh hZ0 hw0 (le_add_of_nonneg_right he0)
    · rw [max_eq_right hX0.le] at hb'
      set a := (r : ℝ) * h with ha
      set Y := Real.exp (-((s / 2 * a ^ 2 + n77_s10_I1 (2 * a * s) / (4 * s)) / h)) with hY
      have hY0 : 0 ≤ Y := (Real.exp_pos _).le
      have hT : 4 * π * x.im = 2 * h * s := by rw [hime, hh]; ring
      have hrT : (r : ℝ) * (4 * π * x.im) = 2 * a * s := by rw [hT, ha]; ring
      rw [hrT, hT] at hc2
      have hYsq : Real.exp (-(2 * (r ^ 2 + r) * (π * x.im))) *
          Real.exp (-(n77_s10_I1 (2 * a * s) / (2 * h * s))) ≤ Y ^ 2 := by
        have hpx : π * x.im = h * s / 2 := by rw [hime, hh]; ring
        rw [hpx]
        exact n77_s17_Ysq hh0 hs0 r.cast_nonneg
      have hcY : ‖n74_d_c (n74_d_p x) r‖ ≤ 4 / (1 - θ) * Y := by
        have := hc2.trans (mul_le_mul_of_nonneg_left hYsq (sq_nonneg _))
        rw [← mul_pow] at this
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by rw [← hCc]; positivity)
          two_ne_zero).1 this
      have hXl := n77_s17_X_le hs0 hs1 h45s hcs hc0.le hcεm (min_le_left _ _)
        (min_le_right _ _) hra0
      have hYX : Y * Real.exp (X / h) ≤ e := by
        rw [hY, he, ← Real.exp_add, Real.exp_le_exp]
        have e2 : -((s / 2 * a ^ 2 + n77_s10_I1 (2 * a * s) / (4 * s)) / h) + X / h =
            (X - (s / 2 * a ^ 2 + n77_s10_I1 (2 * a * s) / (4 * s))) / h := by ring
        rw [e2, ← neg_div]
        exact div_le_div_of_nonneg_right (by rw [hX]; linarith) hh0.le
      have h1 := mul_le_mul hcY (haMN.trans (mul_le_mul_of_nonneg_left hb' hE₂0))
        (norm_nonneg _) (by rw [← hCc]; positivity)
      refine h1.trans ?_
      have e1 : 4 / (1 - θ) * Y * (E₂ * (|C₄| * (1 + A₁) / √h * Z * Real.exp (X / h))) =
          (Cc * E₂ * (|C₄| * (1 + A₁))) / √h * Z * (Y * Real.exp (X / h)) := by rw [hCc]; ring
      rw [e1]
      exact n77_s17_fin2 (by positivity) hD4 hsqh hZ0 (by positivity)
        (hYX.trans (le_add_of_nonneg_left hw0))

end MockTheta.N77
