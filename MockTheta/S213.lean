module

public import MockTheta.LemmaP252f
import Mathlib.Tactic

/-!
# v213 Lemma P253: the dictionary between Lemmas P251 and P252

With `A = ½`, `B = ¼` and the parameter `w₀ ∈ (0, 1)` of `LemmaP251` / `LemmaP252*`
(`s = w₀/√(1 − w₀)`, `sW`): the maximum `X` of `Ψ` is `1 − w₀` (the only solution in `(0, 1)` of
`1 − X = s·X^{1/2}`), `μ* = 2L`, `y = 1/y₀`, `Ψ(μ*) = L² + Li₂(w₀)` (Euler's reflection formula,
`Li2R_reflection`), and the constant `K` of Lemma P252 is
`X^B(X + A(1 − X))^{−1/2} = (1 − w₀)^{1/4}(1 − w₀/2)^{−1/2}`. The map `s ↦ y₀` (through the root
`w₀` of `w₀² = s²(1 − w₀)`) is an increasing bijection from `(0, 1]` onto `(0, φ]`, with inverse
`y ↦ y/√(1 + y)`.
-/

@[expose] public section

open Complex Real Set

namespace MockTheta.V213.P253

open MockTheta.V213.P251 MockTheta.V213.P252

variable {w0 : ℝ}

lemma rk_exp_LL (hw1 : w0 < 1) : Real.exp (LL w0) = (√(1 - w0))⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith), ← Real.exp_neg, LL]
  congr 1; ring

lemma rk_sqrt_pos (hw1 : w0 < 1) : 0 < √(1 - w0) := Real.sqrt_pos.2 (by linarith)

lemma rk_sW_mul (hw1 : w0 < 1) : sW w0 * √(1 - w0) = w0 := by
  rw [sW, rk_exp_LL hw1, mul_assoc, inv_mul_cancel₀ (rk_sqrt_pos hw1).ne', mul_one]

lemma rk_sW_pos (hw : 0 < w0) : 0 < sW w0 := mul_pos hw (Real.exp_pos _)

/-- `X = 1 − w₀` is the only `X ∈ (0, 1)` with `1 − X = s·X^{1/2}`. -/
lemma rk_X_unique (hw : 0 < w0) (hw1 : w0 < 1) {X : ℝ} (hX : 0 < X)
    (h : 1 - X = sW w0 * √X) : X = 1 - w0 := by
  set u := √X with hu
  set u0 := √(1 - w0) with hu0
  set s := sW w0
  have a : u ^ 2 = X := Real.sq_sqrt hX.le
  have c : u0 ^ 2 = 1 - w0 := Real.sq_sqrt (by linarith)
  have d : s * u0 = w0 := rk_sW_mul hw1
  have e : (u - u0) * (u + u0 + s) = 0 := by linear_combination a - h - c - d
  have hpos : 0 < u + u0 + s := by
    have := Real.sqrt_nonneg X; have := rk_sqrt_pos hw1; have := rk_sW_pos hw
    linarith
  have : u = u0 := by
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · linarith
  rw [← a, ← c, this]

lemma rk_Pst (hw : 0 < w0) (hw1 : w0 < 1) : Pst w0 = LL w0 ^ 2 + V189.Li2R w0 := by
  have hr := MockTheta.V189.Li2R_reflection hw hw1
  have hl : Real.log (1 - w0) = -2 * LL w0 := by rw [LL]; ring
  rw [Pst, PsiR, exp_neg_μs hw1, ls_eq hw, μs]
  rw [hl] at hr
  linear_combination -hr

lemma rk_Kq (hw : 0 < w0) (hw1 : w0 < 1) :
    Kq w0 = (((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
  have h1 : (1 : ℂ) - x0c w0 * cexp (-0) = (w0 : ℂ) := by rw [x0c]; push_cast; simp
  have hg : gA w0 0 = ((-μs w0 / 4 - Real.log w0 / 2 : ℝ) : ℂ) := by
    rw [gA, h1, ← Complex.ofReal_log hw.le]; push_cast; ring
  rw [Kq, hg, ← Complex.ofReal_exp, ← Complex.ofReal_div]
  congr 1
  have hD : Dr w0 = (1 - w0 / 2) / w0 := by rw [Dr]; field_simp; ring
  have hμ : μs w0 = -Real.log (1 - w0) := by rw [μs, LL]; ring
  rw [hD, Real.sqrt_div' _ hw.le, hμ]
  have e1 : (1 - w0) ^ (1 / 4 : ℝ) = Real.exp (Real.log (1 - w0) / 4) := by
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  have e2 : (1 - w0 / 2) ^ (-1 / 2 : ℝ) = (√(1 - w0 / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]; norm_num
  have e3 : √w0 = Real.exp (Real.log w0 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hw]; congr 1; ring
  rw [e1, e2, e3, show -(-Real.log (1 - w0)) / 4 - Real.log w0 / 2 =
    Real.log (1 - w0) / 4 + -(Real.log w0 / 2) by ring, Real.exp_add, Real.exp_neg]
  field_simp

/-- **Lemma P253** (v213), the dictionary at `A = ½`, `B = ¼`.

[formalises: v213 Lemma P253 (the dictionary)]

Scope: the parameter is `w₀ ∈ (0, 1)` (`s = w₀/√(1 − w₀)`, `sW`, as in `LemmaP251`, which covers
every `s > 0`; the bijection part is `rk_y253_bij`, with `s` itself);
`X = e^{−μ*}` with `μ* = 2L` (`μs`, by definition); `y = yS w₀`, `Ψ(μ*) = Pst w₀`, the constant
is `Kq w₀` of `lemmaP252_half`, with `X^B(X + A(1 − X))^{−1/2}` written out at `X = 1 − w₀`. -/
theorem lemmaP253 (hw : 0 < w0) (hw1 : w0 < 1) :
    Real.exp (-μs w0) = 1 - w0 ∧ 1 - (1 - w0) = sW w0 * √(1 - w0) ∧
    (∀ X : ℝ, 0 < X → 1 - X = sW w0 * √X → X = 1 - w0) ∧
    μs w0 = 2 * LL w0 ∧
    yS w0 = ((1 / (w0 / (1 - w0)) : ℝ) : ℂ) ∧
    Pst w0 = LL w0 ^ 2 + V189.Li2R w0 ∧
    Kq w0 = (((1 - w0) ^ (1 / 4 : ℝ) * ((1 - w0) + 1 / 2 * (1 - (1 - w0))) ^ (-1 / 2 : ℝ) : ℝ) :
      ℂ) ∧
    Kq w0 = (((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
  refine ⟨exp_neg_μs hw1, by rw [rk_sW_mul hw1]; ring, fun X hX h ↦ rk_X_unique hw hw1 hX h,
    rfl, ?_, rk_Pst hw hw1, ?_, rk_Kq hw hw1⟩
  · have hw' : (w0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
    have : (1 - w0 : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 (by linarith)
    rw [yS, x0c]; push_cast; field_simp; simp [hw']
  · rw [rk_Kq hw hw1]; congr 3; ring

/-! ## The map `s ↦ y₀` -/

/-- The root `w₀ ∈ (0, 1)` of `w₀² = s²(1 − w₀)`. -/
noncomputable def rk_w253 (s : ℝ) : ℝ := (s * √(s ^ 2 + 4) - s ^ 2) / 2

/-- `y₀ = w₀/(1 − w₀)` as a function of `s`. -/
noncomputable def rk_y253 (s : ℝ) : ℝ := rk_w253 s / (1 - rk_w253 s)

/-- The inverse map `y ↦ y/√(1 + y)`. -/
noncomputable def rk_g253 (y : ℝ) : ℝ := y / √(1 + y)

lemma rk_w253_spec {s : ℝ} (hs : 0 < s) :
    0 < rk_w253 s ∧ rk_w253 s < 1 ∧ rk_w253 s ^ 2 = s ^ 2 * (1 - rk_w253 s) := by
  set r := √(s ^ 2 + 4)
  have hr : r ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : s < r := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold rk_w253; nlinarith
  · unfold rk_w253
    have : s * r < s ^ 2 + 2 := by nlinarith [mul_pos hs hs]
    linarith
  · unfold rk_w253; linear_combination (s ^ 2 / 4) * hr

lemma rk_w253_unique {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (h : w ^ 2 = s ^ 2 * (1 - w)) :
    w = rk_w253 s := by
  obtain ⟨h0, -, h2⟩ := rk_w253_spec hs
  have e : (w - rk_w253 s) * (w + rk_w253 s + s ^ 2) = 0 := by linear_combination h - h2
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · nlinarith

lemma rk_sW_w253 {s : ℝ} (hs : 0 < s) : sW (rk_w253 s) = s := by
  obtain ⟨h0, h1, h2⟩ := rk_w253_spec hs
  set w := rk_w253 s
  have hq := rk_sqrt_pos h1
  have hsq : √(1 - w) ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
  have e : (w - s * √(1 - w)) * (w + s * √(1 - w)) = 0 := by linear_combination h2 - s ^ 2 * hsq
  have hw : w = s * √(1 - w) := by
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · nlinarith [mul_pos hs hq]
  exact mul_right_cancel₀ hq.ne' ((rk_sW_mul h1).trans hw)

lemma rk_y253_pos {s : ℝ} (hs : 0 < s) : 0 < rk_y253 s := by
  obtain ⟨h0, h1, -⟩ := rk_w253_spec hs
  exact div_pos h0 (by linarith)

lemma rk_g_y253 {s : ℝ} (hs : 0 < s) : rk_g253 (rk_y253 s) = s := by
  obtain ⟨h0, h1, -⟩ := rk_w253_spec hs
  have hsw := rk_sW_w253 hs
  set w := rk_w253 s
  have h1' : 0 < 1 - w := by linarith
  have e : 1 + w / (1 - w) = (1 - w)⁻¹ := by field_simp; ring
  have hs' : s * √(1 - w) = w := hsw ▸ rk_sW_mul h1
  rw [rk_g253, rk_y253, e, Real.sqrt_inv, div_inv_eq_mul, div_mul_eq_mul_div,
    div_eq_iff h1'.ne']
  have hsq : √(1 - w) ^ 2 = 1 - w := Real.sq_sqrt h1'.le
  linear_combination (-√(1 - w)) * hs' + s * hsq

lemma rk_y253_g {y : ℝ} (hy : 0 < y) : rk_y253 (rk_g253 y) = y := by
  have hg : 0 < rk_g253 y := div_pos hy (Real.sqrt_pos.2 (by linarith))
  have hsq : √(1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hw : y / (1 + y) = rk_w253 (rk_g253 y) := by
    refine rk_w253_unique hg (div_pos hy (by linarith)) ?_
    rw [rk_g253]
    simp only [div_pow]
    rw [hsq]
    field_simp; ring
  rw [rk_y253, ← hw]
  field_simp; ring

lemma rk_g253_strictMonoOn : StrictMonoOn rk_g253 (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hA : rk_g253 a = √(a ^ 2 / (1 + a)) := by
    rw [rk_g253, Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ 1 + a), Real.sqrt_sq ha.le]
  have hB : rk_g253 b = √(b ^ 2 / (1 + b)) := by
    rw [rk_g253, Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ 1 + b), Real.sqrt_sq hb.le]
  rw [hA, hB]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos ha hb, mul_pos (sub_pos.2 hab) (mul_pos ha hb)]

lemma rk_g253_gold : rk_g253 goldenRatio = 1 := by
  have h : 1 + goldenRatio = goldenRatio ^ 2 := by rw [goldenRatio_sq]; ring
  rw [rk_g253, h, Real.sqrt_sq goldenRatio_pos.le, div_self goldenRatio_pos.ne']

/-- **Lemma P253** (v213), last part: `s ↦ y₀` is an increasing bijection from `(0, 1]` onto
`(0, φ]`; `w₀` (`rk_w253 s`) is the root in `(0, 1)` of `w₀² = s²(1 − w₀)`, with
`s = w₀/√(1 − w₀)` (`sW`), and the inverse is `y ↦ y/√(1 + y)`.

[formalises: v213 Lemma P253 (the map s ↦ y₀)]

Scope: `y₀ = w₀/(1 − w₀)` (`rk_y253`) as a function of `s` through the explicit root
`w₀ = (s√(s² + 4) − s²)/2`, whose uniqueness is `rk_w253_unique`. -/
theorem rk_y253_bij : StrictMonoOn rk_y253 (Ioc 0 1) ∧ BijOn rk_y253 (Ioc 0 1) (Ioc 0 goldenRatio) ∧
    (∀ s ∈ Ioc (0 : ℝ) 1, rk_g253 (rk_y253 s) = s) ∧ (∀ s > (0 : ℝ), sW (rk_w253 s) = s) := by
  have hmono : StrictMonoOn rk_y253 (Ioc 0 1) := by
    intro a ha b hb hab
    by_contra hc
    have hle := rk_g253_strictMonoOn.le_iff_le (rk_y253_pos hb.1) (rk_y253_pos ha.1) |>.2
      (not_lt.1 hc)
    rw [rk_g_y253 ha.1, rk_g_y253 hb.1] at hle
    linarith
  refine ⟨hmono, ⟨fun s hs ↦ ⟨rk_y253_pos hs.1, ?_⟩, hmono.injOn, fun y hy ↦ ?_⟩,
    fun s hs ↦ rk_g_y253 hs.1, fun s hs ↦ rk_sW_w253 hs⟩
  · by_contra hc
    have := rk_g253_strictMonoOn (mem_Ioi.2 goldenRatio_pos) (mem_Ioi.2 (rk_y253_pos hs.1))
      (not_le.1 hc)
    rw [rk_g253_gold, rk_g_y253 hs.1] at this
    linarith [hs.2]
  · have hg : 0 < rk_g253 y := div_pos hy.1 (Real.sqrt_pos.2 (by linarith [hy.1]))
    have hle : rk_g253 y ≤ 1 := by
      rw [← rk_g253_gold]
      exact rk_g253_strictMonoOn.le_iff_le hy.1 goldenRatio_pos |>.2 hy.2
    exact ⟨rk_g253 y, ⟨hg, hle⟩, rk_y253_g hy.1⟩

/-- **Lemma P253** (v213), whole: the dictionary (`lemmaP253`) and the map `s ↦ y₀`
(`rk_y253_bij`).

[formalises: v213 Lemma P253]

Scope: as in `lemmaP253` and `rk_y253_bij`; `y₀ = w₀/(1 − w₀)` for the parameter `w₀` of the
first part, and `w₀ = rk_w253 s` for the second. -/
theorem lemmaP253_whole :
    (∀ w0 : ℝ, 0 < w0 → w0 < 1 →
      Real.exp (-μs w0) = 1 - w0 ∧ 1 - (1 - w0) = sW w0 * √(1 - w0) ∧
      (∀ X : ℝ, 0 < X → 1 - X = sW w0 * √X → X = 1 - w0) ∧
      μs w0 = 2 * LL w0 ∧
      yS w0 = ((1 / (w0 / (1 - w0)) : ℝ) : ℂ) ∧
      Pst w0 = LL w0 ^ 2 + V189.Li2R w0 ∧
      Kq w0 = (((1 - w0) ^ (1 / 4 : ℝ) * ((1 - w0) + 1 / 2 * (1 - (1 - w0))) ^ (-1 / 2 : ℝ) :
        ℝ) : ℂ) ∧
      Kq w0 = (((1 - w0) ^ (1 / 4 : ℝ) * (1 - w0 / 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) ∧
    StrictMonoOn rk_y253 (Ioc 0 1) ∧ BijOn rk_y253 (Ioc 0 1) (Ioc 0 goldenRatio) ∧
    (∀ s ∈ Ioc (0 : ℝ) 1, rk_g253 (rk_y253 s) = s) ∧ (∀ s > (0 : ℝ), sW (rk_w253 s) = s) :=
  ⟨fun _ hw hw1 ↦ lemmaP253 hw hw1, rk_y253_bij⟩

end MockTheta.V213.P253
