module

public import MockTheta.N48Base
import Mathlib.Tactic

/-!
# The exponents `Φ⁽⁴⁾ = Φ^{(2)}_i` and `Φ⁽³⁾_κ` (v215 Lemma P258, v216 Lemma P262)

`Φ^{(N)}_κ(u) = −u²/2 + Li₂(κe^{iNu})/(2N²)` (`n48_Phi`) is `Φ_κ(Nu)/N²` with
`Φ_κ(u) = −u²/2 + Li₂(κe^{iu})/2` (`n48_bPhi_scale`); for `κ = i` this is `Φ_i = PhiI`, for
`κ = 1` it is `Φ₁ = V210.Phi`. So Lemma P187 of v189 at the argument `Nu`, divided by `N²`, gives
Lemma P258 of v215 (`N = 2`, `κ = i`) and Lemma P262 of v216 (`N = 3`, `κ = i` and `κ = 1`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189

/-! ### Scaling -/

/-- `Φ^{(N)}_κ(u) = (−(Nu)²/2 + Li₂(κe^{i(Nu)})/2)/N²`. -/
lemma n48_bPhi_scale {N : ℕ} (hN : N ≠ 0) (κ u : ℂ) :
    n48_Phi N κ u = (-(N * u) ^ 2 / 2 + V210.Li2 (κ * cexp (I * (N * u))) / 2) / N ^ 2 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [n48_Phi, show I * N * u = I * (N * u) by ring]
  field_simp

/-- `Φ^{(N)}_i(u) = Φ_i(Nu)/N²`. -/
lemma n48_bPhi_I {N : ℕ} (hN : N ≠ 0) (u : ℂ) : n48_Phi N I u = PhiI (N * u) / N ^ 2 := by
  rw [n48_bPhi_scale hN, PhiI]

/-- `Φ^{(N)}_1(u) = Φ₁(Nu)/N²`. -/
lemma n48_bPhi_one {N : ℕ} (hN : N ≠ 0) (u : ℂ) :
    n48_Phi N 1 u = V210.Phi (N * u) / N ^ 2 := by
  rw [n48_bPhi_scale hN, V210.Phi, one_mul]

lemma n48_bPhi_I2 (u : ℂ) : n48_Phi 2 I u = PhiI (2 * u) / 4 := by
  rw [n48_bPhi_I two_ne_zero]; norm_num

lemma n48_bPhi_I3 (u : ℂ) : n48_Phi 3 I u = PhiI (3 * u) / 9 := by
  rw [n48_bPhi_I three_ne_zero]; norm_num

lemma n48_bPhi_one3 (u : ℂ) : n48_Phi 3 1 u = V210.Phi (3 * u) / 9 := by
  rw [n48_bPhi_one three_ne_zero]; norm_num

lemma n48_bPhi_I2_real (u : ℝ) : n48_Phi 2 I u = PhiI ((2 * u : ℝ) : ℂ) / 4 := by
  rw [n48_bPhi_I2]; push_cast; rfl

lemma n48_bPhi_I3_real (u : ℝ) : n48_Phi 3 I u = PhiI ((3 * u : ℝ) : ℂ) / 9 := by
  rw [n48_bPhi_I3]; push_cast; rfl

lemma n48_bPhi_one3_real (u : ℝ) : n48_Phi 3 1 u = V210.Phi ((3 * u : ℝ) : ℂ) / 9 := by
  rw [n48_bPhi_one3]; push_cast; rfl

/-! ### Lemma P258 of v215 -/

/-- **Lemma P258 (a)** of v215: for real `u`, `Re Φ⁽⁴⁾(u) ≤ −(3/8)(u + π/12)²` with equality for
`−π/4 ≤ u ≤ 3π/4`, `Im Φ⁽⁴⁾(u) = Cl₂(2u + π/2)/8`, `|Im Φ⁽⁴⁾(u)| ≤ V/8`; `Φ⁽⁴⁾(−π/12) = iV/8`,
`Φ⁽⁴⁾′(−π/12) = 0`, `Φ⁽⁴⁾″(−π/12) = −(√3/2)e^{iπ/6}`.

[formalises: v215 Lemma P258 (a)]

Scope: `Φ⁽⁴⁾(u) = −u²/2 + Li₂(i·e^{2iu})/8` is `n48_Phi 2 I` (the series of `Li₂`), which is
`¼Φ_i(2u)` (`n48_bPhi_I2`, `PhiI`). `V = Cl₂(π/3)` (`Vcl`), `Cl2` the series. The value at
`−π/12` is for `n48_Phi 2 I` itself; for the derivatives, which need a neighbourhood, `Φ⁽⁴⁾` is
continued as `¼Φ_i(2u)` with the analytic continuation of `Li₂` (`PhiIc`, equal to `n48_Phi 2 I`
for `Im u ≥ 0` where `i·e^{2iu} ≠ 1`): `Φ⁽⁴⁾′(−π/12) = 0` is a `HasDerivAt` of `u ↦ PhiIc(2u)/4`,
and `Φ⁽⁴⁾″(−π/12)` a `HasDerivAt` of `u ↦ Φ_i′(2u)/2` with the explicit
`Φ_i′(u) = −u − (i/2)·log(1 − i·e^{iu})` (`PhiI'`), as in `lemmaP187_a`. -/
theorem n48_P258a :
    (∀ u : ℝ, (n48_Phi 2 I u).re ≤ -(3 / 8) * (u + π / 12) ^ 2) ∧
    (∀ u : ℝ, -(π / 4) ≤ u → u ≤ 3 * π / 4 →
      (n48_Phi 2 I u).re = -(3 / 8) * (u + π / 12) ^ 2) ∧
    (∀ u : ℝ, (n48_Phi 2 I u).im = Cl2 (2 * u + π / 2) / 8 ∧
      |(n48_Phi 2 I u).im| ≤ V210.Vcl / 8) ∧
    n48_Phi 2 I ((-(π / 12) : ℝ) : ℂ) = V210.Vcl / 8 * I ∧
    (∀ u : ℂ, 0 ≤ u.im → I * cexp (I * (2 * u)) ≠ 1 → PhiIc (2 * u) / 4 = n48_Phi 2 I u) ∧
    HasDerivAt (fun u ↦ PhiIc (2 * u) / 4) 0 ((-(π / 12) : ℝ) : ℂ) ∧
    HasDerivAt (fun u ↦ PhiI' (2 * u) / 2) (-(√3 / 2 : ℝ) * cexp (((π / 6 : ℝ) : ℂ) * I))
      ((-(π / 12) : ℝ) : ℂ) := by
  obtain ⟨hre, heq, him, hval, hd1, hd2⟩ := lemmaP187_a
  have e2 : (2 : ℂ) * ((-(π / 12) : ℝ) : ℂ) = ((-(π / 6) : ℝ) : ℂ) := by push_cast; ring
  have hre4 : ∀ u : ℝ, (n48_Phi 2 I u).re = (PhiI ((2 * u : ℝ) : ℂ)).re / 4 := fun u ↦ by
    rw [n48_bPhi_I2_real, Complex.div_ofNat_re]
  have him4 : ∀ u : ℝ, (n48_Phi 2 I u).im = (PhiI ((2 * u : ℝ) : ℂ)).im / 4 := fun u ↦ by
    rw [n48_bPhi_I2_real, Complex.div_ofNat_im]
  refine ⟨fun u ↦ ?_, fun u h1 h2 ↦ ?_, fun u ↦ ?_, ?_, fun u hu h1 ↦ ?_, ?_, ?_⟩
  · rw [hre4]; have := hre (2 * u); nlinarith
  · rw [hre4, heq (2 * u) (by linarith) (by linarith)]; ring
  · obtain ⟨h1, h2⟩ := him (2 * u)
    rw [him4, h1]
    refine ⟨by ring, ?_⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := V210.Vcl_ge
    rw [h1] at h2
    rw [abs_div, abs_two] at h2
    have h3 : |Cl2 (2 * u + π / 2)| ≤ V210.Vcl := by linarith
    calc |Cl2 (2 * u + π / 2) / 2| / 4 = |Cl2 (2 * u + π / 2)| / 8 := by
          rw [abs_div, abs_two]; ring
      _ ≤ V210.Vcl / 8 := by linarith
  · rw [n48_bPhi_I2, e2, ← PhiIc_eq (by simp), hval]
    · ring
    · rw [w0_eq]; exact exp_ne_one (by positivity) (by linarith [Real.pi_pos])
  · rw [n48_bPhi_I2, PhiIc_eq (by simp only [mul_im]; simp; linarith) h1]
  · rw [← e2] at hd1
    refine ((hd1.comp _ ((hasDerivAt_id _).const_mul 2)).div_const 4).congr_deriv ?_
    simp
  · rw [← e2] at hd2
    refine ((hd2.comp _ ((hasDerivAt_id _).const_mul 2)).div_const 2).congr_deriv ?_
    simp only [mul_one]; ring

/-- **Lemma P258 (b)** of v215: for real `u` and `0 ≤ s ≤ λ = √15`,
`Re Φ⁽⁴⁾(u) − s·Im Φ⁽⁴⁾(u) ≤ (1 + s²)·V/32`.

[formalises: v215 Lemma P258 (b)]

Scope: `Φ⁽⁴⁾ = n48_Phi 2 I` (the series of `Li₂`), `V = Cl₂(π/3)` (`Vcl`); from `lemmaP187_b` at
`2u`, divided by 4. -/
theorem n48_P258b : ∀ u s : ℝ, 0 ≤ s → s ≤ √15 →
    (n48_Phi 2 I u).re - s * (n48_Phi 2 I u).im ≤ (1 + s ^ 2) * V210.Vcl / 32 := by
  intro u s h0 h1
  have := lemmaP187_b (2 * u) s h0 h1
  rw [n48_bPhi_I2_real, Complex.div_ofNat_re, Complex.div_ofNat_im]
  linarith

/-- **Lemma P258** of v215, whole.

[formalises: v215 Lemma P258]

Scope: the conjunction of `n48_P258a` and `n48_P258b`; see their scope lines. -/
theorem n48_P258 : type_of% n48_P258a ∧ type_of% n48_P258b := ⟨n48_P258a, n48_P258b⟩

/-! ### Lemma P262 of v216 -/

/-- **Lemma P262 (a)** of v216: for real `u`, `Re Φ⁽³⁾_i(u) ≤ −(3/8)(u + π/18)²` with equality for
`−π/6 ≤ u ≤ π/2`, `Im Φ⁽³⁾_i(u) = Cl₂(3u + π/2)/18`, `|Im Φ⁽³⁾_i(u)| ≤ V/18`;
`Φ⁽³⁾_i(−π/18) = iV/18`, `(Φ⁽³⁾_i)′(−π/18) = 0`, `(Φ⁽³⁾_i)″(−π/18) = −(√3/2)e^{iπ/6}`; for
`0 ≤ s ≤ λ`: `Re Φ⁽³⁾_i(u) − s·Im Φ⁽³⁾_i(u) ≤ (1 + s²)·V/72`.

[formalises: v216 Lemma P262 (a)]

Scope: `Φ⁽³⁾_i(u) = −u²/2 + Li₂(i·e^{3iu})/18` is `n48_Phi 3 I` (the series of `Li₂`), equal to
`Φ_i(3u)/9` (`n48_bPhi_I3`, `PhiI`); `V = Cl₂(π/3)` (`Vcl`), `λ = √15`. The text states only
`Im Φ⁽³⁾_i ≤ V/18`; the absolute value is proved. The derivatives are stated, as in
`lemmaP187_a`, for the continuation `u ↦ PhiIc(3u)/9` (equal to `n48_Phi 3 I` for `Im u ≥ 0` where
`i·e^{3iu} ≠ 1`) and for `u ↦ Φ_i′(3u)/3` with the explicit `Φ_i′` (`PhiI'`). -/
theorem n48_P262a :
    (∀ u : ℝ, (n48_Phi 3 I u).re ≤ -(3 / 8) * (u + π / 18) ^ 2) ∧
    (∀ u : ℝ, -(π / 6) ≤ u → u ≤ π / 2 →
      (n48_Phi 3 I u).re = -(3 / 8) * (u + π / 18) ^ 2) ∧
    (∀ u : ℝ, (n48_Phi 3 I u).im = Cl2 (3 * u + π / 2) / 18 ∧
      |(n48_Phi 3 I u).im| ≤ V210.Vcl / 18) ∧
    n48_Phi 3 I ((-(π / 18) : ℝ) : ℂ) = V210.Vcl / 18 * I ∧
    (∀ u : ℂ, 0 ≤ u.im → I * cexp (I * (3 * u)) ≠ 1 → PhiIc (3 * u) / 9 = n48_Phi 3 I u) ∧
    HasDerivAt (fun u ↦ PhiIc (3 * u) / 9) 0 ((-(π / 18) : ℝ) : ℂ) ∧
    HasDerivAt (fun u ↦ PhiI' (3 * u) / 3) (-(√3 / 2 : ℝ) * cexp (((π / 6 : ℝ) : ℂ) * I))
      ((-(π / 18) : ℝ) : ℂ) ∧
    (∀ u s : ℝ, 0 ≤ s → s ≤ √15 →
      (n48_Phi 3 I u).re - s * (n48_Phi 3 I u).im ≤ (1 + s ^ 2) * V210.Vcl / 72) := by
  obtain ⟨hre, heq, him, hval, hd1, hd2⟩ := lemmaP187_a
  have e3 : (3 : ℂ) * ((-(π / 18) : ℝ) : ℂ) = ((-(π / 6) : ℝ) : ℂ) := by push_cast; ring
  have hre9 : ∀ u : ℝ, (n48_Phi 3 I u).re = (PhiI ((3 * u : ℝ) : ℂ)).re / 9 := fun u ↦ by
    rw [n48_bPhi_I3_real, Complex.div_ofNat_re]
  have him9 : ∀ u : ℝ, (n48_Phi 3 I u).im = (PhiI ((3 * u : ℝ) : ℂ)).im / 9 := fun u ↦ by
    rw [n48_bPhi_I3_real, Complex.div_ofNat_im]
  refine ⟨fun u ↦ ?_, fun u h1 h2 ↦ ?_, fun u ↦ ?_, ?_, fun u hu h1 ↦ ?_, ?_, ?_,
    fun u s h0 h1 ↦ ?_⟩
  · rw [hre9]; have := hre (3 * u); nlinarith
  · rw [hre9, heq (3 * u) (by linarith) (by linarith)]; ring
  · obtain ⟨h1, h2⟩ := him (3 * u)
    rw [him9, h1]
    refine ⟨by ring, ?_⟩
    have := V210.Vcl_ge
    rw [h1, abs_div, abs_two] at h2
    have h3 : |Cl2 (3 * u + π / 2)| ≤ V210.Vcl := by linarith
    calc |Cl2 (3 * u + π / 2) / 2 / 9| = |Cl2 (3 * u + π / 2)| / 18 := by
          rw [abs_div, abs_div, abs_two]; norm_num; ring
      _ ≤ V210.Vcl / 18 := by linarith
  · rw [n48_bPhi_I3, e3, ← PhiIc_eq (by simp), hval]
    · ring
    · rw [w0_eq]; exact exp_ne_one (by positivity) (by linarith [Real.pi_pos])
  · rw [n48_bPhi_I3, PhiIc_eq (by simp only [mul_im]; simp; linarith) h1]
  · rw [← e3] at hd1
    refine ((hd1.comp _ ((hasDerivAt_id _).const_mul 3)).div_const 9).congr_deriv ?_
    simp
  · rw [← e3] at hd2
    refine ((hd2.comp _ ((hasDerivAt_id _).const_mul 3)).div_const 3).congr_deriv ?_
    simp only [mul_one]; ring
  · have := lemmaP187_b (3 * u) s h0 h1
    rw [hre9, him9]
    linarith

/-- `F(s, v) = Re Φ⁽³⁾₁(v + iL/3) − s·Im Φ⁽³⁾₁(v + iL/3)` is `F(s, 3v)/9` of v189. -/
lemma n48_bF_eq (s v : ℝ) :
    (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).re -
      s * (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).im = Fc s (3 * v) / 9 := by
  have e : (3 : ℂ) * (v + (Real.log Real.goldenRatio / 3 : ℝ) * I) =
      ((3 * v : ℝ) : ℂ) + (Real.log Real.goldenRatio : ℂ) * I := by push_cast; ring
  rw [n48_bPhi_one3, e, Complex.div_ofNat_re, Complex.div_ofNat_im, Fc]
  ring

/-- **Lemma P262 (b)** of v216: for real `v` and `|s| ≤ 1`, with
`F = Re Φ⁽³⁾₁(v + iL/3) − s·Im Φ⁽³⁾₁(v + iL/3)`: `F ≤ π²/180 − 0.14v²` for `|v| ≤ 1/3`,
`F ≤ π²/180 − 0.026` for `1/3 ≤ |v| ≤ 1`, `F ≤ π²/180 − v²/4` for `|v| ≥ 1`;
`Φ⁽³⁾₁(iL/3) = π²/180`, `(Φ⁽³⁾₁)′(iL/3) = 0`, `(Φ⁽³⁾₁)″(iL/3) = −(1 + φ/2)`.

[formalises: v216 Lemma P262 (b)]

Scope: `Φ⁽³⁾₁(u) = −u²/2 + Li₂(e^{3iu})/18` is `n48_Phi 3 1` (the series of `Li₂`), equal to
`Φ₁(3u)/9` for all complex `u` (`n48_bPhi_one3`, `V210.Phi`); `L = log φ`. From `lemmaP187_c` at
`3v` (`F(s, v) = Fc s (3v)/9`, `n48_bF_eq`). The first derivative is a `HasDerivAt` of
`n48_Phi 3 1` itself (the series is holomorphic for `Im u > 0`), the second one a `HasDerivAt` of
`u ↦ Φ₁′(3u)/3` with the explicit `Φ₁′(u) = −u − (i/2)·log(1 − e^{iu})` (`Phi1'`). -/
theorem n48_P262b :
    (∀ s : ℝ, |s| ≤ 1 →
      (∀ v : ℝ, |v| ≤ 1 / 3 →
        (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).re -
          s * (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).im ≤
          π ^ 2 / 180 - 0.14 * v ^ 2) ∧
      (∀ v : ℝ, 1 / 3 ≤ |v| → |v| ≤ 1 →
        (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).re -
          s * (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).im ≤
          π ^ 2 / 180 - 0.026) ∧
      (∀ v : ℝ, 1 ≤ |v| →
        (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).re -
          s * (n48_Phi 3 1 (v + (Real.log Real.goldenRatio / 3 : ℝ) * I)).im ≤
          π ^ 2 / 180 - v ^ 2 / 4)) ∧
    n48_Phi 3 1 ((Real.log Real.goldenRatio / 3 : ℝ) * I) = π ^ 2 / 180 ∧
    HasDerivAt (n48_Phi 3 1) 0 ((Real.log Real.goldenRatio / 3 : ℝ) * I) ∧
    HasDerivAt (fun u ↦ Phi1' (3 * u) / 3) (-(1 + Real.goldenRatio / 2))
      ((Real.log Real.goldenRatio / 3 : ℝ) * I) := by
  obtain ⟨-, -, -, hval, hd1, hd2⟩ := lemmaP187_c (s := 0) (by simp)
  have e3 : (3 : ℂ) * ((Real.log Real.goldenRatio / 3 : ℝ) * I) =
      (Real.log Real.goldenRatio : ℂ) * I := by push_cast; ring
  have hfun : n48_Phi 3 1 = fun u ↦ V210.Phi (3 * u) / 9 := funext n48_bPhi_one3
  refine ⟨fun s hs ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := lemmaP187_c hs
    refine ⟨fun v hv ↦ ?_, fun v hv1 hv2 ↦ ?_, fun v hv ↦ ?_⟩ <;> rw [n48_bF_eq]
    · have := h1 (3 * v) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
      nlinarith
    · have := h2 (3 * v) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
      linarith
    · have := h3 (3 * v) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
      nlinarith
  · rw [n48_bPhi_one3, e3, hval]; ring
  · rw [hfun]; rw [← e3] at hd1
    refine ((hd1.comp _ ((hasDerivAt_id _).const_mul 3)).div_const 9).congr_deriv ?_
    simp
  · rw [← e3] at hd2
    refine ((hd2.comp _ ((hasDerivAt_id _).const_mul 3)).div_const 3).congr_deriv ?_
    simp only [mul_one]; ring

/-- **Lemma P262 (c)** of v216: for real `u` and `1 ≤ |s| ≤ λ`,
`Re Φ⁽³⁾₁(u) − s·Im Φ⁽³⁾₁(u) ≤ 0.483·(1 + s²)/9`; for `|u| ≥ 2π/3` and `|s| ≤ λ` the left side is
at most `−u²/4`.

[formalises: v216 Lemma P262 (c)]

Scope: `Φ⁽³⁾₁ = n48_Phi 3 1` (the series of `Li₂`), `λ = √15`; from `lemmaP187_d` at `3u`,
divided by 9. -/
theorem n48_P262c :
    (∀ u s : ℝ, 1 ≤ |s| → |s| ≤ √15 →
      (n48_Phi 3 1 u).re - s * (n48_Phi 3 1 u).im ≤ 0.483 * (1 + s ^ 2) / 9) ∧
    (∀ u s : ℝ, 2 * π / 3 ≤ |u| → |s| ≤ √15 →
      (n48_Phi 3 1 u).re - s * (n48_Phi 3 1 u).im ≤ -u ^ 2 / 4) := by
  obtain ⟨hd1, hd2⟩ := lemmaP187_d
  have e : ∀ u s : ℝ, (n48_Phi 3 1 u).re - s * (n48_Phi 3 1 u).im =
      ((V210.Phi ((3 * u : ℝ) : ℂ)).re - s * (V210.Phi ((3 * u : ℝ) : ℂ)).im) / 9 := fun u s ↦ by
    rw [n48_bPhi_one3_real, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
  refine ⟨fun u s h1 h2 ↦ ?_, fun u s h1 h2 ↦ ?_⟩
  · rw [e]; have := hd1 (3 * u) s h1 h2; linarith
  · rw [e]
    have := hd2 (3 * u) s (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith) h2
    nlinarith

/-- **Lemma P262** of v216, whole.

[formalises: v216 Lemma P262]

Scope: the conjunction of `n48_P262a`, `n48_P262b` and `n48_P262c`; see their scope lines. -/
theorem n48_P262 : type_of% n48_P262a ∧ type_of% n48_P262b ∧ type_of% n48_P262c :=
  ⟨n48_P262a, n48_P262b, n48_P262c⟩

end MockTheta.N48
