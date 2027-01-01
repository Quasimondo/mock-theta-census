module

public import QSeries.Analytic.LaplaceQuad
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# Laplace's method along a line: the Gaussian main term with error `O(T^{3/2})`

For a complex quadratic coefficient `β` (`Re β ≥ β₀ > 0`), an exponent `Ψ : ℝ → ℂ` with
`|Ψ(v) + βv²/2 − φ₃v³| ≤ C₄v⁴` on `|v| ≤ δ` and an amplitude `g` with
`|g(v) − g₀ − g₁v| ≤ Lv²` there:

* `laplace_sd_pt`: the pointwise comparison of `e^{Ψ(v)/T}g(v)` with the model
  `e^{−βv²/(2T)}(g₀ + g₁v + g₀φ₃v³/T)` on `|v| ≤ δ`, with error `T·K(1 + u⁶)e^{−β₀u²/4}`,
  `u = v/√T`;
* `integral_odd_eq_zero`: the integral of an odd function over `[−δ, δ]` vanishes;
* `laplace_local`: `|∫_{−δ}^{δ} e^{Ψ/T}g − (2πT/β)^{1/2}g₀| ≤ CT^{3/2}` for `0 < T ≤ 1`;
* `exp_neg_le_two_div_sq`: `e^{−x} ≤ 2/x²` for `x > 0`;
* `laplace_line`: the same for `∫_ℝ`, if in addition `|e^{Ψ(v)/T}g(v)| ≤ Ae^{−c₁|v|/T}` for
  `|v| ≥ δ` (the global decay of the steepest-descent contour, `(L1)` of v19 Lemma L).

The constant `C` depends only on `β₀, δ, Φ₃ ≥ |φ₃|, C₄, G₀ ≥ |g₀|, G₁ ≥ |g₁|, L` (and `A, c₁`):
it is uniform in `β`, `Ψ`, `g` and `T`, so parameters (the position `a` of a saddle, an
amplitude depending on `T`) may vary. The odd terms `g₁v` and `g₀φ₃v³/T` of the model integrate
to `0`, which gives the relative error `O(T)` (and not `O(T^{1/2})`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace QSeries.Analytic

lemma laplace_norm_gauss (β : ℂ) (v T : ℝ) :
    ‖cexp (-(β * v ^ 2) / (2 * T))‖ = Real.exp (-(β.re * v ^ 2) / (2 * T)) := by
  rw [Complex.norm_exp]; congr 1
  rw [show -(β * (v : ℂ) ^ 2) / (2 * T) = (β * ((-(v ^ 2) / (2 * T) : ℝ) : ℂ)) by
    push_cast; ring]
  rw [Complex.re_mul_ofReal]; ring

/-- **The pointwise comparison** on `|v| ≤ δ`, `s = √T ≤ 1`, `u = v/s`:
`|e^{Ψ/T}g − e^{−βv²/(2T)}(g₀ + g₁v + g₀φ₃v³/T)| ≤ s²K(1 + u⁶)e^{−β₀u²/4}`. -/
lemma laplace_sd_pt {β₀ δ K3 C₄ G0 G1 L : ℝ} (hK3 : 0 ≤ K3)
    (hK3δ : K3 * δ ≤ β₀ / 4) (hC₄ : 0 ≤ C₄) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hL : 0 ≤ L)
    {β φ₃ Ψv gv g0 g1 : ℂ} {v T s : ℝ} (hβ : β₀ ≤ β.re) (hv : |v| ≤ δ) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hs2 : s ^ 2 = T)
    (hD3 : ‖Ψv + β / 2 * v ^ 2‖ ≤ K3 * |v| ^ 3)
    (hR4 : ‖Ψv + β / 2 * v ^ 2 - φ₃ * v ^ 3‖ ≤ C₄ * v ^ 4)
    (hg0 : ‖g0‖ ≤ G0) (hg1 : ‖g1‖ ≤ G1) (hg : ‖gv - g0 - g1 * v‖ ≤ L * v ^ 2) :
    ‖cexp (Ψv / T) * gv - cexp (-(β * v ^ 2) / (2 * T)) * (g0 + g1 * v + g0 * φ₃ * v ^ 3 / T)‖ ≤
      s ^ 2 * (G0 * K3 ^ 2 + G0 * C₄ + K3 * (G1 + L) + L) * lapDom (β₀ / 4) (v / s) := by
  have hT : 0 < T := by rw [← hs2]; positivity
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set c : ℝ := β₀ / 4 with hc
  set u := v / s with hu
  set D := Ψv + β / 2 * v ^ 2 with hD
  set z := D / (T : ℂ) with hz
  set E0 := cexp (-(β * v ^ 2) / (2 * T)) with hE0
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hvu : ∀ k : ℕ, |v| ^ k = s ^ k * |u| ^ k := fun k ↦ by
    rw [hu, abs_div, abs_of_pos hs0, ← mul_pow, mul_div_cancel₀ _ hs0.ne']
  have hv2 : v ^ 2 = s ^ 2 * u ^ 2 := by rw [← sq_abs v, hvu 2, sq_abs u]
  have hv4 : v ^ 4 = s ^ 4 * u ^ 4 := by
    rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]; ring
  have hnz : ‖z‖ = ‖D‖ / T := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hz1 : ‖z‖ ≤ c * u ^ 2 := by
    rw [hnz, div_le_iff₀ hT]
    have h1 : K3 * |v| ^ 3 ≤ β₀ / 4 * v ^ 2 := by
      have : K3 * |v| ≤ β₀ / 4 := (mul_le_mul_of_nonneg_left hv hK3).trans hK3δ
      calc K3 * |v| ^ 3 = K3 * |v| * |v| ^ 2 := by ring
        _ ≤ β₀ / 4 * |v| ^ 2 := by gcongr
        _ = β₀ / 4 * v ^ 2 := by rw [sq_abs]
    have h2 : c * u ^ 2 * T = β₀ / 4 * v ^ 2 := by rw [hc, hv2, hs2]; ring
    linarith
  have hz2 : ‖z‖ ≤ K3 * s * |u| ^ 3 := by
    rw [hnz, div_le_iff₀ hT]
    calc ‖D‖ ≤ K3 * |v| ^ 3 := hD3
      _ = K3 * s * |u| ^ 3 * T := by rw [hvu, ← hs2]; ring
  have hsplit : cexp (Ψv / T) = E0 * cexp z := by
    rw [hE0, ← Complex.exp_add]; congr 1; rw [hz, hD]; field_simp; ring
  have hnE0 : ‖E0‖ ≤ Real.exp (-(2 * c) * u ^ 2) := by
    rw [hE0, laplace_norm_gauss]
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by positivity)]
    have : -(2 * c) * u ^ 2 * (2 * T) = -(β₀ * v ^ 2) := by rw [hc, hv2, hs2]; ring
    rw [this]; nlinarith [sq_nonneg v]
  have hEz : ‖E0‖ * Real.exp ‖z‖ ≤ Real.exp (-c * u ^ 2) := by
    calc ‖E0‖ * Real.exp ‖z‖ ≤ Real.exp (-(2 * c) * u ^ 2) * Real.exp (c * u ^ 2) := by
          gcongr
      _ = Real.exp (-c * u ^ 2) := by rw [← Real.exp_add]; ring_nf
  have hE2 : ‖E0‖ ≤ Real.exp (-c * u ^ 2) := by
    have := Real.one_le_exp (norm_nonneg z)
    nlinarith [norm_nonneg E0]
  -- the two exponential remainders
  have hx2 : ‖cexp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
    rwa [show cexp z - (1 + z) = cexp z - 1 - z by ring] at h
  have hx1 : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h
    exact h
  have hgg : ‖gv - g0‖ ≤ s * (G1 * |u| + L * u ^ 2) := by
    have e : gv - g0 = (gv - g0 - g1 * v) + g1 * v := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖g1‖ * |v| ≤ G1 * (s * |u|) := by
      rw [show |v| = s * |u| by simpa using hvu 1]; gcongr
    have h2 : L * v ^ 2 ≤ L * (s * u ^ 2) := by
      rw [hv2]
      apply mul_le_mul_of_nonneg_left _ hL
      have hss : s ^ 2 ≤ s := by nlinarith
      exact mul_le_mul_of_nonneg_right hss (sq_nonneg u)
    linarith
  have hR : ‖(D - φ₃ * v ^ 3) / (T : ℂ)‖ ≤ C₄ * s ^ 2 * u ^ 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, div_le_iff₀ hT]
    calc ‖D - φ₃ * v ^ 3‖ ≤ C₄ * v ^ 4 := hR4
      _ = C₄ * s ^ 2 * u ^ 4 * T := by rw [hv4, ← hs2]; ring
  have e : cexp (Ψv / T) * gv - E0 * (g0 + g1 * v + g0 * φ₃ * v ^ 3 / T) =
      E0 * ((cexp z - 1 - z) * g0) + E0 * ((D - φ₃ * v ^ 3) / T * g0) +
      E0 * ((cexp z - 1) * (gv - g0)) + E0 * (gv - g0 - g1 * v) := by
    rw [hsplit, hz]; field_simp; ring
  rw [e]
  have hexp0 : 0 ≤ Real.exp (-c * u ^ 2) := (Real.exp_pos _).le
  have t1 : ‖E0 * ((cexp z - 1 - z) * g0)‖ ≤
      s ^ 2 * (G0 * K3 ^ 2) * |u| ^ 6 * Real.exp (-c * u ^ 2) := by
    rw [norm_mul, norm_mul]
    calc ‖E0‖ * (‖cexp z - 1 - z‖ * ‖g0‖) ≤ ‖E0‖ * (‖z‖ ^ 2 * Real.exp ‖z‖ * G0) := by gcongr
      _ = ‖E0‖ * Real.exp ‖z‖ * (‖z‖ ^ 2 * G0) := by ring
      _ ≤ Real.exp (-c * u ^ 2) * ((K3 * s * |u| ^ 3) ^ 2 * G0) := by gcongr
      _ = _ := by ring
  have t2 : ‖E0 * ((D - φ₃ * v ^ 3) / T * g0)‖ ≤
      s ^ 2 * (G0 * C₄) * |u| ^ 4 * Real.exp (-c * u ^ 2) := by
    rw [norm_mul, norm_mul]
    have hu4 : u ^ 4 = |u| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    calc ‖E0‖ * (‖(D - φ₃ * v ^ 3) / T‖ * ‖g0‖) ≤
          Real.exp (-c * u ^ 2) * (C₄ * s ^ 2 * u ^ 4 * G0) := by gcongr
      _ = _ := by rw [hu4]; ring
  have t3 : ‖E0 * ((cexp z - 1) * (gv - g0))‖ ≤
      s ^ 2 * K3 * (G1 * |u| ^ 4 + L * |u| ^ 5) * Real.exp (-c * u ^ 2) := by
    rw [norm_mul, norm_mul]
    have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    calc ‖E0‖ * (‖cexp z - 1‖ * ‖gv - g0‖) ≤
          ‖E0‖ * (‖z‖ * Real.exp ‖z‖ * (s * (G1 * |u| + L * u ^ 2))) := by gcongr
      _ = ‖E0‖ * Real.exp ‖z‖ * (‖z‖ * (s * (G1 * |u| + L * u ^ 2))) := by ring
      _ ≤ Real.exp (-c * u ^ 2) * (K3 * s * |u| ^ 3 * (s * (G1 * |u| + L * u ^ 2))) := by
          gcongr
      _ = _ := by rw [hu2]; ring
  have t4 : ‖E0 * (gv - g0 - g1 * v)‖ ≤ s ^ 2 * L * |u| ^ 2 * Real.exp (-c * u ^ 2) := by
    rw [norm_mul]
    calc ‖E0‖ * ‖gv - g0 - g1 * v‖ ≤ Real.exp (-c * u ^ 2) * (L * v ^ 2) := by gcongr
      _ = _ := by rw [hv2, ← sq_abs u]; ring
  have k2 := pow_le_one_add_pow_six hu0 (k := 2) (by norm_num)
  have k4 := pow_le_one_add_pow_six hu0 (k := 4) (by norm_num)
  have k5 := pow_le_one_add_pow_six hu0 (k := 5) (by norm_num)
  have k6 : |u| ^ 6 = u ^ 6 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [k6] at k2 k4 k5
  have hs20 : 0 ≤ s ^ 2 := by positivity
  have hpoly : G0 * K3 ^ 2 * |u| ^ 6 + G0 * C₄ * |u| ^ 4 + K3 * (G1 * |u| ^ 4 + L * |u| ^ 5) +
      L * |u| ^ 2 ≤ (G0 * K3 ^ 2 + G0 * C₄ + K3 * (G1 + L) + L) * (1 + u ^ 6) := by
    rw [k6]
    have a1 := mul_le_mul_of_nonneg_left k4 (mul_nonneg hG0 hC₄)
    have a2 := mul_le_mul_of_nonneg_left k4 (mul_nonneg hK3 hG1)
    have a3 := mul_le_mul_of_nonneg_left k5 (mul_nonneg hK3 hL)
    have a4 := mul_le_mul_of_nonneg_left k2 hL
    have a5 : 0 ≤ G0 * K3 ^ 2 := by positivity
    linarith
  calc _ ≤ ‖E0 * ((cexp z - 1 - z) * g0)‖ + ‖E0 * ((D - φ₃ * v ^ 3) / T * g0)‖ +
        ‖E0 * ((cexp z - 1) * (gv - g0))‖ + ‖E0 * (gv - g0 - g1 * v)‖ := norm_add₄_le
    _ ≤ s ^ 2 * (G0 * K3 ^ 2) * |u| ^ 6 * Real.exp (-c * u ^ 2) +
        s ^ 2 * (G0 * C₄) * |u| ^ 4 * Real.exp (-c * u ^ 2) +
        s ^ 2 * K3 * (G1 * |u| ^ 4 + L * |u| ^ 5) * Real.exp (-c * u ^ 2) +
        s ^ 2 * L * |u| ^ 2 * Real.exp (-c * u ^ 2) := by linarith
    _ = s ^ 2 * Real.exp (-c * u ^ 2) * (G0 * K3 ^ 2 * |u| ^ 6 + G0 * C₄ * |u| ^ 4 +
        K3 * (G1 * |u| ^ 4 + L * |u| ^ 5) + L * |u| ^ 2) := by ring
    _ ≤ s ^ 2 * Real.exp (-c * u ^ 2) * ((G0 * K3 ^ 2 + G0 * C₄ + K3 * (G1 + L) + L) *
        (1 + u ^ 6)) := by gcongr
    _ = _ := by rw [lapDom]; ring

/-- The integral of an odd function over `[−δ, δ]` vanishes. -/
theorem integral_odd_eq_zero {f : ℝ → ℂ} (hf : ∀ v, f (-v) = -f v) (δ : ℝ) :
    ∫ v in -δ..δ, f v = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -δ) (b := δ) f
  rw [neg_neg] at h
  simp only [hf, intervalIntegral.integral_neg] at h
  have : (2 : ℂ) * ∫ v in -δ..δ, f v = 0 := by linear_combination -h
  simpa using this

/-- **Laplace's method on `[−δ, δ]`**, with a constant uniform in `β`, `Ψ`, `g`, `T`. -/
theorem laplace_local {β₀ δ Φ3 C₄ G0 G1 L : ℝ} (hβ₀ : 0 < β₀) (hδ : 0 < δ) (hΦ3 : 0 ≤ Φ3)
    (hC₄ : 0 ≤ C₄) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hL : 0 ≤ L)
    (hsmall : (Φ3 + C₄ * δ) * δ ≤ β₀ / 4) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ (β φ₃ g0 g1 : ℂ) (Ψ g : ℝ → ℂ), β₀ ≤ β.re →
      ‖φ₃‖ ≤ Φ3 → ‖g0‖ ≤ G0 → ‖g1‖ ≤ G1 →
      (∀ v : ℝ, |v| ≤ δ → ‖Ψ v + β / 2 * v ^ 2 - φ₃ * v ^ 3‖ ≤ C₄ * v ^ 4) →
      (∀ v : ℝ, |v| ≤ δ → ‖g v - g0 - g1 * v‖ ≤ L * v ^ 2) →
      IntervalIntegrable (fun v ↦ cexp (Ψ v / T) * g v) volume (-δ) δ →
      ‖(∫ v in -δ..δ, cexp (Ψ v / T) * g v) - (2 * π * T / β) ^ (1 / 2 : ℂ) * g0‖ ≤
        C * T ^ (3 / 2 : ℝ) := by
  set K3 := Φ3 + C₄ * δ with hK3
  have hK30 : 0 ≤ K3 := by positivity
  set c : ℝ := β₀ / 4 with hc
  have hc0 : 0 < c := by positivity
  set M := ∫ u, lapDom c u with hM
  have hM0 : 0 ≤ M := integral_lapDom_nonneg c
  set K : ℝ := G0 * K3 ^ 2 + G0 * C₄ + K3 * (G1 + L) + L with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨M * (K + G0 / δ ^ 2), fun T hT hT1 β φ₃ g0 g1 Ψ g hβ hφ hg0 hg1 hΨ hg hint ↦ ?_⟩
  set s := √T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hT1
  have hT32 : T ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hβ0 : 0 < β.re := hβ₀.trans_le hβ
  have hβne : β ≠ 0 := fun h ↦ by simp [h] at hβ0
  have hδ' : -δ ≤ δ := by linarith
  set E0 : ℝ → ℂ := fun v ↦ cexp (-(β * v ^ 2) / (2 * T)) with hE0
  have hE0c : Continuous E0 := by rw [hE0]; fun_prop
  set P : ℝ → ℂ := fun v ↦ E0 v * (g0 + g1 * v + g0 * φ₃ * v ^ 3 / T) with hP
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hDi : Integrable fun v : ℝ ↦ lapDom c (v / s) :=
    (integrable_lapDom hc0).comp_div hs0.ne'
  have hDint : ∫ v, lapDom c (v / s) = s * M := integral_lapDom_div c hs0
  have hPi : IntervalIntegrable P volume (-δ) δ := hPc.intervalIntegrable _ _
  -- (i) the comparison on `[−δ, δ]`
  have hi : ‖(∫ v in -δ..δ, cexp (Ψ v / T) * g v) - ∫ v in -δ..δ, P v‖ ≤ s ^ 3 * K * M := by
    rw [← intervalIntegral.integral_sub hint hPi]
    refine (intervalIntegral.norm_integral_le_of_norm_le hδ' (g := fun v ↦
      s ^ 2 * K * lapDom c (v / s)) (Eventually.of_forall fun v hv ↦ ?_)
      ((hDi.const_mul _).intervalIntegrable)).trans ?_
    · have hv' : |v| ≤ δ := abs_le.2 ⟨hv.1.le, hv.2⟩
      have hR4 := hΨ v hv'
      have hD3 : ‖Ψ v + β / 2 * v ^ 2‖ ≤ K3 * |v| ^ 3 := by
        have e : Ψ v + β / 2 * v ^ 2 = (Ψ v + β / 2 * v ^ 2 - φ₃ * v ^ 3) + φ₃ * v ^ 3 := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hv4 : v ^ 4 = |v| * |v| ^ 3 := by
          rw [show |v| * |v| ^ 3 = (|v| ^ 2) ^ 2 by ring, sq_abs]; ring
        have h4 : C₄ * v ^ 4 ≤ C₄ * δ * |v| ^ 3 := by
          rw [hv4, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' hC₄)
            (pow_nonneg (abs_nonneg v) 3)
        have h3 : ‖φ₃‖ * |v| ^ 3 ≤ Φ3 * |v| ^ 3 :=
          mul_le_mul_of_nonneg_right hφ (pow_nonneg (abs_nonneg v) 3)
        have e2 : K3 * |v| ^ 3 = Φ3 * |v| ^ 3 + C₄ * δ * |v| ^ 3 := by rw [hK3]; ring
        linarith
      exact laplace_sd_pt hK30 (by rw [hK3]; linarith) hC₄ hG0 hG1 hL hβ hv' hs0 hs1 hs2
        hD3 hR4 hg0 hg1 (hg v hv')
    · rw [intervalIntegral.integral_of_le hδ']
      refine (setIntegral_le_integral (hDi.const_mul _)
        (Eventually.of_forall fun v ↦ mul_nonneg (by positivity) (lapDom_nonneg _ _))).trans_eq ?_
      rw [MeasureTheory.integral_const_mul, hDint]
      ring
  -- (ii) the odd parts of the model vanish
  have hodd : ∫ v in -δ..δ, P v = ∫ v in -δ..δ, E0 v * g0 := by
    have e : ∀ v, P v = E0 v * g0 + E0 v * (g1 * v + g0 * φ₃ * v ^ 3 / T) := fun v ↦ by
      rw [hP]; ring
    have hc2 : Continuous fun v : ℝ ↦ g1 * (v : ℂ) + g0 * φ₃ * (v : ℂ) ^ 3 / T :=
      (continuous_const.mul Complex.continuous_ofReal).add
        ((continuous_const.mul (Complex.continuous_ofReal.pow 3)).div_const _)
    simp only [e]
    rw [intervalIntegral.integral_add (f := fun v ↦ E0 v * g0)
      (g := fun v ↦ E0 v * (g1 * (v : ℂ) + g0 * φ₃ * (v : ℂ) ^ 3 / T))
      ((hE0c.mul continuous_const).intervalIntegrable _ _)
      ((hE0c.mul hc2).intervalIntegrable _ _)]
    rw [integral_odd_eq_zero (f := fun v ↦ E0 v * (g1 * (v : ℂ) + g0 * φ₃ * (v : ℂ) ^ 3 / T))
      (fun v ↦ ?_) δ, add_zero]
    simp only [hE0]; push_cast; ring_nf
  -- (iii) the Gaussian integral and its tails
  have hb : 0 < (β / (2 * T)).re := by
    rw [show β / (2 * T) = β * ((1 / (2 * T) : ℝ) : ℂ) by push_cast; ring,
      Complex.re_mul_ofReal]
    positivity
  have hE0e : E0 = fun v : ℝ ↦ cexp (-(β / (2 * T)) * v ^ 2) := by
    funext v; rw [hE0]; ring_nf
  have hEi : Integrable E0 := by rw [hE0e]; exact integrable_cexp_neg_mul_sq hb
  have hEint : ∫ v, E0 v = (2 * π * T / β) ^ (1 / 2 : ℂ) := by
    rw [hE0e, integral_gaussian_complex hb]; congr 1; field_simp
  have htail : ∀ v : ℝ, v ∈ (Ioc (-δ) δ)ᶜ → ‖E0 v * g0‖ ≤ s ^ 2 * (G0 / δ ^ 2) *
      lapDom c (v / s) := fun v hv ↦ by
    have hvδ : δ ≤ |v| := by
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    set u := v / s
    have hv2 : v ^ 2 = s ^ 2 * u ^ 2 := by
      simp only [u]; field_simp
    have h1 : 1 ≤ s ^ 2 * u ^ 2 / δ ^ 2 := by
      rw [one_le_div (by positivity), ← hv2, ← sq_abs v]
      gcongr
    have hge : ‖E0 v‖ ≤ Real.exp (-c * u ^ 2) := by
      rw [hE0, laplace_norm_gauss]
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ (by positivity)]
      have : -c * u ^ 2 * (2 * T) = -(β₀ / 2 * v ^ 2) := by rw [hc, hv2, hs2]; ring
      rw [this]; nlinarith [sq_nonneg v, sq_nonneg u]
    have k2 : u ^ 2 ≤ 1 + u ^ 6 := by
      have := pow_le_one_add_pow_six (abs_nonneg u) (k := 2) (by norm_num)
      rwa [sq_abs, pow_abs, abs_of_nonneg (by positivity)] at this
    rw [norm_mul]
    calc ‖E0 v‖ * ‖g0‖ ≤ Real.exp (-c * u ^ 2) * G0 := by gcongr
      _ ≤ Real.exp (-c * u ^ 2) * G0 * (s ^ 2 * u ^ 2 / δ ^ 2) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = s ^ 2 * (G0 / δ ^ 2) * (u ^ 2 * Real.exp (-c * u ^ 2)) := by ring
      _ ≤ s ^ 2 * (G0 / δ ^ 2) * ((1 + u ^ 6) * Real.exp (-c * u ^ 2)) := by gcongr
      _ = _ := by rw [lapDom]
  have hiii : ‖(∫ v, E0 v * g0) - ∫ v in -δ..δ, E0 v * g0‖ ≤ s ^ 3 * (G0 / δ ^ 2) * M := by
    rw [intervalIntegral.integral_of_le hδ', ← integral_add_compl measurableSet_Ioc
      (hEi.mul_const g0), add_sub_cancel_left]
    refine (norm_integral_le_of_norm_le (g := fun v ↦ s ^ 2 * (G0 / δ ^ 2) * lapDom c (v / s))
      (hDi.const_mul _).integrableOn
      ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall htail))).trans ?_
    refine (setIntegral_le_integral (hDi.const_mul _)
      (Eventually.of_forall fun v ↦ mul_nonneg (by positivity) (lapDom_nonneg _ _))).trans ?_
    rw [MeasureTheory.integral_const_mul, hDint]
    apply le_of_eq; ring
  have hmain : ∫ v, E0 v * g0 = (2 * π * T / β) ^ (1 / 2 : ℂ) * g0 := by
    rw [MeasureTheory.integral_mul_const, hEint]
  rw [hodd] at hi
  rw [hT32, ← hmain]
  have e : (∫ v in -δ..δ, cexp (Ψ v / T) * g v) - ∫ v, E0 v * g0 =
      ((∫ v in -δ..δ, cexp (Ψ v / T) * g v) - ∫ v in -δ..δ, E0 v * g0) -
      ((∫ v, E0 v * g0) - ∫ v in -δ..δ, E0 v * g0) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : M * (K + G0 / δ ^ 2) * s ^ 3 = s ^ 3 * K * M + s ^ 3 * (G0 / δ ^ 2) * M := by ring
  rw [this]
  exact add_le_add hi hiii

/-- `e^{−x} ≤ 2/x²` for `x > 0`. -/
lemma exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (hx := hx.le) (n := 2)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  simpa using h

/-- **Laplace's method along a line**: the local hypotheses of `laplace_local` and the decay
`|e^{Ψ(v)/T}g(v)| ≤ Ae^{−c₁|v|/T}` for `|v| ≥ δ` give
`|∫_ℝ e^{Ψ/T}g − (2πT/β)^{1/2}g₀| ≤ CT^{3/2}` for `0 < T ≤ 1`, uniformly in `β`, `Ψ`, `g`, `T`. -/
theorem laplace_line {β₀ δ Φ3 C₄ G0 G1 L A c₁ : ℝ} (hβ₀ : 0 < β₀) (hδ : 0 < δ) (hΦ3 : 0 ≤ Φ3)
    (hC₄ : 0 ≤ C₄) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hL : 0 ≤ L) (hA : 0 ≤ A) (hc₁ : 0 < c₁)
    (hsmall : (Φ3 + C₄ * δ) * δ ≤ β₀ / 4) :
    ∃ C : ℝ, ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ (β φ₃ g0 g1 : ℂ) (Ψ g : ℝ → ℂ), β₀ ≤ β.re →
      ‖φ₃‖ ≤ Φ3 → ‖g0‖ ≤ G0 → ‖g1‖ ≤ G1 →
      (∀ v : ℝ, |v| ≤ δ → ‖Ψ v + β / 2 * v ^ 2 - φ₃ * v ^ 3‖ ≤ C₄ * v ^ 4) →
      (∀ v : ℝ, |v| ≤ δ → ‖g v - g0 - g1 * v‖ ≤ L * v ^ 2) →
      (∀ v : ℝ, δ ≤ |v| → ‖cexp (Ψ v / T) * g v‖ ≤ A * Real.exp (-(c₁ * |v| / T))) →
      Integrable (fun v ↦ cexp (Ψ v / T) * g v) →
      ‖(∫ v, cexp (Ψ v / T) * g v) - (2 * π * T / β) ^ (1 / 2 : ℂ) * g0‖ ≤
        C * T ^ (3 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := laplace_local hβ₀ hδ hΦ3 hC₄ hG0 hG1 hL hsmall
  have hk : 0 < c₁ / 2 := by positivity
  set Ik := ∫ v : ℝ, Real.exp (-(c₁ / 2 * |v|)) with hIk
  have hIki : Integrable fun v : ℝ ↦ Real.exp (-(c₁ / 2 * |v|)) := integrable_exp_neg_mul_abs hk
  refine ⟨C₀ + A * Ik * (8 / (c₁ * δ) ^ 2), fun T hT hT1 β φ₃ g0 g1 Ψ g hβ hφ hg0 hg1 hΨ hg hdec
    hint ↦ ?_⟩
  have hδ' : -δ ≤ δ := by linarith
  have hloc := hC₀ T hT hT1 β φ₃ g0 g1 Ψ g hβ hφ hg0 hg1 hΨ hg hint.intervalIntegrable
  set f := fun v ↦ cexp (Ψ v / T) * g v with hf
  have hsplit : ∫ v, f v = (∫ v in -δ..δ, f v) + ∫ v in (Ioc (-δ) δ)ᶜ, f v := by
    rw [intervalIntegral.integral_of_le hδ', integral_add_compl measurableSet_Ioc hint]
  set x := c₁ * δ / (2 * T) with hx
  have hx0 : 0 < x := by positivity
  have htail : ‖∫ v in (Ioc (-δ) δ)ᶜ, f v‖ ≤ A * Real.exp (-x) * Ik := by
    have hpt : ∀ v : ℝ, v ∈ (Ioc (-δ) δ)ᶜ → ‖f v‖ ≤
        A * Real.exp (-x) * Real.exp (-(c₁ / 2 * |v|)) := fun v hv ↦ by
      have hvδ : δ ≤ |v| := by
        rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h.le
      refine (hdec v hvδ).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      rw [hx]
      have h3 : c₁ * |v| * T ≤ c₁ * |v| := mul_le_of_le_one_right (by positivity) hT1
      have h4 : c₁ * δ ≤ c₁ * |v| := mul_le_mul_of_nonneg_left hvδ hc₁.le
      have e1 : -(c₁ * δ / (2 * T)) + -(c₁ / 2 * |v|) =
          -((c₁ * δ + c₁ * |v| * T) / 2) / T := by field_simp; ring
      have e2 : -(c₁ * |v| / T) = -(c₁ * |v|) / T := by ring
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ hT.le
      linarith
    refine (norm_integral_le_of_norm_le ((hIki.const_mul (A * Real.exp (-x))).integrableOn)
      ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall hpt))).trans ?_
    refine (setIntegral_le_integral (hIki.const_mul _)
      (Eventually.of_forall fun v ↦ by positivity)).trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
  set s := √T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hT1
  have hT32 : T ^ (3 / 2 : ℝ) = s ^ 3 := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hex : Real.exp (-x) ≤ 8 / (c₁ * δ) ^ 2 * T ^ (3 / 2 : ℝ) := by
    refine (exp_neg_le_two_div_sq hx0).trans ?_
    rw [hT32, hx, ← hs2]
    have hcd : 0 < c₁ * δ := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e : 8 / (c₁ * δ) ^ 2 * s ^ 3 * (c₁ * δ / (2 * s ^ 2)) ^ 2 = 2 / s := by
      field_simp; ring
    rw [e, le_div_iff₀ hs0]; linarith
  have hIk0 : 0 ≤ Ik := integral_nonneg fun v ↦ (Real.exp_pos _).le
  rw [hsplit, show (∫ v in -δ..δ, f v) + (∫ v in (Ioc (-δ) δ)ᶜ, f v) -
      (2 * π * T / β) ^ (1 / 2 : ℂ) * g0 = ((∫ v in -δ..δ, f v) -
      (2 * π * T / β) ^ (1 / 2 : ℂ) * g0) + ∫ v in (Ioc (-δ) δ)ᶜ, f v by ring]
  refine (norm_add_le _ _).trans ?_
  have h3 : A * Real.exp (-x) * Ik ≤ A * Ik * (8 / (c₁ * δ) ^ 2) * T ^ (3 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hex (mul_nonneg hA hIk0)
    linarith [show A * Real.exp (-x) * Ik = A * Ik * Real.exp (-x) by ring,
      show A * Ik * (8 / (c₁ * δ) ^ 2 * T ^ (3 / 2 : ℝ)) =
        A * Ik * (8 / (c₁ * δ) ^ 2) * T ^ (3 / 2 : ℝ) by ring]
  linarith [hloc, htail]

end QSeries.Analytic
