module

public import MockTheta.LemmaP194
public import QSeries.Analytic.Hankel
import Mathlib.Tactic

/-!
# v190: Lemma P194 (a), the Bessel terms over Hankel contours; Lemma P194 whole

`𝔅_j(A, n) = Σ_{m≥0} A^{m+j+1}nᵐ/(m!(m + j + 1)!)` (`z7_bess`, the series of v190 §0, which is
`(A/n)^{(j+1)/2}I_{j+1}(2√(An))`; Mathlib has no modified Bessel function, so the series is the
definition). Two steps:

* the circle integral `B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` of Theorem 221 is `𝔅_j(A, n)`
  (`z7_Bj_eq_bess`): on `|τ| = 1` the integrand is the double series
  `Σ_{m,k} Aᵐnᵏ/(m!k!)·τ^{k+j−m}`, and only `k + j − m = −1` contributes
  (`QSeries.Analytic.hasSum_circleIntegral_of_laurent`);
* the integral over a Hankel contour is the circle integral
  (`QSeries.Analytic.hankel_eq_circleIntegral`), for the contours made of the rays
  `Im τ = −a`, `Im τ = b` from `−∞` and any `C¹` path between their ends in the slit plane
  `ℂ ∖ (−∞, 0]`; the rays converge absolutely and the closing segments at `Re τ = −X` tend to `0`
  since `|e^{A/τ+nτ}τ^j| ≤ C·e^{n·Re τ/2}` there (`z7_norm_bI_le`).

The text proves (a) by expanding `e^{A/τ}` and Hankel's formula `(1/2πi)∫_H e^{nτ}τ^{−s}dτ =
n^{s−1}/Γ(s)`; here Hankel's formula is not needed, because only integer powers of `τ` occur.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric QSeries.Analytic
open scoped Interval Nat

noncomputable section

namespace MockTheta.Z7

open MockTheta.V210

/-- `𝔅_j(A, n) = Σ_{m≥0} A^{m+j+1}nᵐ/(m!(m + j + 1)!)`. -/
def z7_bess (A : ℂ) (n : ℝ) (j : ℕ) : ℂ :=
  ∑' m : ℕ, A ^ (m + j + 1) * (n : ℂ) ^ m / ((m ! : ℂ) * ((m + j + 1) ! : ℂ))

/-! ### The circle integral is the Bessel series -/

lemma z7_summable_exp_norm (x : ℂ) : Summable fun m : ℕ ↦ ‖x ^ m / (m ! : ℂ)‖ := by
  refine (Real.summable_pow_div_factorial ‖x‖).congr fun m ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

lemma z7_hasSum_exp (x : ℂ) : HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℂ)) (cexp x) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- `B_j(A, n) = 𝔅_j(A, n)`. -/
theorem z7_Bj_eq_bess (A : ℂ) (n : ℝ) (j : ℕ) : Bj A n j = z7_bess A n j := by
  set c : ℕ × ℕ → ℂ := fun p ↦ A ^ p.1 / (p.1 ! : ℂ) * ((n : ℂ) ^ p.2 / (p.2 ! : ℂ))
  set e : ℕ × ℕ → ℤ := fun p ↦ (p.2 : ℤ) + j - p.1
  have hc : Summable fun p ↦ ‖c p‖ := by
    refine ((z7_summable_exp_norm A).mul_norm (z7_summable_exp_norm (n : ℂ))).congr fun p ↦ ?_
    rfl
  have hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun p ↦ c p * z ^ e p) (cexp (A / z + n * z) * z ^ j) := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have h1 := (z7_hasSum_exp (A / z)).mul (z7_hasSum_exp (n * z))
      (summable_mul_of_summable_norm (z7_summable_exp_norm _) (z7_summable_exp_norm _))
    rw [← Complex.exp_add] at h1
    refine (h1.mul_right (z ^ j)).congr_fun fun p ↦ ?_
    simp only [c, e]
    rw [show ((p.2 : ℤ) + j - p.1) = ((p.2 + j : ℕ) : ℤ) - (p.1 : ℕ) by push_cast; ring,
      zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_pow, mul_pow, pow_add]
    field_simp
  have h := hasSum_circleIntegral_of_laurent hc hf
  have hinj : Function.Injective fun k : ℕ ↦ (k + j + 1, k) := fun k l h ↦ by
    simpa using congrArg Prod.snd h
  have hsupp : ∀ p ∉ Set.range (fun k : ℕ ↦ (k + j + 1, k)),
      (if e p = -1 then 2 * π * I * c p else 0) = 0 := fun p hp ↦ by
    split_ifs with he
    · exact absurd ⟨p.2, Prod.ext (show p.2 + j + 1 = p.1 by simp only [e] at he; omega) rfl⟩ hp
    · rfl
  rw [← hinj.hasSum_iff hsupp] at h
  have h2 : HasSum (fun k : ℕ ↦ 2 * π * I * (A ^ (k + j + 1) * (n : ℂ) ^ k /
      ((k ! : ℂ) * ((k + j + 1) ! : ℂ)))) (∮ z in C(0, 1), cexp (A / z + n * z) * z ^ j) := by
    refine h.congr_fun fun k ↦ ?_
    simp only [Function.comp, e, c]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by push_cast; ring))]
    field_simp
  rw [Bj, z7_bess, ← h2.tsum_eq, tsum_mul_left, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul]

/-! ### Bounds for the integrand -/

lemma z7_pow_le_exp {n : ℝ} (hn : 0 < n) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ j ≤ j ! * (2 / n) ^ j * Real.exp (n * r / 2) := by
  have h := Real.pow_div_factorial_le_exp (n * r / 2) (by positivity) j
  rw [div_le_iff₀ (by positivity)] at h
  have e : r ^ j = (2 / n) ^ j * (n * r / 2) ^ j := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  calc (2 / n) ^ j * (n * r / 2) ^ j ≤ (2 / n) ^ j * (Real.exp (n * r / 2) * j !) := by gcongr
    _ = _ := by ring

/-- `|e^{A/τ+nτ}τ^j| ≤ C·e^{n·Re τ + n|τ|/2}` for `|τ| ≥ d`. -/
lemma z7_norm_bI_le (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {d : ℝ} (hd : 0 < d) {z : ℂ}
    (hz : d ≤ ‖z‖) :
    ‖bI A n j z‖ ≤ Real.exp (‖A‖ / d) * (j ! * (2 / n) ^ j) *
      Real.exp (n * z.re + n * ‖z‖ / 2) := by
  have hz0 : 0 < ‖z‖ := hd.trans_le hz
  rw [bI, norm_mul, Complex.norm_exp, norm_pow]
  have h1 : (A / z + n * z).re ≤ ‖A‖ / d + n * z.re := by
    rw [add_re, re_ofReal_mul]
    have : (A / z).re ≤ ‖A‖ / d := (re_le_norm _).trans (by
      rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hd hz)
    linarith
  have h2 := z7_pow_le_exp hn j (norm_nonneg z)
  calc Real.exp (A / z + n * z).re * ‖z‖ ^ j
      ≤ Real.exp (‖A‖ / d + n * z.re) * (j ! * (2 / n) ^ j * Real.exp (n * ‖z‖ / 2)) := by
        gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

lemma z7_continuousAt_bI (A : ℂ) (n : ℝ) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (bI A n j) z :=
  ((differentiableOn_Bj_integrand A n j).differentiableAt
    (isOpen_compl_singleton.mem_nhds hz)).continuousAt

/-- The ray `Im τ = c ≠ 0`, `Re τ ≤ x₀`: the integral converges absolutely. -/
lemma z7_integrableOn_ray (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ bI A n j (x + c * I)) (Iic x₀) := by
  have hd : 0 < |c| := abs_pos.2 hc
  set K := 2 * max x₀ 0 + |c|
  set C := Real.exp (‖A‖ / |c|) * (j ! * (2 / n) ^ j) * Real.exp (n * K / 2)
  have hcont : Continuous fun x : ℝ ↦ bI A n j (x + c * I) :=
    continuous_iff_continuousAt.2 fun x ↦ (z7_continuousAt_bI A n j (by
      intro h; exact hc (by simpa using congrArg im h))).comp (by fun_prop)
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (half_pos hn) x₀).const_mul C)
    hcont.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun x hx ↦ ?_)
  have hnorm : ‖(x : ℂ) + c * I‖ ≤ |x| + |c| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real, Real.norm_eq_abs]
  have him : |c| ≤ ‖(x : ℂ) + c * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + c * I); simpa using this
  have hx' : |x| ≤ -x + 2 * max x₀ 0 := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; linarith [le_max_left x₀ 0, (show x ≤ x₀ from hx)]
    · rw [abs_of_nonpos h]; linarith [le_max_right x₀ 0]
  refine (z7_norm_bI_le A hn j hd him).trans ?_
  simp only [C, mul_assoc]
  gcongr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, K]
  nlinarith

/-- The closing segments `Re τ = −X`, `−a ≤ Im τ ≤ b` tend to `0`. -/
lemma z7_tendsto_segment (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) (a b : ℝ) :
    Tendsto (fun X : ℝ ↦ ∫ y in (-a)..b, bI A n j (-X + y * I)) atTop (𝓝 0) := by
  set K := |a| + |b|
  set C := Real.exp (‖A‖ / 1) * (j ! * (2 / n) ^ j) * Real.exp (n * K / 2)
  have hlim : Tendsto (fun X : ℝ ↦ C * Real.exp (-(n / 2 * X)) * |b - (-a)|) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (half_pos hn) tendsto_id)
    simpa using (h.const_mul C).mul_const |b - (-a)|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with X hX
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
  have hyK : |y| ≤ K := by
    rcases Set.mem_uIoc.1 hy with h | h
    · rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
    · rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith
  have hre : (-(X : ℂ) + y * I).re = -X := by simp
  have him : 1 ≤ ‖-(X : ℂ) + y * I‖ := by
    have := Complex.abs_re_le_norm (-(X : ℂ) + y * I)
    rw [hre, abs_neg, abs_of_pos (by linarith)] at this; linarith
  have hnorm : ‖-(X : ℂ) + y * I‖ ≤ X + K := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      abs_of_pos (by linarith : (0 : ℝ) < X)]
    linarith
  refine (z7_norm_bI_le A hn j one_pos him).trans ?_
  simp only [C, mul_assoc]
  gcongr
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [hre]
  nlinarith

/-! ### Lemma P194 (a) and the whole lemma -/

/-- The Hankel contour integral `(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ`: the ray `Im τ = −a` from `−∞` to
`x₁ − ia`, the path `γ` (parameter `0 ≤ s ≤ 1`, derivative `γ'`), the ray `Im τ = b` from
`x₂ + ib` back to `−∞`. -/
def z7_hankel (A : ℂ) (n : ℝ) (j : ℕ) (a b x₁ x₂ : ℝ) (γ γ' : ℝ → ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ x in Iic x₁, bI A n j (x - a * I)) +
    (∫ s in (0 : ℝ)..1, bI A n j (γ s) * γ' s) - ∫ x in Iic x₂, bI A n j (x + b * I))

/-- A Hankel contour: the rays `Im τ = −a`, `Im τ = b` (`a, b > 0`) and a `C¹` path `γ` in the
slit plane from `x₁ − ia` to `x₂ + ib`. -/
def z7_IsHankel (a b x₁ x₂ : ℝ) (γ γ' : ℝ → ℂ) : Prop :=
  0 < a ∧ 0 < b ∧ (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s) ∧ ContinuousOn γ' (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ slitPlane) ∧ γ 0 = x₁ - a * I ∧ γ 1 = x₂ + b * I

/-- **Lemma P194 (a)** of v190.

[formalises: v190 Lemma P194 (a, for ray contours joined by a C¹ path)]

Scope: for every complex `A`, real `n > 0` (the text: `n ≥ 1`) and `j ≥ 0`: the circle integral
`B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` of Theorem 221 equals the series
`𝔅_j(A, n) = Σ_m A^{m+j+1}nᵐ/(m!(m + j + 1)!)` (`z7_bess`; the Bessel form
`(A/n)^{(j+1)/2}I_{j+1}(2√(An))` is not stated, Mathlib has no `I_ν`), and for every Hankel contour
`H` of the family `z7_IsHankel` (rays `Im τ = −a`, `Im τ = b` from `−∞`, joined by any `C¹` path
in `ℂ ∖ (−∞, 0]`; this covers the completions used in the proofs of (b), (c)) the ray integrals
converge absolutely and `(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)`. The text's "every contour from
`−∞` to `−∞` once around `0` on which the integral converges absolutely" is restricted to this
family. -/
theorem lemmaP194_a (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    Bj A n j = z7_bess A n j ∧
    ∀ a b x₁ x₂ : ℝ, ∀ γ γ' : ℝ → ℂ, z7_IsHankel a b x₁ x₂ γ γ' →
      IntegrableOn (fun x : ℝ ↦ bI A n j (x - a * I)) (Iic x₁) ∧
      IntegrableOn (fun x : ℝ ↦ bI A n j (x + b * I)) (Iic x₂) ∧
      z7_hankel A n j a b x₁ x₂ γ γ' = z7_bess A n j := by
  refine ⟨z7_Bj_eq_bess A n j, fun a b x₁ x₂ γ γ' ⟨ha, hb, hγ, hγ', hγs, hγ0, hγ1⟩ ↦ ?_⟩
  have hlo : IntegrableOn (fun x : ℝ ↦ bI A n j (x - a * I)) (Iic x₁) :=
    (z7_integrableOn_ray A hn j (c := -a) (by linarith) x₁).congr_fun
      (fun x _ ↦ by simp only; congr 1; push_cast; ring) measurableSet_Iic
  have hup := z7_integrableOn_ray A hn j hb.ne' x₂
  refine ⟨hlo, hup, ?_⟩
  have hg : DifferentiableOn ℂ (bI A n j) {0}ᶜ := differentiableOn_Bj_integrand A n j
  have hγi : IntervalIntegrable (fun s ↦ bI A n j (γ s) * γ' s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (fun s hs ↦ ?_) hγ'
    exact ((z7_continuousAt_bI A n j (slitPlane_ne_zero (hγs s hs))).comp
      (hγ s hs).continuousAt).continuousWithinAt
  have h := hankel_eq_circleIntegral hg ha hb hγ hγs hγ0 hγ1 hγi hlo hup
    (z7_tendsto_segment A hn j a b)
  rw [z7_hankel, h, ← z7_Bj_eq_bess]
  rfl

/-- **Lemma P194** of v190, the whole lemma.

[formalises: v190 Lemma P194 (a for ray contours, b and c)]

Scope: (a) as in `lemmaP194_a`; (b) and (c) as in `MockTheta.V210.lemmaP194_b`, `lemmaP194_c`,
with `𝔅_j` the Bessel series `z7_bess` (by (a) it is the circle integral used there). As there,
(b) is stated for the whole segment from `t(1 − iλ)` to `t(1 + iλ)` with the exponent
`0.75√(Vn)` (text: `0.7421√(Vn)`) and the constant `4^{j+1}`, and (c) with the exponent `1.054√n`
and the constant `2^{j+1}`. -/
theorem lemmaP194 (j : ℕ) :
    (∀ (A : ℂ) (n : ℝ), 0 < n →
      Bj A n j = z7_bess A n j ∧
      ∀ a b x₁ x₂ : ℝ, ∀ γ γ' : ℝ → ℂ, z7_IsHankel a b x₁ x₂ γ γ' →
        IntegrableOn (fun x : ℝ ↦ bI A n j (x - a * I)) (Iic x₁) ∧
        IntegrableOn (fun x : ℝ ↦ bI A n j (x + b * I)) (Iic x₂) ∧
        z7_hankel A n j a b x₁ x₂ γ γ' = z7_bess A n j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-lamB)..lamB, bI (I * (Vcl / 2 : ℝ)) n j
        ((tn Vcl n : ℂ) * (1 + σ * I)) * ((tn Vcl n : ℂ) * I)) -
          z7_bess (I * (Vcl / 2 : ℝ)) n j‖ ≤ 4 ^ (j + 1) * Real.exp (0.75 * √(Vcl * n))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - z7_bess A0 n j‖ ≤
          2 ^ (j + 1) * Real.exp (1.054 * √(n : ℝ))) := by
  refine ⟨fun A n hn ↦ lemmaP194_a A hn j, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← z7_Bj_eq_bess]; exact lemmaP194_b j hn
  · rw [← z7_Bj_eq_bess]; exact lemmaP194_c j hn

end MockTheta.Z7
