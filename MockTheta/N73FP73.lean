module

public import MockTheta.N65FLemmaP71
public import MockTheta.N55EP72
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
# v94 Lemma P73: linear relations between the positive and the negative halves

Setting of Lemma P71 (`MockTheta.N65.n65f_lemmaP71`) with `s = ½`: a vector `U` of Maass forms
with `U(−1/z) = W·U(z)`, `W² = 1`, and `F` its holomorphic halves (`N65.n65fF`). For a row
vector `c`, `c·F⁺ = Σ_k c_k F_k` on the upper half-plane.

* `n73f_lemmaP73_i`: if `c·F⁺` is a finite sum of exponentials `e^{2πinz}`, then `(cW)·F⁺ = 0`;
* `n73f_lemmaP73_ii`: `c·F⁺ = 0 ↔ (cW)·F⁺ = 0`, and `c·F⁺` is a finite sum of exponentials
  only if it is `0`;
* `n73f_lemmaP73_iii`: `c·F⁺ = 0` implies `c·F⁻ = 0`;
* `n73f_lemmaP73`: the three together.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N55
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The components of `F⁺` are periodic with period `M` if all `M·κ_k` are integers. -/
lemma n73f_F_per (κ : ι → ℝ) (A : ι → ℤ → ℂ) (s : ℂ) (M : ℕ)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) (k : ι) (w : ℂ) (hw : 0 < w.im) :
    n65fF κ A s k (w + M) = n65fF κ A s k w := by
  have hw' : 0 < (w + M).im := by simpa using hw
  simp only [n65fF, if_pos hw, if_pos hw']
  refine tsum_congr fun m ↦ ?_
  split_ifs with h
  · obtain ⟨n, hn⟩ := hκ k
    have hn' : ((M : ℂ)) * (κ k : ℂ) = (n : ℂ) := by exact_mod_cast hn
    have e : cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * (w + M)) =
        cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * w) := by
      rw [show 2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * (w + M) =
          2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * w + ((m * M + n : ℤ) : ℂ) * (2 * π * I) by
        push_cast; linear_combination (2 * π * I) * hn',
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e]
  · rfl

lemma n73f_half_pow (z : ℂ) : z ^ (-(2 * (1 / 2 : ℂ))) = z⁻¹ := by
  rw [show -(2 * (1 / 2 : ℂ)) = -1 by norm_num, cpow_neg_one]

lemma n73f_norm_exp_le (n : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖cexp (2 * π * I * n * z)‖ ≤ Real.exp (2 * π * |n|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hre : (2 * π * I * (n : ℂ) * z).re = -(2 * π * (n * z.im)) := by
    simp [mul_re, mul_im]; ring
  rw [hre]
  have h1 : |n * z.im| ≤ |n| := by
    rw [abs_mul]
    calc |n| * |z.im| ≤ |n| * 1 := by gcongr; exact (abs_im_le_norm z).trans hz
      _ = |n| := mul_one _
  have := neg_abs_le (n * z.im)
  have := Real.pi_pos
  nlinarith

lemma n73f_vecMul_vecMul (W : Matrix ι ι ℂ) (hW : W * W = 1) (c : ι → ℂ) :
    Matrix.vecMul (Matrix.vecMul c W) W = c := by
  rw [Matrix.vecMul_vecMul, hW, Matrix.vecMul_one]

section

variable (κ : ι → ℝ) (A : ι → ℤ → ℂ) (W : Matrix ι ι ℂ) (U : ι → ℂ → ℂ)

/-- The hypotheses of Lemma P71 with `s = ½`. -/
structure n73f_Setting : Prop where
  hW : W * W = 1
  hA0 : ∀ k (m : ℤ), (m : ℝ) + κ k = 0 → A k m = 0
  hgrowth : ∃ c B : ℝ, ∀ k (m : ℤ), ‖A k m‖ ≤ B * |(m : ℝ) + κ k| ^ c
  hexp : ∀ k (x y : ℝ), 0 < y → U k (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      A k m * besselK ((1 / 2 : ℂ) - 1 / 2) ((2 * π * |(m : ℝ) + κ k| * y : ℝ) : ℂ) *
        cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * x)
  hmod : ∀ k z, 0 < z.im → U k (-1 / z) = ∑ j, W k j * U j z
  hsmooth : ∀ k, DifferentiableOn ℝ (U k) {z | 0 < z.im}

variable {κ A W U}

lemma n73f_P71 (hS : n73f_Setting κ A W U) :
    ∃ Φ : ι → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (Φ k) slitPlane) ∧
      (∀ k z, z.im ≠ 0 →
        Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z)) ∧
      ∃ K : ℝ, ∀ k z, 0 ≤ z.re → z ≠ 0 → ‖Φ k z‖ ≤ K * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Φ, hd, he, hb⟩ := n65f_lemmaP71 (1 / 2) (by norm_num) κ A W hS.hW U hS.hA0
    hS.hgrowth hS.hexp hS.hmod hS.hsmooth
  obtain ⟨K, hK⟩ := hb (1 / 2) (by norm_num) (by norm_num)
  exact ⟨Φ, hd, fun k z hz ↦ by rw [he k z hz, n73f_half_pow], K, hK⟩

omit [DecidableEq ι] in
/-- `c·Φ = c·F⁺(z) − z⁻¹·(cW)·F⁺(−1/z)`. -/
lemma n73f_cPhi {Φ : ι → ℂ → ℂ}
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    (c : ι → ℂ) (z : ℂ) (hz : z.im ≠ 0) :
    ∑ k, c k * Φ k z = ∑ k, c k * n65fF κ A (1 / 2) k z -
      z⁻¹ * ∑ j, Matrix.vecMul c W j * n65fF κ A (1 / 2) j (-1 / z) := by
  simp only [he _ z hz, mul_sub, Finset.sum_sub_distrib, Matrix.vecMul, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma P73 (i)** of v94: if `c·F⁺` is a finite sum of exponentials `e^{2πinz}`, then
`(cW)·F⁺ = 0`.

Scope: the setting of Lemma P71 with `s = ½` (`n73f_Setting`, the hypotheses of
`n65f_lemmaP71`), and the frequencies `κ_k` rational with a common denominator `M ≥ 1` (the text's
"common period `M` of the components"). The finite sum is `Σ_{n ∈ S} e_n·e^{2πinz}` with any
finite set `S` of real `n`; `c·F⁺ = Σ_k c_k F_k` on `Im z > 0`, `cW = Matrix.vecMul c W`.

[formalises: v94 Lemma P73 (i)] -/
theorem n73f_lemmaP73_i (hS : n73f_Setting κ A W U) (M : ℕ) (hM : 1 ≤ M)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) (c : ι → ℂ) (S : Finset ℝ) (e : ℝ → ℂ)
    (hc : ∀ z : ℂ, 0 < z.im →
      ∑ k, c k * n65fF κ A (1 / 2) k z = ∑ n ∈ S, e n * cexp (2 * π * I * n * z)) :
    ∀ w : ℂ, 0 < w.im → ∑ k, Matrix.vecMul c W k * n65fF κ A (1 / 2) k w = 0 := by
  obtain ⟨Φ, hd, he, K, hK⟩ := n73f_P71 hS
  set E : ℂ → ℂ := fun z ↦ ∑ n ∈ S, e n * cexp (2 * π * I * n * z)
  set kf : ℂ → ℂ := fun z ↦ E z - ∑ k, c k * Φ k z
  set B0 : ℝ := ∑ n ∈ S, ‖e n‖ * Real.exp (2 * π * |n|)
  refine n55e_lemmaP72_ii (k := kf) (C := 1 / 2) (c := B0 + ∑ k, ‖c k‖ * |K|) hM
    (fun w hw ↦ ?_) ?_ (fun z hz ↦ ?_) (by norm_num) (fun z hz0 hz hz1 ↦ ?_)
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [n73f_F_per κ A _ M hκ k w hw]
  · refine DifferentiableOn.sub (Differentiable.differentiableOn ?_) ?_
    · simp only [E]; fun_prop
    · exact DifferentiableOn.fun_sum fun k _ ↦ (hd k).const_mul _
  · have := n73f_cPhi he c z hz.ne'
    simp only [kf, E, ← hc z hz, this]
    ring
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hr : 1 ≤ ‖z‖ ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hn hz1 (by norm_num)
    have hE : ‖E z‖ ≤ B0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (n73f_norm_exp_le n z hz1) (norm_nonneg _)
    have hP : ‖∑ k, c k * Φ k z‖ ≤ (∑ k, ‖c k‖ * |K|) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hK k z hz0 hz).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun n _ ↦ by positivity
    calc ‖kf z‖ ≤ ‖E z‖ + ‖∑ k, c k * Φ k z‖ := norm_sub_le _ _
      _ ≤ B0 * ‖z‖ ^ (-(1 / 2 : ℝ)) + (∑ k, ‖c k‖ * |K|) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
          gcongr
          calc ‖E z‖ ≤ B0 := hE
            _ = B0 * 1 := (mul_one _).symm
            _ ≤ B0 * ‖z‖ ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = (B0 + ∑ k, ‖c k‖ * |K|) * ‖z‖ ^ (-(1 / 2 : ℝ)) := by ring

lemma n73f_P73_zero (hS : n73f_Setting κ A W U) (M : ℕ) (hM : 1 ≤ M)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) (c : ι → ℂ)
    (hc : ∀ z : ℂ, 0 < z.im → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) :
    ∀ w : ℂ, 0 < w.im → ∑ k, Matrix.vecMul c W k * n65fF κ A (1 / 2) k w = 0 :=
  n73f_lemmaP73_i hS M hM hκ c ∅ 0 fun z hz ↦ by rw [Finset.sum_empty]; exact hc z hz

/-- **Lemma P73 (ii)** of v94: `𝒵·W = 𝒵` (`c·F⁺ = 0` if and only if `(cW)·F⁺ = 0`), and `c·F⁺` is
a finite sum of exponentials only if it is `0`.

Scope: as in `n73f_lemmaP73_i`; `𝒵·W = 𝒵` is stated as the equivalence `c ∈ 𝒵 ↔ cW ∈ 𝒵`, which
is the same since `W² = 1`.

[formalises: v94 Lemma P73 (ii)] -/
theorem n73f_lemmaP73_ii (hS : n73f_Setting κ A W U) (M : ℕ) (hM : 1 ≤ M)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) :
    (∀ c : ι → ℂ, (∀ z : ℂ, 0 < z.im → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) ↔
      (∀ z : ℂ, 0 < z.im → ∑ k, Matrix.vecMul c W k * n65fF κ A (1 / 2) k z = 0)) ∧
    (∀ (c : ι → ℂ) (S : Finset ℝ) (e : ℝ → ℂ), (∀ z : ℂ, 0 < z.im →
      ∑ k, c k * n65fF κ A (1 / 2) k z = ∑ n ∈ S, e n * cexp (2 * π * I * n * z)) →
      ∀ z : ℂ, 0 < z.im → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) := by
  refine ⟨fun c ↦ ⟨n73f_P73_zero hS M hM hκ c, fun h ↦ ?_⟩, fun c S e hc ↦ ?_⟩
  · have := n73f_P73_zero hS M hM hκ _ h
    rwa [n73f_vecMul_vecMul W hS.hW] at this
  · have := n73f_P73_zero hS M hM hκ _ (n73f_lemmaP73_i hS M hM hκ c S e hc)
    rwa [n73f_vecMul_vecMul W hS.hW] at this

/-- **Lemma P73 (iii)** of v94: `c·F⁻ = 0` for every `c ∈ 𝒵`.

Scope: as in `n73f_lemmaP73_i`; `F⁻` is `n65fF` on `Im z < 0`. The proof avoids the basis of `𝒵`
(the text's "directly" remark: the relation applied twice gives `v = −v`).

[formalises: v94 Lemma P73 (iii)] -/
theorem n73f_lemmaP73_iii (hS : n73f_Setting κ A W U) (M : ℕ) (hM : 1 ≤ M)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) (c : ι → ℂ)
    (hc : ∀ z : ℂ, 0 < z.im → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) :
    ∀ z : ℂ, z.im < 0 → ∑ k, c k * n65fF κ A (1 / 2) k z = 0 := by
  obtain ⟨Φ, hd, he, -⟩ := n73f_P71 hS
  -- for `c′ ∈ 𝒵`, `c′·Φ = 0` on `ℂ′`
  have hzero : ∀ c' : ι → ℂ, (∀ z : ℂ, 0 < z.im → ∑ k, c' k * n65fF κ A (1 / 2) k z = 0) →
      ∀ z ∈ slitPlane, ∑ k, c' k * Φ k z = 0 := by
    intro c' hc' z hz
    have hW' := n73f_P73_zero hS M hM hκ c' hc'
    have hupper : ∀ w : ℂ, 0 < w.im → ∑ k, c' k * Φ k w = 0 := fun w hw ↦ by
      have hw' : 0 < (-1 / w).im := by
        rw [neg_div, neg_im, one_div, inv_im]
        have : 0 < normSq w := normSq_pos.2 fun h ↦ by simp [h] at hw
        rw [neg_div, neg_neg]; positivity
      rw [n73f_cPhi he c' w hw.ne', hc' w hw, hW' _ hw', mul_zero, sub_zero]
    have han : AnalyticOnNhd ℂ (fun z ↦ ∑ k, c' k * Φ k z) slitPlane :=
      (DifferentiableOn.fun_sum fun k _ ↦ (hd k).const_mul _).analyticOnNhd isOpen_slitPlane
    have hI : I ∈ slitPlane := by simp [mem_slitPlane_iff]
    have hev : (fun z ↦ ∑ k, c' k * Φ k z) =ᶠ[𝓝 I] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
        (show (0 : ℝ) < I.im by simp)] with w hw
      exact hupper w hw
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (
      (starConvex_one_slitPlane.isPathConnected (by simp [mem_slitPlane_iff])).isConnected
        |>.isPreconnected) hI hev hz
  intro z hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsl : ∀ w : ℂ, w.im ≠ 0 → w ∈ slitPlane := fun w hw ↦ by
    simp [mem_slitPlane_iff, hw]
  have hw : (-1 / z).im ≠ 0 := by
    rw [neg_div, neg_im, one_div, inv_im]
    have : 0 < normSq z := normSq_pos.2 hz0
    rw [neg_div, neg_neg]
    exact (div_neg_of_neg_of_pos hz this).ne
  have h1 := hzero c hc z (hsl z hz.ne)
  rw [n73f_cPhi he c z hz.ne] at h1
  have hcW := (n73f_lemmaP73_ii hS M hM hκ).1 c |>.1 hc
  have h2 := hzero _ hcW (-1 / z) (hsl _ hw)
  rw [n73f_cPhi he _ _ hw, n73f_vecMul_vecMul W hS.hW,
    show -1 / (-1 / z) = z by field_simp] at h2
  have e : (-1 / z)⁻¹ = -z := by field_simp
  rw [e] at h2
  have : ∑ k, c k * n65fF κ A (1 / 2) k z = -∑ k, c k * n65fF κ A (1 / 2) k z := by
    calc _ = z⁻¹ * ∑ j, Matrix.vecMul c W j * n65fF κ A (1 / 2) j (-1 / z) :=
          sub_eq_zero.1 h1
      _ = z⁻¹ * (-z * ∑ k, c k * n65fF κ A (1 / 2) k z) := by rw [sub_eq_zero.1 h2]
      _ = _ := by field_simp
  linear_combination this / 2

/-- **Lemma P73** of v94: (i), (ii), (iii) together.

Scope: as in `n73f_lemmaP73_i`, `n73f_lemmaP73_ii`, `n73f_lemmaP73_iii`.

[formalises: v94 Lemma P73] -/
theorem n73f_lemmaP73 (hS : n73f_Setting κ A W U) (M : ℕ) (hM : 1 ≤ M)
    (hκ : ∀ k, ∃ n : ℤ, (M : ℝ) * κ k = n) :
    (∀ (c : ι → ℂ) (S : Finset ℝ) (e : ℝ → ℂ), (∀ z : ℂ, 0 < z.im →
      ∑ k, c k * n65fF κ A (1 / 2) k z = ∑ n ∈ S, e n * cexp (2 * π * I * n * z)) →
      ∀ w : ℂ, 0 < w.im → ∑ k, Matrix.vecMul c W k * n65fF κ A (1 / 2) k w = 0) ∧
    type_of% (n73f_lemmaP73_ii hS M hM hκ) ∧
    (∀ c : ι → ℂ, (∀ z : ℂ, 0 < z.im → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) →
      ∀ z : ℂ, z.im < 0 → ∑ k, c k * n65fF κ A (1 / 2) k z = 0) :=
  ⟨n73f_lemmaP73_i hS M hM hκ, n73f_lemmaP73_ii hS M hM hκ, n73f_lemmaP73_iii hS M hM hκ⟩

end

end MockTheta.N73

end
