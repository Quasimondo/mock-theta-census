module

public import MockTheta.N73FP75
public import QSeries.Analytic.PeriodRationalLimits
import Mathlib.Tactic

/-!
# v97 Theorem 104 (a): equal non-tangential limits of the two halves at every rational point

Setting of Lemma P71 with `s = ½` (`n73f_Setting`), `F = n65fF` (the positive half above, the
negative half below the axis). With `Ψ` from Lemma P71, `F(z) = Ψ(z) + z⁻¹W F(−1/z)`, `W² = 1`,
`F(z + 1) = e(κ)F(z)`, Lemma P75 for `Ψ` at `0`, and the decay of `F` for `|Im z| ≥ 1`, the
general argument `QSeries.Analytic.ntlim_rational` (induction on the denominator) gives limits of
`F` inside every double cone `|Re z − x₀| ≤ K|Im z|` at every rational `x₀`.

* `n73f_F_add_one`: `F_k(z + 1) = e(κ_k)F_k(z)` off the axis;
* `n73f_abs_arg_le`: double cones at `0` lie in sectors `|arg z| ≤ π − δ`;
* `n73f_theorem104_a`: the limits; at `x₀ = 0` the limit is `Ψ(0) = 2L*₁(0)`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → ℝ} {A : ι → ℤ → ℂ}
  {W : Matrix ι ι ℂ} {U : ι → ℂ → ℂ}

omit [Fintype ι] [DecidableEq ι] in
/-- `F_k(z + 1) = e(κ_k)·F_k(z)` for `Im z ≠ 0`. -/
lemma n73f_F_add_one (s : ℂ) (k : ι) (z : ℂ) :
    n65fF κ A s k (z + 1) = cexp (2 * π * I * κ k) * n65fF κ A s k z := by
  have hz : (z + 1).im = z.im := by simp
  have e : ∀ m : ℤ, cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * (z + 1)) =
      cexp (2 * π * I * κ k) * cexp (2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * z) := by
    intro m
    rw [← Complex.exp_add, show 2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * (z + 1) =
      2 * π * I * κ k + 2 * π * I * (((m : ℝ) + κ k : ℝ) : ℂ) * z + m * (2 * π * I) by
        push_cast; ring, Complex.exp_add _ ((m : ℂ) * (2 * π * I)),
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [n65fF, hz]
  split_ifs
  · rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    split_ifs
    · rw [e]; ring
    · simp
  · rw [mul_neg, ← tsum_mul_left]; congr 1; refine tsum_congr fun m ↦ ?_
    split_ifs
    · rw [e]; ring
    · simp

/-- A double cone `|Re z| ≤ K|Im z|` lies in the sector `|arg z| ≤ π − δ`,
`δ = arcsin(1/√(1 + K²)) > 0`. -/
lemma n73f_abs_arg_le {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : z ≠ 0) (h : |z.re| ≤ K * |z.im|) :
    |arg z| ≤ π - Real.arcsin (1 / √(1 + K ^ 2)) := by
  set t := 1 / √(1 + K ^ 2)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs : 0 < √(1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht : t ≤ |z.im| / ‖z‖ := by
    rw [div_le_div_iff₀ hs hn, one_mul]
    have hsq : ‖z‖ ^ 2 ≤ (√(1 + K ^ 2) * |z.im|) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      have : z.re * z.re ≤ K ^ 2 * |z.im| ^ 2 := by
        rw [← abs_mul_abs_self z.re]; nlinarith [abs_nonneg z.re]
      nlinarith [abs_mul_abs_self z.im]
    have := (pow_le_pow_iff_left₀ hn.le (by positivity) two_ne_zero).1 hsq
    linarith
  have hpi := Real.arcsin_le_pi_div_two t
  rcases le_or_gt 0 z.re with hre | hre
  · have := abs_arg_le_pi_div_two_iff.2 hre; linarith
  · have him : z.im ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, mul_zero] at h; linarith [abs_pos.2 hre.ne]
    have hre' : 0 ≤ (-z).re := by simp; linarith
    have harg := arg_of_re_nonneg hre'
    rw [norm_neg, neg_im] at harg
    rcases him.lt_or_gt with hneg | hpos
    · rw [arg_neg_eq_arg_add_pi_of_im_neg hneg] at harg
      have h1 : Real.arcsin t ≤ Real.arcsin (-z.im / ‖z‖) := Real.arcsin_le_arcsin (by
        rw [abs_of_neg hneg] at ht; linarith [neg_div ‖z‖ z.im])
      have : arg z < 0 := arg_neg_iff.2 hneg
      rw [abs_of_neg this]; linarith
    · rw [arg_neg_eq_arg_sub_pi_of_im_pos hpos] at harg
      have h1 : Real.arcsin t ≤ Real.arcsin (z.im / ‖z‖) := Real.arcsin_le_arcsin (by
        rwa [abs_of_pos hpos] at ht)
      rw [neg_div, Real.arcsin_neg] at harg
      have : 0 ≤ arg z := arg_nonneg_iff.2 hpos.le
      rw [abs_of_nonneg this]; linarith

/-- By Lemma P75, `Ψ(z) → 2L*₁(0)` inside every double cone at `0`. -/
lemma n73f_Psi_ntlim (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    (k : ι) : HasNTLimit (Φ k) 0 (2 * n73fLstar1 κ A k 0) := by
  rw [hasNTLimit_iff_nonneg]
  intro K hK
  have hδ : 0 < Real.arcsin (1 / √(1 + K ^ 2)) := Real.arcsin_pos.2 (by positivity)
  obtain ⟨M, hM⟩ := (n73f_lemmaP75 hS hd he hδ).1 (1 / 2) (by norm_num) (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun z : ℂ ↦ |M| * ‖z‖ ^ (1 / 2 : ℝ)) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ))
      (𝓝 0) := by
    have : Tendsto (fun z : ℂ ↦ |M| * ‖z‖ ^ (1 / 2 : ℝ)) (𝓝 0)
        (𝓝 (|M| * ‖(0 : ℂ)‖ ^ (1 / 2 : ℝ))) :=
      ((continuous_norm.tendsto 0).rpow_const (Or.inr (by norm_num))).const_mul _
    rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero] at this
    rw [ofReal_zero]; exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  have hball : ∀ᶠ z in 𝓝[ntCone K 0] ((0 : ℝ) : ℂ), ‖z‖ ≤ 1 := by
    rw [ofReal_zero]
    exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)) fun z hz ↦ by simpa using hz
  filter_upwards [hball, self_mem_nhdsWithin] with z h1 hz
  have hz0 := ne_zero_of_mem_ntCone hz
  have harg := n73f_abs_arg_le hK hz0 (by simpa using hz.2)
  exact (hM k z hz0 harg h1).trans (by gcongr; exact le_abs_self M)

/-- **v97 Theorem 104 (a)**, for every vector as in Lemma P71 with `s = ½`. Let `F = n65fF`
(positive half above, negative half below the axis), `Ψ = Φ` as in Lemma P71, and suppose
`F(z) = O(e^{−c|Im z|})` for `|Im z| ≥ 1`. Then at every rational `x₀` there is a vector `ℓ` with
`F(z) → ℓ` as `z → x₀` inside every double cone `|Re z − x₀| ≤ K|Im z|`, `Im z ≠ 0`: the
non-tangential limits from above and from below exist and are equal. At `x₀ = 0` the limit is
`Ψ(0) = 2L*₁(0)`.

Scope: setting `n73f_Setting` (the text's `F` of v95 is this `F` for the pair of Theorem 98; the
identification of the `K₀`-double series of v95 with a Fourier expansion `n73f_Setting.hexp` is
not formalised); the decay of `F` (Lemma P74 (v) in the text) is a hypothesis;
`F(x + 1) = e(κ)F(x)` is proved; "non-tangential" means inside the double cones; part (b) beyond
`x₀ = 0` and part (c) are not formalised.
[formalises: v97 Theorem 104 (a for vectors as in Lemma P71, given the decay of F)] -/
theorem n73f_theorem104_a (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ k z, 1 ≤ |z.im| →
      ‖n65fF κ A (1 / 2) k z‖ ≤ C * Real.exp (-(c * |z.im|))) :
    (∀ x₀ : ℚ, ∃ ℓ : ι → ℂ, ∀ k (K : ℝ),
      Tendsto (n65fF κ A (1 / 2) k) (𝓝[ntCone K x₀] ((x₀ : ℝ) : ℂ)) (𝓝 (ℓ k))) ∧
    ∀ k (K : ℝ), Tendsto (n65fF κ A (1 / 2) k) (𝓝[ntCone K 0] ((0 : ℝ) : ℂ))
      (𝓝 (2 * n73fLstar1 κ A k 0)) := by
  have hrel : ∀ k z, z.im ≠ 0 → n65fF κ A (1 / 2) k z =
      Φ k z + z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z) := fun k z hz ↦ by
    rw [he k z hz]; ring
  have hΨc : ∀ k (x : ℝ), 0 < x → ContinuousAt (Φ k) x := fun k x hx ↦
    ((hd k).differentiableAt (isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hx))).continuousAt
  exact ⟨fun x₀ ↦ ntlim_rational (d := fun k ↦ cexp (2 * π * I * κ k))
      (fun k ↦ Complex.exp_ne_zero _) (fun k z _ ↦ n73f_F_add_one _ k z) hS.hW hrel hΨc
      (n73f_Psi_ntlim hS hd he) hdec x₀,
    ntlim_zero hrel (n73f_Psi_ntlim hS hd he) hdec⟩

end MockTheta.N73
