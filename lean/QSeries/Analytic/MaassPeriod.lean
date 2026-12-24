module

public import QSeries.Analytic.MaassPeriodMellin
import Mathlib.Tactic

/-!
# Period functions of vectors of Maass forms

For K-Bessel data `D k` (`k ∈ ι`, frequencies `λ`, coefficients `c_λ`), `s` with `Re s > 0` and
`ν = s − 1/2`, the holomorphic parts are
`F⁺_k(z) = Σ_{λ>0} λ^ν c_λ e^{2πiλz}` (`Im z > 0`) and
`F⁻_k(z) = −Σ_{λ<0} |λ|^ν c_λ e^{2πiλz}` (`Im z < 0`).

`maass_period_function`: if `W² = 1` and the restrictions `φ₀, φ₁` of the Maass forms and of their
`x`-derivatives to the imaginary axis satisfy `φ₀(1/y) = y W φ₀(y)`, `φ₁(1/y) = −y W φ₁(y)`, then
`Ψ(z) = F(z) − z^{−2s} W F(−1/z)` (on `ℂ ∖ ℝ`) extends holomorphically to `ℂ ∖ (−∞, 0]` and is
`O(|z|^{−C})` uniformly on `Re z ≥ 0` for every `0 < C < 2 Re s`.

The proof writes `F⁺(z) = (1/2π) ∫ F̂(C + iτ) (−iz)^{−(C+iτ)} dτ` (Cahen–Mellin integral and the
Dirichlet series of `F̂`, then a contour shift), so that on a sector around the imaginary axis
`Ψ(z) = (1/2π) ∫ G(C + iτ) z^{−(C+iτ)} dτ`, which is holomorphic on `|arg z| < π/2 + 1/8`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

variable {ι J : Type*} [Fintype ι]

/-- The terms `λ^ν c_λ e^{2πiλz}` (`λ > 0`) of `F⁺`. -/
def maassFPlusTerm (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (z : ℂ) (j : J) : ℂ :=
  if 0 < (D k).lam j then
    (((D k).lam j : ℝ) : ℂ) ^ (s - 1 / 2) * (D k).c j * cexp (2 * π * I * (D k).lam j * z)
  else 0

/-- `F⁺_k(z) = Σ_{λ>0} λ^ν c_λ e^{2πiλz}`. -/
def maassFPlus (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (z : ℂ) : ℂ :=
  ∑' j, maassFPlusTerm D s k z j

/-- `F⁻_k(z) = −Σ_{λ<0} |λ|^ν c_λ e^{2πiλz}`. -/
def maassFMinus (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (z : ℂ) : ℂ :=
  -∑' j, if (D k).lam j < 0 then
    ((|(D k).lam j| : ℝ) : ℂ) ^ (s - 1 / 2) * (D k).c j * cexp (2 * π * I * (D k).lam j * z)
  else 0

lemma maassFMinus_eq (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) (z : ℂ) :
    maassFMinus D s k z = -maassFPlus (fun k ↦ (D k).reflect) s k (-z) := by
  simp only [maassFMinus, maassFPlus, maassFPlusTerm, MaassCoeffs.reflect, neg_pos]
  congr 1
  refine tsum_congr fun j ↦ ?_
  split_ifs with h
  · rw [abs_of_neg h]; push_cast; ring_nf
  · rfl

/-- `S' = {π/2 − 1/8 < arg z < π/2 + 1/8}`. -/
abbrev maassSector : Set ℂ := sectorSet (π / 2 - 1 / 8) (π / 2 + 1 / 8)

lemma im_pos_of_mem_maassSector {z : ℂ} (hz : z ∈ maassSector) : 0 < z.im :=
  im_pos_of_arg (by linarith [hz.2.1, Real.pi_gt_three]) (by linarith [hz.2.2, Real.pi_gt_three])

/-! ### Holomorphy of `F⁺` -/

section Fplus

variable [Countable J] (D : ι → MaassCoeffs J) (s : ℂ)

lemma norm_maassFPlusTerm_le (k : ι) {y₀ : ℝ} {z : ℂ} (hz : y₀ ≤ z.im) (j : J) :
    ‖maassFPlusTerm D s k z j‖ ≤
      ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) * Real.exp (-(2 * π * y₀ * |(D k).lam j|)) := by
  unfold maassFPlusTerm
  split_ifs with h
  · rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos h, Complex.norm_exp, abs_of_pos h]
    have hre : (2 * π * I * (D k).lam j * z).re = -(2 * π * (D k).lam j * z.im) := by
      simp [mul_re, mul_im]
    rw [hre]
    have : Real.exp (-(2 * π * (D k).lam j * z.im)) ≤
        Real.exp (-(2 * π * y₀ * (D k).lam j)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * π * (D k).lam j)
      linarith
    calc ((D k).lam j) ^ (s - 1 / 2).re * ‖(D k).c j‖ * Real.exp (-(2 * π * (D k).lam j * z.im))
        ≤ ((D k).lam j) ^ (s - 1 / 2).re * ‖(D k).c j‖ *
          Real.exp (-(2 * π * y₀ * (D k).lam j)) := by gcongr
      _ = _ := by simp; ring
  · rw [norm_zero]; positivity

theorem differentiableOn_maassFPlus (k : ι) :
    DifferentiableOn ℂ (maassFPlus D s k) {z | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀' : (0 : ℝ) < z₀.im := hz₀
  set y₀ := z₀.im / 2
  have hy₀ : 0 < y₀ := by positivity
  set U : Set ℂ := {z | y₀ < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hsum := (D k).summable_mul_exp (s.re - 1 / 2) (b := 2 * π * y₀) (by positivity)
  have hd := differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun j z ↦ maassFPlusTerm D s k z j)
    (hsum.congr fun j ↦ by ring) (fun j ↦ ?_) hU
    (fun j z hz ↦ norm_maassFPlusTerm_le D s k (le_of_lt hz) j)
  · exact (hd.differentiableAt (hU.mem_nhds (show y₀ < z₀.im by simp only [y₀]; linarith)))
      |>.differentiableWithinAt
  · unfold maassFPlusTerm
    split_ifs
    · exact (DifferentiableOn.const_mul (fun z _ ↦ (by fun_prop : DifferentiableAt ℂ
        (fun z ↦ cexp (2 * π * I * (D k).lam j * z)) z).differentiableWithinAt) _)
    · exact differentiableOn_const _

end Fplus

/-! ### `F⁺` as a line integral -/

section Rep

variable [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J} {s : ℂ} {W : Matrix ι ι ℂ}

lemma maassAbscissa_pos (D : ι → MaassCoeffs J) (s : ℂ) : 0 < maassAbscissa D s := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (D i).hM
  simp only [maassAbscissa]; positivity

lemma continuous_line {h : ℂ → ℂ} {c : ℝ} (hd : ∀ τ : ℝ, DifferentiableAt ℂ h (c + τ * I)) :
    Continuous fun τ : ℝ ↦ h (c + τ * I) :=
  continuous_iff_continuousAt.2 fun τ ↦ ContinuousAt.comp (g := h) (hd τ).continuousAt
    (by fun_prop : ContinuousAt (fun τ : ℝ ↦ (c : ℂ) + τ * I) τ)

/-- **`F⁺` on the line `Re ρ = R₀`**: `F⁺(z) = (1/2π) ∫ F̂(R₀ + iτ) (−iz)^{−(R₀+iτ)} dτ`. -/
theorem maassFPlus_eq_lineInt (D : ι → MaassCoeffs J) (s : ℂ) (k : ι) {z : ℂ}
    (hz : 0 < z.im) :
    maassFPlus D s k z = 1 / (2 * π) * lineInt (maassFhat D s k) (maassAbscissa D s) (-I * z) := by
  set R₀ := maassAbscissa D s
  have hR₀ : 0 < R₀ := maassAbscissa_pos D s
  set w := -I * z
  have hw0 : w ≠ 0 := by
    simp only [w]; exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) fun h ↦ by simp [h] at hz
  have hwre : 0 < w.re := by simp [w, hz]
  have hargw : |arg w| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hwre)
  set θ := (|arg w| + π / 2) / 2
  have hθ1 : |arg w| < θ := by simp only [θ]; linarith
  have hθ2 : θ < π / 2 := by simp only [θ]; linarith
  obtain ⟨K, hK⟩ := norm_Gamma_line_le hR₀ (by linarith [abs_nonneg (arg w)]) hθ2
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((hK 0).trans' (norm_nonneg _)) (Real.exp_pos _)
  set g : J → ℝ → ℂ := fun j τ ↦ maassFhatTerm D s k (R₀ + τ * I) j * w ^ (-((R₀ : ℂ) + τ * I))
  -- each term for `λ > 0`
  have hpos : ∀ j, 0 < (D k).lam j → ∀ τ : ℝ, g j τ = (((D k).lam j : ℝ) : ℂ) ^ (s - 1 / 2) *
      (D k).c j * (Gamma (R₀ + τ * I) * (((2 * π * (D k).lam j : ℝ) : ℂ) * w) ^
        (-((R₀ : ℂ) + τ * I))) := by
    intro j hj τ
    simp only [g, maassFhatTerm, if_pos hj]
    rw [ofReal_mul_cpow (by positivity) hw0]; ring
  have hint : ∀ j, Integrable (g j) ∧ ∫ τ, g j τ = 2 * π * maassFPlusTerm D s k z j ∧
      ∫ τ, ‖g j τ‖ ≤ ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) *
        ((2 * π * |(D k).lam j|) ^ (-R₀) * (K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-R₀))) := by
    intro j
    by_cases hj : 0 < (D k).lam j
    · set a := 2 * π * (D k).lam j
      have ha : 0 < a := by positivity
      have hwa0 : (a : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ha.ne') hw0
      have harg : arg ((a : ℂ) * w) = arg w := arg_real_mul w ha
      have hi := integrable_lineInt_integrand (h := Gamma) hwa0 (continuous_Gamma_line hR₀) hK
        (by rw [harg]; exact hθ1)
      have hgeq : g j = fun τ : ℝ ↦ (((D k).lam j : ℝ) : ℂ) ^ (s - 1 / 2) * (D k).c j *
          (Gamma (R₀ + τ * I) * ((a : ℂ) * w) ^ (-((R₀ : ℂ) + τ * I))) := funext (hpos j hj)
      refine ⟨by rw [hgeq]; exact hi.const_mul _, ?_, ?_⟩
      · rw [hgeq, integral_const_mul]
        have hCM := cexp_neg_eq_lineInt hR₀ (w := (a : ℂ) * w) (by
          simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; positivity)
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        have : lineInt Gamma R₀ ((a : ℂ) * w) = 2 * π * cexp (-((a : ℂ) * w)) := by
          rw [hCM]; field_simp
        rw [show (∫ τ : ℝ, Gamma (R₀ + τ * I) * ((a : ℂ) * w) ^ (-((R₀ : ℂ) + τ * I))) =
          lineInt Gamma R₀ ((a : ℂ) * w) from rfl, this, maassFPlusTerm, if_pos hj]
        simp only [a, w]; push_cast; ring_nf
      · rw [hgeq]
        simp only [norm_mul]
        rw [integral_const_mul, norm_cpow_eq_rpow_re_of_pos hj, abs_of_pos hj]
        have hb := integral_norm_lineInt_le (h := Gamma) hwa0 hK (by rw [harg]; exact hθ1)
        rw [harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
          Real.mul_rpow ha.le (norm_nonneg _)] at hb
        simp only [norm_mul] at hb
        calc ((D k).lam j) ^ (s - 1 / 2).re * ‖(D k).c j‖ *
              ∫ τ : ℝ, ‖Gamma (R₀ + τ * I)‖ * ‖((a : ℂ) * w) ^ (-((R₀ : ℂ) + τ * I))‖
            ≤ ((D k).lam j) ^ (s - 1 / 2).re * ‖(D k).c j‖ *
              (K * (2 / (θ - |arg w|)) * (a ^ (-R₀) * ‖w‖ ^ (-R₀))) := by gcongr
          _ = _ := by
              rw [show (s - 1 / 2).re = s.re - 1 / 2 by norm_num]; simp only [a]; ring
    · have hg0 : g j = fun _ ↦ 0 := by
        funext τ; simp [g, maassFhatTerm, hj]
      refine ⟨by rw [hg0]; exact integrable_zero _ _ _, ?_, ?_⟩
      · rw [hg0]; simp [maassFPlusTerm, hj]
      · rw [hg0]; simp only [norm_zero, integral_zero]
        have : 0 ≤ K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-R₀) := by
          have := sub_pos.2 hθ1; positivity
        positivity
  have hsum : Summable fun j ↦ ∫ τ, ‖g j τ‖ := by
    set B := K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-R₀)
    have hB : 0 ≤ B := by have := sub_pos.2 hθ1; positivity
    have hM := le_maassAbscissa D s k
    have hMs : 0 ≤ ∑ k, (D k).M := Finset.sum_nonneg fun i _ ↦ (D i).hM
    have hS := (D k).summable_rpow (x := R₀ - (s.re - 1 / 2))
      (by simp only [R₀, maassAbscissa]; linarith [le_abs_self s.re, neg_abs_le s.re])
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ (hint j).2.2.trans ?_) (hS.mul_left ((2 * π) ^ (-R₀) * B))
    by_cases hc : (D k).c j = 0
    · simp [hc]
    have hl := (D k).hlam j hc
    have hl0 : 0 < |(D k).lam j| := lt_of_lt_of_le (D k).hδ hl
    rw [Real.mul_rpow (by positivity) hl0.le]
    refine le_of_eq ?_
    have e : |(D k).lam j| ^ (s.re - 1 / 2) * |(D k).lam j| ^ (-R₀) =
        |(D k).lam j| ^ (-(R₀ - (s.re - 1 / 2))) := by
      rw [← Real.rpow_add hl0]; ring_nf
    calc ‖(D k).c j‖ * |(D k).lam j| ^ (s.re - 1 / 2) *
          ((2 * π) ^ (-R₀) * |(D k).lam j| ^ (-R₀) * B)
        = (2 * π) ^ (-R₀) * B * (‖(D k).c j‖ *
          (|(D k).lam j| ^ (s.re - 1 / 2) * |(D k).lam j| ^ (-R₀))) := by ring
      _ = _ := by rw [e]
  have hHS := hasSum_integral_of_summable_integral_norm (fun j ↦ (hint j).1) hsum
  have htsum : ∀ τ : ℝ, ∑' j, g j τ = maassFhat D s k (R₀ + τ * I) * w ^ (-((R₀ : ℂ) + τ * I)) :=
    fun τ ↦ ((hasSum_maassFhat D s k (by simp [R₀])).mul_right _).tsum_eq
  simp_rw [htsum, fun j ↦ (hint j).2.1] at hHS
  rw [maassFPlus, lineInt]
  have := hHS.tsum_eq
  rw [tsum_mul_left] at this
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [← this]; field_simp

lemma norm_maassFhat_line (h : MaassFE D s W) {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    ∃ K : ℝ, ∀ k (τ : ℝ), ∀ x ∈ [[C, C']],
      ‖maassFhat D s k (x + τ * I)‖ ≤ K * Real.exp (-(1 / 5 * |τ|)) := by
  obtain ⟨K, hK⟩ := norm_maassFhat_le h (x₁ := min C C') (x₂ := max C C') (lt_min hC hC')
  refine ⟨K, fun k τ x hx ↦ ?_⟩
  have := hK k (x + τ * I) (by simpa using hx.1) (by simpa using hx.2)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at this
  calc _ ≤ K * Real.exp (-(|τ| / 5)) := this
    _ = K * Real.exp (-(1 / 5 * |τ|)) := by ring_nf

lemma differentiableAt_maassFhat_line (h : MaassFE D s W) (k : ι) {C : ℝ} (hC : 0 < C)
    (τ : ℝ) : DifferentiableAt ℂ (maassFhat D s k) (C + τ * I) :=
  differentiableAt_maassFhat h k (by simpa using hC)

/-- **`F⁺` on the line `Re ρ = C`**, `C > 0`, for `|arg(−iz)| < 1/5`. -/
theorem maassFPlus_eq_lineInt_of (h : MaassFE D s W) (k : ι) {C : ℝ} (hC : 0 < C) {z : ℂ}
    (hz : 0 < z.im) (harg : |arg (-I * z)| < 1 / 5) :
    maassFPlus D s k z = 1 / (2 * π) * lineInt (maassFhat D s k) C (-I * z) := by
  rw [maassFPlus_eq_lineInt D s k hz]
  congr 1
  have hR₀ := maassAbscissa_pos D s
  obtain ⟨K, hK⟩ := norm_maassFhat_line h hR₀ hC
  have hw0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) fun h ↦ by simp [h] at hz
  refine lineInt_shift hw0 (fun ρ hρ ↦ differentiableAt_maassFhat h k ?_) (hK k) harg
  have h1 : min (maassAbscissa D s) C ≤ ρ.re := hρ.1
  have : 0 < min (maassAbscissa D s) C := lt_min hR₀ hC
  linarith

lemma neg_one_div_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [div_im]; simp only [neg_im, one_im, neg_zero, zero_mul, zero_div, neg_re, one_re]
  have := normSq_pos.2 hz0
  rw [zero_sub, neg_mul, one_mul, neg_div, neg_neg]; positivity

/-- **`F⁺(−1/z)` after the substitution `ρ ↦ 2s − ρ`**. -/
theorem maassFPlus_inv_eq (h : MaassFE D s W) (j : ι) {C : ℝ} (hC : C < 2 * s.re) {z : ℂ}
    (hz : 0 < z.im) (harg : |arg (I / z)| < 1 / 5) :
    maassFPlus D s j (-1 / z) = 1 / (2 * π) * ∫ τ : ℝ,
      maassFhat D s j (2 * s - (C + τ * I)) * (I / z) ^ (-(2 * s - (C + τ * I))) := by
  have e : -I * (-1 / z) = I / z := by ring
  rw [maassFPlus_eq_lineInt_of h j (C := 2 * s.re - C) (by linarith) (neg_one_div_im_pos hz)
    (by rw [e]; exact harg), e, lineInt]
  congr 1
  rw [← integral_sub_left_eq_self _ volume (2 * s.im)]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  have : ((2 * s.re - C : ℝ) : ℂ) + ((2 * s.im - τ : ℝ) : ℂ) * I = 2 * s - (C + τ * I) := by
    apply Complex.ext <;> simp <;> ring
  simp only [this]

lemma integrable_maassFhat_line (h : MaassFE D s W) (k : ι) {C : ℝ} (hC : 0 < C) {w : ℂ}
    (hw : w ≠ 0) (harg : |arg w| < 1 / 5) :
    Integrable fun τ : ℝ ↦ maassFhat D s k (C + τ * I) * w ^ (-((C : ℂ) + τ * I)) := by
  obtain ⟨K, hK⟩ := norm_maassFhat_line h hC hC
  exact integrable_lineInt_integrand hw (continuous_line (differentiableAt_maassFhat_line h k hC))
    (fun τ ↦ hK k τ C left_mem_uIcc) harg

lemma integrable_maassFhat_refl (h : MaassFE D s W) (k : ι) {C : ℝ} (hC : C < 2 * s.re) {w : ℂ}
    (hw : w ≠ 0) (harg : |arg w| < 1 / 5) :
    Integrable fun τ : ℝ ↦
      maassFhat D s k (2 * s - (C + τ * I)) * w ^ (-(2 * s - (C + τ * I))) := by
  have hi := (integrable_maassFhat_line h k (C := 2 * s.re - C) (by linarith) hw harg).comp_sub_left
    (2 * s.im)
  refine hi.congr (Eventually.of_forall fun τ ↦ ?_)
  have : ((2 * s.re - C : ℝ) : ℂ) + ((2 * s.im - τ : ℝ) : ℂ) * I = 2 * s - (C + τ * I) := by
    apply Complex.ext <;> simp <;> ring
  simp only [Function.comp, this]

/-- The pointwise identity behind `Ψ = (1/2π) ∫ G z^{−ρ}` in the upper half-plane. -/
lemma maassKernel_upper (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 2 * s.re) {z : ℂ} (hz : 0 < z.im) :
    maassFhat D s k ρ * (-I * z) ^ (-ρ) -
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D s j (2 * s - ρ) * (I / z) ^ (-(2 * s - ρ))) =
      maassG D s k ρ * z ^ (-ρ) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0
  have e1 : (-I * z) ^ (-ρ) = cexp (π * ρ / 2 * I) * z ^ (-ρ) := by
    rw [cpow_eq_of_log hw0 hz0 (log_neg_I_mul hz)]; congr 2; ring
  have e2 : z ^ (-(2 * s)) * (I / z) ^ (-(2 * s - ρ)) =
      cexp (-(π * (2 * s - ρ) / 2) * I) * z ^ (-ρ) := by
    rw [I_div_cpow hz, cpow_neg z (2 * s - ρ), inv_inv]
    have : z ^ (-(2 * s)) * z ^ (2 * s - ρ) = z ^ (-ρ) := by
      rw [← cpow_add _ _ hz0]; congr 1; ring
    rw [show z ^ (-(2 * s)) * (cexp (π / 2 * I * -(2 * s - ρ)) * z ^ (2 * s - ρ)) =
      cexp (π / 2 * I * -(2 * s - ρ)) * (z ^ (-(2 * s)) * z ^ (2 * s - ρ)) by ring, this]
    congr 2; ring
  have hs : z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D s j (2 * s - ρ) * (I / z) ^ (-(2 * s - ρ)))
      = cexp (-(π * (2 * s - ρ) / 2) * I) * z ^ (-ρ) *
        ∑ j, W k j * maassFhat D s j (2 * s - ρ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (W k j * maassFhat D s j (2 * s - ρ)) * e2
  rw [hs, e1, ← maassG_eq_upper h hW k h1 h2]; ring

/-- The pointwise identity behind `Ψ = (1/2π) ∫ G z^{−ρ}` in the lower half-plane. -/
lemma maassKernel_lower (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 2 * s.re) {z : ℂ} (hz : z.im < 0) :
    -(maassFhat (fun k ↦ (D k).reflect) s k ρ * (-I * -z) ^ (-ρ)) +
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat (fun k ↦ (D k).reflect) s j (2 * s - ρ) *
        (I / -z) ^ (-(2 * s - ρ))) =
      maassG D s k ρ * z ^ (-ρ) := by
  set w := -z
  have hw : 0 < w.im := by simp [w, hz]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw0 : w ≠ 0 := neg_ne_zero.2 hz0
  have hIw0 : -I * w ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0
  have e1 : (-I * w) ^ (-ρ) = cexp (π * ρ / 2 * I) * w ^ (-ρ) := by
    rw [cpow_eq_of_log hIw0 hw0 (log_neg_I_mul hw)]; congr 2; ring
  have e2 : w ^ (-(2 * s)) * (I / w) ^ (-(2 * s - ρ)) =
      cexp (-(π * (2 * s - ρ) / 2) * I) * w ^ (-ρ) := by
    rw [I_div_cpow hw, cpow_neg w (2 * s - ρ), inv_inv]
    have : w ^ (-(2 * s)) * w ^ (2 * s - ρ) = w ^ (-ρ) := by
      rw [← cpow_add _ _ hw0]; congr 1; ring
    rw [show w ^ (-(2 * s)) * (cexp (π / 2 * I * -(2 * s - ρ)) * w ^ (2 * s - ρ)) =
      cexp (π / 2 * I * -(2 * s - ρ)) * (w ^ (-(2 * s)) * w ^ (2 * s - ρ)) by ring, this]
    congr 2; ring
  have e3 : z ^ (-(2 * s)) = cexp (-(π * I) * -(2 * s)) * w ^ (-(2 * s)) := by
    rw [← neg_cpow_of_im_pos hw]; simp [w]
  have e4 : w ^ (-ρ) = cexp (π * I * -ρ) * z ^ (-ρ) := neg_cpow_of_im_neg hz (-ρ)
  set F' := maassFhat (fun k ↦ (D k).reflect) s
  have hs : z ^ (-(2 * s)) * ∑ j, W k j * (F' j (2 * s - ρ) * (I / w) ^ (-(2 * s - ρ)))
      = cexp (-(π * I) * -(2 * s)) * cexp (-(π * (2 * s - ρ) / 2) * I) * w ^ (-ρ) *
        ∑ j, W k j * F' j (2 * s - ρ) := by
    rw [e3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (cexp (-(π * I) * -(2 * s)) * W k j * F' j (2 * s - ρ)) * e2
  have x1 : cexp (π * ρ / 2 * I) * cexp (π * I * -ρ) = cexp (-(π * ρ / 2 * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have x2 : cexp (-(π * I) * -(2 * s)) * cexp (-(π * (2 * s - ρ) / 2) * I) *
      cexp (π * I * -ρ) = cexp (π * (2 * s - ρ) / 2 * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hs, e1, e4, ← maassG_eq_lower h hW k h1 h2]
  linear_combination (-(F' k ρ * z ^ (-ρ))) * x1 + (z ^ (-ρ) * ∑ j, W k j * F' j (2 * s - ρ)) * x2

end Rep

/-! ### The kernel integral -/

section Gint

variable [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J} {s : ℂ} {W : Matrix ι ι ℂ}

/-- `(1/2π) ∫ G_k(C + iτ) z^{−(C+iτ)} dτ`. -/
def maassGint (D : ι → MaassCoeffs J) (s : ℂ) (C : ℝ) (k : ι) (z : ℂ) : ℂ :=
  1 / (2 * π) * lineInt (maassG D s k) C z

lemma differentiableAt_maassG (h : MaassFE D s W) (k : ι) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : ρ.re < 2 * s.re) : DifferentiableAt ℂ (maassG D s k) ρ := by
  have h0 := ((maassL0_props h).1 k).differentiableAt (x := ρ - (s - 1 / 2))
  have h1' := ((maassL1_props h).1 k).differentiableAt (x := ρ - (s - 1 / 2))
  exact ((differentiableAt_maassC0 s h1 h2).mul (h0.comp ρ (by fun_prop))).add
    ((differentiableAt_maassC1 s h1 h2).mul (h1'.comp ρ (by fun_prop)))

lemma maassG_line (h : MaassFE D s W) {C : ℝ} (hC0 : 0 < C) (hC : C < 2 * s.re) :
    (∀ k, Continuous fun τ : ℝ ↦ maassG D s k (C + τ * I)) ∧
    ∃ K : ℝ, ∀ k (τ : ℝ), ‖maassG D s k (C + τ * I)‖ ≤
      K * Real.exp (-((π / 2 + 3 / 16) * |τ|)) := by
  refine ⟨fun k ↦ continuous_line fun τ ↦ differentiableAt_maassG h k (by simpa using hC0)
    (by simpa using hC), ?_⟩
  obtain ⟨K, hK⟩ := norm_maassG_le h hC0 hC
  exact ⟨K, fun k τ ↦ by simpa using hK k (C + τ * I) (by simp) (by simp)⟩

/-- `V = {|arg z| < π/2 + 1/8}`. -/
abbrev maassBigSector : Set ℂ := sectorSet (-(π / 2 + 1 / 8)) (π / 2 + 1 / 8)

theorem differentiableOn_maassGint (h : MaassFE D s W) {C : ℝ} (hC0 : 0 < C)
    (hC : C < 2 * s.re) (k : ι) : DifferentiableOn ℂ (maassGint D s C k) maassBigSector := by
  obtain ⟨hcont, K, hK⟩ := maassG_line h hC0 hC
  exact (differentiableOn_lineInt hC0 (hcont k) (hK k) (by linarith)
    (by linarith [Real.pi_gt_three])).const_mul _

theorem norm_maassGint_le (h : MaassFE D s W) {C : ℝ} (hC0 : 0 < C) (hC : C < 2 * s.re) :
    ∃ K : ℝ, ∀ k z, 0 ≤ z.re → z ≠ 0 → ‖maassGint D s C k z‖ ≤ K * ‖z‖ ^ (-C) := by
  obtain ⟨-, K₁, hK₁⟩ := maassG_line h hC0 hC
  set K := max K₁ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ k (τ : ℝ), ‖maassG D s k (C + τ * I)‖ ≤
      K * Real.exp (-((π / 2 + 3 / 16) * |τ|)) := fun k τ ↦
    (hK₁ k τ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨1 / (2 * π) * (K * (2 / (3 / 16))), fun k z hz hz0 ↦ ?_⟩
  have harg : |arg z| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hz
  have hb := norm_lineInt_le hz0 (hK k) (by linarith)
  rw [maassGint, norm_mul]
  have h2 : K * (2 / (π / 2 + 3 / 16 - |arg z|)) ≤ K * (2 / (3 / 16)) := by
    gcongr; linarith
  calc ‖1 / (2 * (π : ℂ))‖ * ‖lineInt (maassG D s k) C z‖
      ≤ 1 / (2 * π) * (K * (2 / (π / 2 + 3 / 16 - |arg z|)) * ‖z‖ ^ (-C)) := by
        gcongr
        · simp [abs_of_pos Real.pi_pos]
    _ ≤ 1 / (2 * π) * (K * (2 / (3 / 16)) * ‖z‖ ^ (-C)) := by gcongr
    _ = _ := by ring

/-- `Ψ⁺_k(z) = F⁺_k(z) − z^{−2s} Σ_j W_{kj} F⁺_j(−1/z)`. -/
def maassPsiPlus (D : ι → MaassCoeffs J) (s : ℂ) (W : Matrix ι ι ℂ) (k : ι) (z : ℂ) : ℂ :=
  maassFPlus D s k z - z ^ (-(2 * s)) * ∑ j, W k j * maassFPlus D s j (-1 / z)

/-- `Ψ⁻_k(z) = F⁻_k(z) − z^{−2s} Σ_j W_{kj} F⁻_j(−1/z)`. -/
def maassPsiMinus (D : ι → MaassCoeffs J) (s : ℂ) (W : Matrix ι ι ℂ) (k : ι) (z : ℂ) : ℂ :=
  maassFMinus D s k z - z ^ (-(2 * s)) * ∑ j, W k j * maassFMinus D s j (-1 / z)

lemma abs_arg_neg_I_mul_lt {z : ℂ} (hz : z ∈ maassSector) : |arg (-I * z)| < 1 / 8 := by
  rw [arg_neg_I_mul (im_pos_of_mem_maassSector hz), abs_lt]
  constructor <;> linarith [hz.2.1, hz.2.2]

lemma abs_arg_I_div_lt {z : ℂ} (hz : z ∈ maassSector) : |arg (I / z)| < 1 / 8 := by
  rw [arg_I_div (im_pos_of_mem_maassSector hz), abs_lt]
  constructor <;> linarith [hz.2.1, hz.2.2]

/-- **`Ψ⁺ = (1/2π) ∫ G z^{−ρ}` on the sector `S'`.** -/
theorem maassPsiPlus_eq_Gint (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {C : ℝ}
    (hC0 : 0 < C) (hC : C < 2 * s.re) {z : ℂ} (hz : z ∈ maassSector) :
    maassPsiPlus D s W k z = maassGint D s C k z := by
  have hzim := im_pos_of_mem_maassSector hz
  have hz0 : z ≠ 0 := hz.1
  have harg1 := abs_arg_neg_I_mul_lt hz
  have harg2 := abs_arg_I_div_lt hz
  have hw0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz0
  have hIz0 : I / z ≠ 0 := div_ne_zero I_ne_zero hz0
  have hj : ∀ j, maassFPlus D s j (-1 / z) = 1 / (2 * π) * ∫ τ : ℝ,
      maassFhat D s j (2 * s - (C + τ * I)) * (I / z) ^ (-(2 * s - (C + τ * I))) :=
    fun j ↦ maassFPlus_inv_eq h j hC hzim (by linarith)
  have I1 := integrable_maassFhat_line h k hC0 hw0 (by linarith)
  have I2 := fun j ↦ integrable_maassFhat_refl h j hC hIz0 (by linarith)
  rw [maassPsiPlus, maassFPlus_eq_lineInt_of h k hC0 hzim (by linarith)]
  simp_rw [hj]
  have hsum : ∑ j, W k j * (1 / (2 * π) * ∫ τ : ℝ,
      maassFhat D s j (2 * s - (C + τ * I)) * (I / z) ^ (-(2 * s - (C + τ * I)))) =
      1 / (2 * π) * ∑ j, W k j * ∫ τ : ℝ,
        maassFhat D s j (2 * s - (C + τ * I)) * (I / z) ^ (-(2 * s - (C + τ * I))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∫ τ : ℝ, (maassFhat D s k (C + τ * I) * (-I * z) ^ (-((C : ℂ) + τ * I)) -
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D s j (2 * s - (C + τ * I)) *
        (I / z) ^ (-(2 * s - (C + τ * I))))) =
      lineInt (maassFhat D s k) C (-I * z) - z ^ (-(2 * s)) * ∑ j, W k j * ∫ τ : ℝ,
        maassFhat D s j (2 * s - (C + τ * I)) * (I / z) ^ (-(2 * s - (C + τ * I))) := by
    rw [integral_sub I1 ((integrable_finsetSum _ fun j _ ↦ (I2 j).const_mul _).const_mul _),
      integral_const_mul, integral_finsetSum _ fun j _ ↦ (I2 j).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have hker : ∀ τ : ℝ, maassFhat D s k (C + τ * I) * (-I * z) ^ (-((C : ℂ) + τ * I)) -
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D s j (2 * s - (C + τ * I)) *
        (I / z) ^ (-(2 * s - (C + τ * I)))) =
      maassG D s k (C + τ * I) * z ^ (-((C : ℂ) + τ * I)) := fun τ ↦
    maassKernel_upper h hW k (by simpa using hC0) (by simpa using hC) hzim
  simp_rw [hker] at hint
  rw [hsum, maassGint, show lineInt (maassG D s k) C z = _ from hint]
  simp only [lineInt]
  ring

lemma neg_one_div_im_neg {z : ℂ} (hz : z.im < 0) : (-1 / z).im < 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [div_im]; simp only [neg_im, one_im, neg_zero, zero_mul, zero_div, neg_re, one_re]
  have := normSq_pos.2 hz0
  rw [zero_sub, neg_mul, one_mul, neg_div, neg_neg]
  exact div_neg_of_neg_of_pos hz this

/-- **`Ψ⁻ = (1/2π) ∫ G z^{−ρ}` on the sector `−S'`.** -/
theorem maassPsiMinus_eq_Gint (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {C : ℝ}
    (hC0 : 0 < C) (hC : C < 2 * s.re) {z : ℂ} (hz : -z ∈ maassSector) :
    maassPsiMinus D s W k z = maassGint D s C k z := by
  have hr := h.reflect
  have hwim := im_pos_of_mem_maassSector hz
  have hzim : z.im < 0 := by simpa using hwim
  have hw0 : -z ≠ 0 := hz.1
  have harg1 := abs_arg_neg_I_mul_lt hz
  have harg2 := abs_arg_I_div_lt hz
  have hIw0 : -I * -z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hw0
  have hIz0 : I / -z ≠ 0 := div_ne_zero I_ne_zero hw0
  set D' : ι → MaassCoeffs J := fun k ↦ (D k).reflect
  have hj : ∀ j, maassFMinus D s j (-1 / z) = -(1 / (2 * π) * ∫ τ : ℝ,
      maassFhat D' s j (2 * s - (C + τ * I)) * (I / -z) ^ (-(2 * s - (C + τ * I)))) := by
    intro j
    rw [maassFMinus_eq, show -(-1 / z) = -1 / -z by ring]
    rw [maassFPlus_inv_eq hr j hC hwim (by linarith)]
  have I1 := integrable_maassFhat_line hr k hC0 hIw0 (by linarith)
  have I2 := fun j ↦ integrable_maassFhat_refl hr j hC hIz0 (by linarith)
  rw [maassPsiMinus, maassFMinus_eq, maassFPlus_eq_lineInt_of hr k hC0 hwim (by linarith)]
  simp_rw [hj]
  have hsum : ∑ j, W k j * -(1 / (2 * π) * ∫ τ : ℝ,
      maassFhat D' s j (2 * s - (C + τ * I)) * (I / -z) ^ (-(2 * s - (C + τ * I)))) =
      -(1 / (2 * π) * ∑ j, W k j * ∫ τ : ℝ,
        maassFhat D' s j (2 * s - (C + τ * I)) * (I / -z) ^ (-(2 * s - (C + τ * I)))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∫ τ : ℝ, (-(maassFhat D' s k (C + τ * I) * (-I * -z) ^ (-((C : ℂ) + τ * I))) +
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D' s j (2 * s - (C + τ * I)) *
        (I / -z) ^ (-(2 * s - (C + τ * I))))) =
      -lineInt (maassFhat D' s k) C (-I * -z) + z ^ (-(2 * s)) * ∑ j, W k j * ∫ τ : ℝ,
        maassFhat D' s j (2 * s - (C + τ * I)) * (I / -z) ^ (-(2 * s - (C + τ * I))) := by
    have I1' : Integrable fun τ : ℝ ↦
        -(maassFhat D' s k (C + τ * I) * (-I * -z) ^ (-((C : ℂ) + τ * I))) := I1.neg
    rw [integral_add I1' ((integrable_finsetSum _ fun j _ ↦ (I2 j).const_mul _).const_mul _),
      integral_neg, integral_const_mul, integral_finsetSum _ fun j _ ↦ (I2 j).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have hker : ∀ τ : ℝ, -(maassFhat D' s k (C + τ * I) * (-I * -z) ^ (-((C : ℂ) + τ * I))) +
      z ^ (-(2 * s)) * ∑ j, W k j * (maassFhat D' s j (2 * s - (C + τ * I)) *
        (I / -z) ^ (-(2 * s - (C + τ * I)))) =
      maassG D s k (C + τ * I) * z ^ (-((C : ℂ) + τ * I)) := fun τ ↦
    maassKernel_lower h hW k (by simpa using hC0) (by simpa using hC) hzim
  simp_rw [hker] at hint
  rw [hsum, maassGint, show lineInt (maassG D s k) C z = _ from hint]
  simp only [lineInt]
  ring

lemma differentiableOn_cpow_neg_two_s (s : ℂ) {U : Set ℂ} (hU : U ⊆ slitPlane) :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (-(2 * s))) U := fun z hz ↦
  (differentiableAt_id.cpow (differentiableAt_const _) (hU hz)).differentiableWithinAt

lemma upper_subset_slitPlane : {z : ℂ | 0 < z.im} ⊆ slitPlane := fun z hz ↦
  mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))

lemma lower_subset_slitPlane : {z : ℂ | z.im < 0} ⊆ slitPlane := fun z hz ↦
  mem_slitPlane_iff.2 (Or.inr (ne_of_lt hz))

lemma differentiableOn_neg_one_div {U : Set ℂ} (hU : ∀ z ∈ U, z ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ ↦ -1 / z) U := fun z hz ↦
  ((differentiableAt_const _).div differentiableAt_id (hU z hz)).differentiableWithinAt

omit [DecidableEq ι] in
theorem differentiableOn_maassFMinus (k : ι) :
    DifferentiableOn ℂ (maassFMinus D s k) {z | z.im < 0} := by
  have : maassFMinus D s k = fun z ↦ -maassFPlus (fun k ↦ (D k).reflect) s k (-z) :=
    funext (maassFMinus_eq D s k)
  rw [this]
  refine ((differentiableOn_maassFPlus _ s k).comp (differentiableOn_neg _) fun z hz ↦ ?_).neg
  simp only [mem_ofPred_eq, neg_im] at hz ⊢; linarith

omit [DecidableEq ι] in
theorem differentiableOn_maassPsiPlus (k : ι) :
    DifferentiableOn ℂ (maassPsiPlus D s W k) {z | 0 < z.im} := by
  refine (differentiableOn_maassFPlus D s k).sub
    ((differentiableOn_cpow_neg_two_s s upper_subset_slitPlane).mul
      (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul ?_))
  exact (differentiableOn_maassFPlus D s j).comp
    (differentiableOn_neg_one_div fun z hz h0 ↦ by simp [h0] at hz)
    fun z hz ↦ neg_one_div_im_pos hz

omit [DecidableEq ι] in
theorem differentiableOn_maassPsiMinus (k : ι) :
    DifferentiableOn ℂ (maassPsiMinus D s W k) {z | z.im < 0} := by
  refine (differentiableOn_maassFMinus k).sub
    ((differentiableOn_cpow_neg_two_s s lower_subset_slitPlane).mul
      (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul ?_))
  exact (differentiableOn_maassFMinus j).comp
    (differentiableOn_neg_one_div fun z hz h0 ↦ by simp [h0] at hz)
    fun z hz ↦ neg_one_div_im_neg hz

lemma mem_maassSector_seq (n : ℕ) : I + I / 2 / (n + 1) ∈ maassSector := by
  have e : I + I / 2 / (n + 1) = ((1 + 1 / (2 * (n + 1)) : ℝ) : ℂ) * I := by
    push_cast; field_simp
  have hr : (0 : ℝ) < 1 + 1 / (2 * (n + 1)) := by positivity
  rw [e]
  refine ⟨mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero, ?_, ?_⟩ <;>
    rw [arg_real_mul I hr, arg_I] <;> linarith

lemma upperSector_props :
    IsOpen (sectorSet 0 (π / 2 + 1 / 8)) ∧ IsPreconnected (sectorSet 0 (π / 2 + 1 / 8)) ∧
    sectorSet 0 (π / 2 + 1 / 8) ⊆ {z | 0 < z.im} ∧ sectorSet 0 (π / 2 + 1 / 8) ⊆ maassBigSector ∧
    I ∈ sectorSet 0 (π / 2 + 1 / 8) := by
  refine ⟨isOpen_sectorSet (by linarith [Real.pi_gt_three]),
    isPreconnected_sectorSet (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]),
    fun z hz ↦ im_pos_of_arg hz.2.1 (by linarith [hz.2.2, Real.pi_gt_three]),
    fun z hz ↦ ⟨hz.1, by linarith [hz.2.1, Real.pi_pos], hz.2.2⟩, I_ne_zero, ?_, ?_⟩ <;>
    rw [arg_I] <;> linarith [Real.pi_pos]

lemma lowerSector_props :
    IsOpen (sectorSet (-(π / 2 + 1 / 8)) 0) ∧ IsPreconnected (sectorSet (-(π / 2 + 1 / 8)) 0) ∧
    sectorSet (-(π / 2 + 1 / 8)) 0 ⊆ {z | z.im < 0} ∧
    sectorSet (-(π / 2 + 1 / 8)) 0 ⊆ maassBigSector ∧ -I ∈ sectorSet (-(π / 2 + 1 / 8)) 0 := by
  refine ⟨isOpen_sectorSet (by linarith [Real.pi_pos]),
    isPreconnected_sectorSet (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos]),
    fun z hz ↦ arg_neg_iff.1 hz.2.2,
    fun z hz ↦ ⟨hz.1, hz.2.1, by linarith [hz.2.2, Real.pi_pos]⟩,
    neg_ne_zero.2 I_ne_zero, ?_, ?_⟩ <;>
    rw [arg_neg_I] <;> linarith [Real.pi_pos]

theorem maassPsiPlus_eqOn (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {C : ℝ}
    (hC0 : 0 < C) (hC : C < 2 * s.re) :
    EqOn (maassPsiPlus D s W k) (maassGint D s C k) (sectorSet 0 (π / 2 + 1 / 8)) := by
  obtain ⟨hU, hUc, hUH, hUV, hI⟩ := upperSector_props
  exact eqOn_of_seq hU hUc ((differentiableOn_maassPsiPlus k).mono hUH)
    ((differentiableOn_maassGint h hC0 hC k).mono hUV) hI (div_ne_zero I_ne_zero two_ne_zero)
    fun n ↦ maassPsiPlus_eq_Gint h hW k hC0 hC (mem_maassSector_seq n)

theorem maassPsiMinus_eqOn (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {C : ℝ}
    (hC0 : 0 < C) (hC : C < 2 * s.re) :
    EqOn (maassPsiMinus D s W k) (maassGint D s C k) (sectorSet (-(π / 2 + 1 / 8)) 0) := by
  obtain ⟨hU, hUc, hUH, hUV, hI⟩ := lowerSector_props
  refine eqOn_of_seq hU hUc ((differentiableOn_maassPsiMinus k).mono hUH)
    ((differentiableOn_maassGint h hC0 hC k).mono hUV) hI
    (neg_ne_zero.2 (div_ne_zero I_ne_zero two_ne_zero)) fun n ↦ ?_
  refine maassPsiMinus_eq_Gint h hW k hC0 hC ?_
  rw [show -(-I + -(I / 2) / (n + 1)) = I + I / 2 / (n + 1) by ring]
  exact mem_maassSector_seq n

theorem maassGint_eqOn (h : MaassFE D s W) (hW : W * W = 1) (k : ι) {C C' : ℝ}
    (hC0 : 0 < C) (hC : C < 2 * s.re) (hC0' : 0 < C') (hC' : C' < 2 * s.re) :
    EqOn (maassGint D s C k) (maassGint D s C' k) maassBigSector := by
  obtain ⟨-, -, -, hUV, hI⟩ := upperSector_props
  refine eqOn_of_seq (isOpen_sectorSet (by linarith [Real.pi_gt_three]))
    (isPreconnected_sectorSet (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]))
    (differentiableOn_maassGint h hC0 hC k) (differentiableOn_maassGint h hC0' hC' k) (hUV hI)
    (div_ne_zero I_ne_zero two_ne_zero) fun n ↦ ?_
  rw [← maassPsiPlus_eq_Gint h hW k hC0 hC (mem_maassSector_seq n),
    maassPsiPlus_eq_Gint h hW k hC0' hC' (mem_maassSector_seq n)]

end Gint

/-! ### The main theorem -/

/-- **Period functions of vectors of Maass forms.** Let `D k` (`k ∈ ι`, `ι` finite) be K-Bessel
coefficient data (frequencies `λ`, coefficients `c_λ`, `|λ| ≥ δ > 0`, `Σ |c_λ| |λ|^{−M} < ∞`),
`Re s > 0`, `W² = 1`, and suppose `φ₀(1/y) = y W φ₀(y)`, `φ₁(1/y) = −y W φ₁(y)` for `y > 0`
(`MaassFE`). Then `Ψ(z) = F(z) − z^{−2s} W F(−1/z)` (with `F = F⁺` on `Im z > 0` and `F = F⁻` on
`Im z < 0`) extends to a holomorphic function on `ℂ ∖ (−∞, 0]` which is `O(|z|^{−C})` uniformly on
`Re z ≥ 0` for every `0 < C < 2 Re s`. -/
theorem maass_period_function [Countable J] [DecidableEq ι] (D : ι → MaassCoeffs J) (s : ℂ)
    (W : Matrix ι ι ℂ)
    (hs : 0 < s.re) (hW : W * W = 1) (h : MaassFE D s W) :
    ∃ Φ : ι → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (Φ k) slitPlane) ∧
      (∀ k z, 0 < z.im →
        Φ k z = maassFPlus D s k z - z ^ (-(2 * s)) * ∑ j, W k j * maassFPlus D s j (-1 / z)) ∧
      (∀ k z, z.im < 0 →
        Φ k z = maassFMinus D s k z - z ^ (-(2 * s)) * ∑ j, W k j * maassFMinus D s j (-1 / z)) ∧
      ∀ C : ℝ, 0 < C → C < 2 * s.re →
        ∃ K : ℝ, ∀ k z, 0 ≤ z.re → z ≠ 0 → ‖Φ k z‖ ≤ K * ‖z‖ ^ (-C) := by
  classical
  have hσ : s.re < 2 * s.re := by linarith
  set Φ : ι → ℂ → ℂ := fun k z ↦ if 0 < z.im then maassPsiPlus D s W k z
    else if z.im < 0 then maassPsiMinus D s W k z else maassGint D s s.re k z
  have hV : ∀ k, ∀ z ∈ maassBigSector, Φ k z = maassGint D s s.re k z := by
    intro k z hz
    simp only [Φ]
    split_ifs with h1 h2
    · refine maassPsiPlus_eqOn h hW k hs hσ ⟨hz.1, ?_, hz.2.2⟩
      rcases (arg_nonneg_iff.2 h1.le).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (arg_eq_zero_iff.1 h'.symm).2 (ne_of_gt h1)
    · exact maassPsiMinus_eqOn h hW k hs hσ ⟨hz.1, hz.2.1, arg_neg_iff.2 h2⟩
    · rfl
  have hVopen : IsOpen maassBigSector := isOpen_sectorSet (by linarith [Real.pi_gt_three])
  refine ⟨Φ, fun k z hz ↦ ?_, fun k z hz ↦ ?_, fun k z hz ↦ ?_, fun C hC0 hC ↦ ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · have hU : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      refine ((differentiableOn_maassPsiMinus (D := D) (s := s) (W := W) k).differentiableAt
        (hU.mem_nhds h1))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds h1] with w hw
      simp only [Φ, if_neg (not_lt.2 (le_of_lt hw)), if_pos (show w.im < 0 from hw)]
    · have hre : 0 < z.re := by
        rcases mem_slitPlane_iff.1 hz with h' | h'
        · exact h'
        · exact absurd h1 h'
      have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
      have hmem : z ∈ maassBigSector := by
        have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
        exact ⟨hz0, by linarith [neg_abs_le (arg z)], by linarith [le_abs_self (arg z)]⟩
      refine ((differentiableOn_maassGint h hs hσ k).differentiableAt (hVopen.mem_nhds hmem))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hVopen.mem_nhds hmem] with w hw
      exact hV k w hw
    · have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      refine ((differentiableOn_maassPsiPlus (D := D) (s := s) (W := W) k).differentiableAt
        (hU.mem_nhds h1))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds h1] with w hw
      simp only [Φ, if_pos (show 0 < w.im from hw)]
  · simp only [Φ, if_pos hz]; rfl
  · simp only [Φ, if_neg (not_lt.2 (le_of_lt hz)), if_pos hz]; rfl
  · obtain ⟨K, hK⟩ := norm_maassGint_le h hC0 hC
    refine ⟨K, fun k z hz hz0 ↦ ?_⟩
    have harg : |arg z| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hz
    have hmem : z ∈ maassBigSector :=
      ⟨hz0, by linarith [neg_abs_le (arg z)], by linarith [le_abs_self (arg z)]⟩
    rw [hV k z hmem, maassGint_eqOn h hW k hs hσ hC0 hC hmem]
    exact hK k z hz hz0


end QSeries.Analytic
