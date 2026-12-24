module

public import MockTheta.Z10P300
public import MockTheta.Z10Saddle
public import QSeries.Analytic.RectSum
import Mathlib.Tactic

/-!
# v231 Theorem 241: the sum over the blocks as one contour integral plus `O(1)`

For `|z| = 1` with `z^m = e^{2πiα}`: with `n = jm + r`, `zⁿ = z^r e^{2πiαj}`, so
`F(z; q) = Σ_{j≥0} F_z(j)` with `F_z(x) = e^{2πiαx}Σ_{r<m} z^r f_r(x)` (`z10_F`, Lemma P300 (a)
for general `z`; `f_r = z8_f`). Lemma P300 (b) and Lemma P302 (d) give, with `T = m²t`,
`X = Tx = s + iY`, `|Y| ≤ 3`:
`|F_z(x)| ≤ K e^{(U(s) + 3Y²/4 − 2παY)/T}` (`z10_bound_F`).

`z10_main`: for `|α| ≤ ½` and any height `|c| ≤ 3`, with `J = ⌈7/T⌉`,
`F(z; q) = ∫_{1/2}^{J+1/2} F_z(x + ic/T) dx + i∫_0^{c/T} F_z(½ + iy) dy + O(1)`.
In place of Lemma P301 (the summation formula with infinite paths), the sum `Σ_{1≤j≤J} F_z(j)`
is the boundary integral of `F_z(x)/(e^{2πix} − 1)` over `[½, J + ½] × [−η, η]`, `η = 1/(10T)`
(`QSeries.Analytic.sum_eq_rectInt_mul_sumKer`), and the top side is moved to height `c/T` by
Cauchy's theorem; the kernel parts, the right side (`Re X ≥ 7`), the block `j = 0` and the
tail `j > J` are `O(1)`, with the exponents of the addendum (`−2πy₀ + πy₀ + π²/60 + 3y₀²/4 < 0`
for `y₀ = 1/10`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 QSeries.Analytic

/-- `F_z(x) = e^{2πiαx} Σ_{r<m} z^r f_r(x)`. -/
def z10_F (m : ℕ) (ζ : ℂ) (t : ℝ) (z : ℂ) (α : ℝ) (x : ℂ) : ℂ :=
  cexp (2 * π * I * α * x) * ∑ r ∈ range m, z ^ r * z8_f m ζ t r x

lemma z10_differentiableOn_F {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) (z : ℂ) (α : ℝ) : DifferentiableOn ℂ (z10_F m ζ t z α) (z8_Om m) := by
  have : z10_F m ζ t z α = fun x ↦ cexp (2 * π * I * α * x) * ∑ r ∈ range m,
      z ^ r * z8_f m ζ t r x := rfl
  rw [this]
  refine DifferentiableOn.mul (by fun_prop) (DifferentiableOn.fun_sum fun r _ ↦ ?_)
  exact (z8_differentiableOn_f hm hζ ht r).const_mul _

lemma z10_contAt_F {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    (z : ℂ) (α : ℝ) {x : ℂ} (hx : 0 ≤ x.re) : ContinuousAt (z10_F m ζ t z α) x := by
  have hmem : x ∈ z8_Om m := by
    change -(1 / (2 * (m : ℝ))) < x.re
    have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  exact ((z10_differentiableOn_F hm hζ ht z α).differentiableAt
    ((z8_isOpen_Om m).mem_nhds hmem)).continuousAt

/-- **Lemma P300 (a)** for general `z`: `F(z; q) = Σ_{j≥0} F_z(j)`. -/
theorem z10_hasSum_blocks {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) {z : ℂ} (hz : ‖z‖ = 1) {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α)) :
    HasSum (fun j : ℕ ↦ z10_F m ζ t z α j) (Fz z (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have : NeZero m := ⟨hm.ne'⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hs0 := z8_summable_terms (z8_norm_q hm hζ ht)
  have hs : Summable fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n := by
    refine Summable.of_norm_bounded (summable_norm_iff.2 hs0) fun n ↦ ?_
    rw [mul_assoc, norm_mul, norm_pow, hz, one_pow, one_mul]
  have h1 : HasSum (fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n) (Fz z q) := by
    rw [Fz]; exact hs.hasSum
  replace h1 := (Nat.divModEquiv m).symm.hasSum_iff.mpr h1
  refine h1.prod_fiberwise fun j ↦ ?_
  have : z10_F m ζ t z α j = ∑ r : Fin m, (fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n)
      ((Nat.divModEquiv m).symm (j, r)) := by
    rw [z10_F, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.divModEquiv_symm_apply]
    rw [z8_f_nat hodd hζ ht r.2 j]
    have hzj : z ^ (j * m + (r : ℕ)) = cexp (2 * π * I * α * j) * z ^ (r : ℕ) := by
      rw [pow_add, mul_comm j m, pow_mul, hzm, ← Complex.exp_nat_mul]; congr 2; ring
    rw [hzj]; ring
  rw [this]
  exact hasSum_fintype _

/-- The bound for `F_z`: `|F_z(x)| ≤ K e^{(U(s) + 3Y²/4 − 2παY)/T}`, `X = Tx = s + iY`,
`s ≥ 0`, `|Y| ≤ 3`. -/
def z10_HB (m : ℕ) (ζ : ℂ) (K t₁ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∀ x : ℂ, 0 ≤ x.re →
    |(m : ℝ) ^ 2 * t * x.im| ≤ 3 →
    ‖z10_F m ζ t z α x‖ ≤ K * Real.exp (((z8_U (((m : ℝ) ^ 2 * t * x.re : ℝ) : ℂ)).re +
      3 * ((m : ℝ) ^ 2 * t * x.im) ^ 2 / 4 - 2 * π * α * ((m : ℝ) ^ 2 * t * x.im)) /
        ((m : ℝ) ^ 2 * t))

theorem z10_bound_F {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ z10_HB m ζ K t₁ := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_f hodd hζ
  have hm := hodd.pos
  refine ⟨m * K, t₁, by positivity, ht₁, fun t ht ht1 z hz α x hx hxi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  have hX : (m : ℂ) ^ 2 * t * x = (T : ℂ) * x := by rw [hT]; push_cast; ring
  have hre : ((m : ℂ) ^ 2 * t * x).re = T * x.re := by rw [hX, re_ofReal_mul]
  have him : ((m : ℂ) ^ 2 * t * x).im = T * x.im := by rw [hX, im_ofReal_mul]
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * t * x).re := by rw [hre]; positivity
  have hXim : |((m : ℂ) ^ 2 * t * x).im| ≤ 3 := by rw [him]; exact hxi
  have hU : (z8_U ((m : ℂ) ^ 2 * t * x)).re ≤ (z8_U ((T * x.re : ℝ) : ℂ)).re +
      3 * (T * x.im) ^ 2 / 4 := by
    have h := z10_re_U_le (s := T * x.re) (by positivity) (y := T * x.im)
      (by linarith [Real.pi_gt_three])
    have e : ((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I = (m : ℂ) ^ 2 * t * x := by
      rw [hX]; apply Complex.ext <;> simp
    rwa [e] at h
  have he : ‖cexp (2 * π * I * α * x)‖ = Real.exp (-(2 * π * α * (T * x.im)) / T) := by
    rw [Complex.norm_exp]; congr 1
    field_simp
    simp
  rw [z10_F, norm_mul, he]
  calc Real.exp (-(2 * π * α * (T * x.im)) / T) * ‖∑ r ∈ range m, z ^ r * z8_f m ζ t r x‖ ≤
        Real.exp (-(2 * π * α * (T * x.im)) / T) * ∑ r ∈ range m,
          K * Real.exp (((z8_U ((T * x.re : ℝ) : ℂ)).re + 3 * (T * x.im) ^ 2 / 4) / T) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr ↦ ?_)
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
        refine (hb t ht ht1 r (mem_range.1 hr) x hXre hXim).trans ?_
        gcongr
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        rw [show ((z8_U ((T * x.re : ℝ) : ℂ)).re + 3 * (T * x.im) ^ 2 / 4 -
          2 * π * α * (T * x.im)) / T = -(2 * π * α * (T * x.im)) / T +
            ((z8_U ((T * x.re : ℝ) : ℂ)).re + 3 * (T * x.im) ^ 2 / 4) / T by ring,
          Real.exp_add]
        ring

end MockTheta.Z10
