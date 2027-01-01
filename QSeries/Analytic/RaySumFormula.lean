module

public import QSeries.Analytic.RectSum
public import QSeries.Analytic.RaySector
public import QSeries.Analytic.QuadCauchy
import Mathlib.Tactic

/-!
# `Σ_{j ≥ 1} F(j)` as an integral plus two rays (Abel–Plana with rotated rays)

For an entire `F` with a Gaussian bound `‖F(z)‖ ≤ Ce^{−κ(Re z − ½)²}` on the region
`Re z ≥ ½`, `|Im z| ≤ η + m(Re z − ½)` (`η, m, κ > 0`), with `K(z) = (e^{2πiz} − 1)⁻¹`
(`sumKer`), `b± = ½ ± iη`, `d± = 1 ± im`:

  `Σ_{j≥1} F(j) = ∫₀^∞ F(½ + r) dr + ∫₀^∞ F(b₋ + rd₋)K(b₋ + rd₋)d₋ dr
      − ∫₀^∞ F(b₊ + rd₊)(K(b₊ + rd₊) + 1)d₊ dr − i∫_{−η}^0 F(½ + iy)K(½ + iy) dy
      − i∫_0^η F(½ + iy)(K(½ + iy) + 1) dy`   (`hasSum_eq_ray_contour`).

Proof: `sum_eq_shifted_contour` (main line on the real axis, kernel lines at `Im z = ±η`),
`J → ∞` (the right sides vanish), and the kernel lines are rotated onto the rays
`b± + ℝ₊d±` by `ray_rotate_of_sector_bound`, the kernels being bounded by
`1/(e^{2πη} − 1)` off the strip. In the rays the kernels decay like `e^{−2π|Im z|}`, which makes
the formula useful when `F` is large near the real axis.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The region `Re z ≥ ½`, `|Im z| ≤ η + m(Re z − ½)`. -/
def raySumRegion (η m : ℝ) (z : ℂ) : Prop := 1 / 2 ≤ z.re ∧ |z.im| ≤ η + m * (z.re - 1 / 2)

/-- The kernel bound `1/(e^{2πη} − 1)`. -/
def raySumB (η : ℝ) : ℝ := 1 / (Real.exp (2 * π * η) - 1)

lemma raySumB_pos {η : ℝ} (hη : 0 < η) : 0 < raySumB η := by
  unfold raySumB
  have : 1 < Real.exp (2 * π * η) := Real.one_lt_exp_iff.2 (by positivity)
  exact one_div_pos.2 (by linarith)

lemma norm_sumKer_le_B {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : z.im ≤ -η) :
    ‖sumKer z‖ ≤ raySumB η := by
  have h0 : z.im < 0 := by linarith
  refine (norm_sumKer_le_of_im_neg h0).trans ?_
  unfold raySumB
  have h1 : 1 < Real.exp (2 * π * η) := Real.one_lt_exp_iff.2 (by positivity)
  have h2 : Real.exp (2 * π * η) ≤ Real.exp (-(2 * π * z.im)) := by
    gcongr; nlinarith [Real.pi_pos]
  gcongr

lemma norm_sumKer_add_one_le_B {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : η ≤ z.im) :
    ‖sumKer z + 1‖ ≤ raySumB η := by
  have h0 : 0 < z.im := by linarith
  refine (norm_sumKer_add_one_le_of_im_pos h0).trans ?_
  unfold raySumB
  have h1 : 1 < Real.exp (2 * π * η) := Real.one_lt_exp_iff.2 (by positivity)
  have h2 : Real.exp (2 * π * η) ≤ Real.exp (2 * π * z.im) := by gcongr
  gcongr

lemma differentiableAt_sumKer {z : ℂ} (hz : z.im ≠ 0) : DifferentiableAt ℂ sumKer z := by
  unfold sumKer
  refine DifferentiableAt.inv (by fun_prop) ?_
  rw [sub_ne_zero]
  exact exp_two_pi_I_ne_one (ne_int_of_im_ne hz)

/-- A half-line integral `∫₀^J g(b + r) dr → ∫₀^∞` and equals the integral over `[½, J + ½]`. -/
lemma raySum_line_tendsto {g : ℂ → ℂ} {c : ℝ} (hi : IntegrableOn
    (fun r : ℝ ↦ g ((((1 / 2 : ℝ) : ℂ) + (c : ℂ) * I) + (r : ℂ) * 1) * 1) (Ioi 0)) :
    Tendsto (fun J : ℕ ↦ ∫ x : ℝ in (1 / 2)..(J + 1 / 2), g (x + c * I)) atTop
      (𝓝 (∫ r in Ioi (0 : ℝ), g ((((1 / 2 : ℝ) : ℂ) + (c : ℂ) * I) + (r : ℂ) * 1) * 1)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop
  refine h.congr fun J ↦ ?_
  have := intervalIntegral.integral_comp_add_left
    (fun x : ℝ ↦ g (x + c * I)) (a := 0) (b := (J : ℝ)) (1 / 2)
  simp only [add_zero] at this
  rw [add_comm (1 / 2 : ℝ) (J : ℝ)] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [mul_one]; push_cast; ring_nf

/-- **`Σ_{j≥1} F(j)` as an integral along `[½, ∞)` plus two rays.** -/
theorem hasSum_eq_ray_contour {F : ℂ → ℂ} (hF : Differentiable ℂ F) {η m C κ : ℝ}
    (hη : 0 < η) (hm : 0 < m) (hκ : 0 < κ)
    (hb : ∀ z : ℂ, raySumRegion η m z → ‖F z‖ ≤ C * Real.exp (-(κ * (z.re - 1 / 2) ^ 2))) :
    HasSum (fun j : ℕ ↦ F ((j : ℂ) + 1))
      ((∫ r in Ioi (0 : ℝ), F (((1 / 2 : ℝ) : ℂ) + r)) +
        (∫ r in Ioi (0 : ℝ), F ((((1 / 2 : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) + r * (1 - m * I)) *
          sumKer ((((1 / 2 : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I) + r * (1 - m * I)) * (1 - m * I)) -
        (∫ r in Ioi (0 : ℝ), F ((((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I) + r * (1 + m * I)) *
          (sumKer ((((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I) + r * (1 + m * I)) + 1) * (1 + m * I)) -
        I * (∫ y : ℝ in (-η)..0, F (((1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..η, F (((1 / 2 : ℝ) : ℂ) + y * I) *
          (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1))) := by
  have hB := raySumB_pos hη
  set B := raySumB η
  have hC : 0 ≤ C := by
    have h := hb ((1 / 2 : ℝ) : ℂ) ⟨by simp, by simp; exact hη.le⟩
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
  set bm : ℂ := ((1 / 2 : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I
  set bp : ℂ := ((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I
  set gL : ℂ → ℂ := fun z ↦ F z * sumKer z
  set gU : ℂ → ℂ := fun z ↦ F z * (sumKer z + 1)
  -- sector points
  have hsecL : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → raySumRegion η m (bm + a * 1 + c * (1 - m * I)) ∧
      (bm + a * 1 + c * (1 - m * I)).im ≤ -η ∧
      (bm + a * 1 + c * (1 - m * I)).re - 1 / 2 = a + c := by
    intro a c ha hc
    have hre : (bm + a * 1 + c * (1 - m * I)).re = 1 / 2 + a + c := by simp [bm]
    have him : (bm + a * 1 + c * (1 - m * I)).im = -η - c * m := by simp [bm]; ring
    refine ⟨⟨by rw [hre]; linarith, ?_⟩, by rw [him]; nlinarith, by rw [hre]; ring⟩
    rw [him, hre, abs_of_nonpos (by nlinarith)]; nlinarith
  have hsecU : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → raySumRegion η m (bp + a * 1 + c * (1 + m * I)) ∧
      η ≤ (bp + a * 1 + c * (1 + m * I)).im ∧
      (bp + a * 1 + c * (1 + m * I)).re - 1 / 2 = a + c := by
    intro a c ha hc
    have hre : (bp + a * 1 + c * (1 + m * I)).re = 1 / 2 + a + c := by simp [bp]
    have him : (bp + a * 1 + c * (1 + m * I)).im = η + c * m := by simp [bp]
    refine ⟨⟨by rw [hre]; linarith, ?_⟩, by rw [him]; nlinarith, by rw [hre]; ring⟩
    rw [him, hre, abs_of_nonneg (by nlinarith)]; nlinarith
  have rotL := ray_rotate_of_sector_bound (f := gL) (g := bm) (v := 1) (w := 1 - m * I)
    (fun a ha c hc ↦ (hF _).mul (differentiableAt_sumKer (by
      have := (hsecL a c ha hc).2.1; intro h; rw [h] at this; linarith)))
    (C := C * B) (κ := κ) (L := 0) (R₀ := 0) hκ (fun a c ha hc _ ↦ by
      obtain ⟨h1, h2, h3⟩ := hsecL a c ha hc
      simp only [gL, norm_mul]
      have := hb _ h1
      rw [h3] at this
      calc ‖F _‖ * ‖sumKer _‖ ≤ C * Real.exp (-(κ * (a + c) ^ 2)) * B :=
            mul_le_mul this (norm_sumKer_le_B hη h2) (norm_nonneg _) (by positivity)
        _ = _ := by rw [zero_mul, add_zero]; ring)
  have rotU := ray_rotate_of_sector_bound (f := gU) (g := bp) (v := 1) (w := 1 + m * I)
    (fun a ha c hc ↦ (hF _).mul ((differentiableAt_sumKer (by
      have := (hsecU a c ha hc).2.1; intro h; rw [h] at this; linarith)).add_const 1))
    (C := C * B) (κ := κ) (L := 0) (R₀ := 0) hκ (fun a c ha hc _ ↦ by
      obtain ⟨h1, h2, h3⟩ := hsecU a c ha hc
      simp only [gU, norm_mul]
      have := hb _ h1
      rw [h3] at this
      calc ‖F _‖ * ‖sumKer _ + 1‖ ≤ C * Real.exp (-(κ * (a + c) ^ 2)) * B :=
            mul_le_mul this (norm_sumKer_add_one_le_B hη h2) (norm_nonneg _) (by positivity)
        _ = _ := by rw [zero_mul, add_zero]; ring)
  -- the main line
  have hmain : IntegrableOn (fun r : ℝ ↦ F ((((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) +
      (r : ℂ) * 1) * 1) (Ioi 0) := by
    refine integrableOn_ray_of_bound (fun r _ ↦ (hF _).continuousAt) (C := C) (L := 0)
      (r₀ := 0) hκ fun r hr ↦ ?_
    have hz : raySumRegion η m ((((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) + (r : ℂ) * 1) := by
      refine ⟨by simp only [mul_one, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        sub_self, add_zero]; linarith, by simp; nlinarith⟩
    have := hb _ hz
    simp only [ofReal_zero, zero_mul, add_zero, mul_one, add_re, ofReal_re, add_sub_cancel_left]
      at this ⊢
    simpa using this
  -- the right sides vanish
  have hright : ∀ (g : ℂ → ℂ) (y₀ : ℝ), (∀ z : ℂ, z.re - 1 / 2 ∈ range (Nat.cast : ℕ → ℝ) →
      ‖g z‖ ≤ 1) → -η ≤ y₀ → y₀ ≤ η →
      Tendsto (fun J : ℕ ↦ I * ∫ y : ℝ in y₀..η, F (((J + 1 / 2 : ℝ) : ℂ) + y * I) *
        g (((J + 1 / 2 : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    intro g y₀ hg hy₀ hy₁
    rw [show (0 : ℂ) = I * 0 by ring]
    refine Tendsto.const_mul I ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb' : ∀ J : ℕ, ‖∫ y : ℝ in y₀..η, F (((J + 1 / 2 : ℝ) : ℂ) + y * I) *
        g (((J + 1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
          C * Real.exp (-(κ * (J : ℝ) ^ 2)) * |η - y₀| := by
      intro J
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hy₁] at hy
      have hz : raySumRegion η m (((J + 1 / 2 : ℝ) : ℂ) + y * I) := by
        refine ⟨by simp, ?_⟩
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, add_re, mul_re, sub_zero]
        rw [abs_le]; constructor <;> nlinarith [hy.1, hy.2, (J.cast_nonneg : (0 : ℝ) ≤ J)]
      have h1 := hb _ hz
      have h2 := hg (((J + 1 / 2 : ℝ) : ℂ) + y * I) ⟨J, by simp⟩
      have e : (((J + 1 / 2 : ℝ) : ℂ) + y * I).re - 1 / 2 = J := by simp
      rw [e] at h1
      rw [norm_mul]
      calc _ ≤ C * Real.exp (-(κ * (J : ℝ) ^ 2)) * 1 :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hb' ?_
    rw [show (0 : ℝ) = C * 0 * |η - y₀| by ring]
    refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hκ ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hK1 : ∀ z : ℂ, z.re - 1 / 2 ∈ range (Nat.cast : ℕ → ℝ) → ‖sumKer z‖ ≤ 1 := by
    rintro z ⟨J, hJ⟩
    exact norm_sumKer_le_one_of_re_half (k := J) (by push_cast; linarith)
  have hK2 : ∀ z : ℂ, z.re - 1 / 2 ∈ range (Nat.cast : ℕ → ℝ) → ‖(1 : ℂ)‖ ≤ 1 :=
    fun _ _ ↦ by simp
  -- the limit of the partial sums
  have t1 := raySum_line_tendsto (g := F) (c := 0) hmain
  have t2 := raySum_line_tendsto (g := gL) (c := -η) rotL.1
  have hU1 : IntegrableOn (fun r : ℝ ↦ gU ((((1 / 2 : ℝ) : ℂ) + (η : ℂ) * I) + (r : ℂ) * 1) * 1)
      (Ioi 0) := rotU.1
  have t3 := raySum_line_tendsto (g := gU) (c := η) hU1
  have t4 := hright sumKer (-η) hK1 le_rfl (by linarith)
  have t5 := hright (fun _ ↦ 1) 0 hK2 (by linarith) hη.le
  simp only [mul_one] at t5
  set c1 := I * ∫ y : ℝ in (-η)..0, F (((1 / 2 : ℝ) : ℂ) + y * I) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set c2 := I * ∫ y : ℝ in (0 : ℝ)..η, F (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  have hS : ∀ J : ℕ, ∑ j ∈ Finset.range J, F ((j : ℂ) + 1) =
      (∫ x : ℝ in (1 / 2)..(J + 1 / 2), F (x + ((0 : ℝ) : ℂ) * I)) +
      ((((∫ x : ℝ in (1 / 2)..(J + 1 / 2), gL (x + ((-η : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (1 / 2)..(J + 1 / 2), gU (x + (η : ℂ) * I)) +
        I * (∫ y : ℝ in (-η)..η, F (((J + 1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((J + 1 / 2 : ℝ) : ℂ) + y * I)) - c1) - c2) +
        I * ∫ y : ℝ in (0 : ℝ)..η, F (((J + 1 / 2 : ℝ) : ℂ) + y * I)) := by
    intro J
    rw [sum_eq_shifted_contour (f := F) (U := univ) isOpen_univ hF.differentiableOn hη J
      (h := 0) (M := η) le_rfl (by simp; exact hη.le) (fun _ _ _ _ ↦ trivial)]
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, gL, gU, c1, c2]
  have hsum : Summable fun j : ℕ ↦ F ((j : ℂ) + 1) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ ↦ C * Real.exp (-(κ / 2)) ^ j) ?_ ?_
    · exact (summable_geometric_of_lt_one (by positivity)
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left C
    · intro j
      have hj : (0 : ℝ) ≤ j := j.cast_nonneg
      have hz : raySumRegion η m ((j : ℂ) + 1) := ⟨by simp; linarith, by simp; nlinarith⟩
      refine (hb _ hz).trans ?_
      rw [← Real.exp_nat_mul]
      gcongr
      simp only [add_re, natCast_re, one_re]
      have : 0 ≤ κ * ((j : ℝ) ^ 2 + j / 2 + 1 / 4) := mul_nonneg hκ.le (by positivity)
      nlinarith
  refine (hsum.hasSum_iff_tendsto_nat).2 ?_
  have hT := t1.add ((((t2.sub t3).add t4).sub_const c1).sub_const c2 |>.add t5)
  refine (hT.congr fun J ↦ (hS J).symm).trans (le_of_eq (congrArg _ ?_))
  rw [← rotL.2.2, ← rotU.2.2]
  simp only [ofReal_zero, zero_mul, add_zero, mul_one, gL, gU, bp, bm]
  ring

end QSeries.Analytic
