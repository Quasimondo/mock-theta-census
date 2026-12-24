module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The real dilogarithm: reflection, Landen, duplication, and `Li₂(1/φ)`

`Li₂(x) = Σ_{m≥1} x^m/m²` on `[−1, 1]` (`Li2R`), continuous there, with derivative
`−log(1 − x)/x` on `(−1, 1)`. Euler's reflection `Li₂(x) + Li₂(1 − x) = π²/6 − log x·log(1 − x)`,
Landen's `Li₂(y) + Li₂(y/(y − 1)) = −½log²(1 − y)` (`−1 < y ≤ 0`), the duplication
`Li₂(x) + Li₂(−x) = ½Li₂(x²)`, and the classical value `Li₂(1/φ) = π²/10 − log²φ` used in
Lemma P187 (c) of v189. Mathlib has no dilogarithm; these are proved from the series.
-/

@[expose] public section

open Real Set Filter Topology

noncomputable section

namespace MockTheta.V189

/-- The real dilogarithm `Li₂(x) = Σ_{m≥1} x^m/m²`. -/
def Li2R (x : ℝ) : ℝ := ∑' m : ℕ, x ^ (m + 1) / ((m : ℝ) + 1) ^ 2

/-- `g(x) = Σ_{m≥0} x^m/(m+1)`, the derivative of `Li₂`; `x·g(x) = −log(1 − x)`. -/
def Li2d (x : ℝ) : ℝ := ∑' m : ℕ, x ^ m / ((m : ℝ) + 1)

lemma summable_inv_sq' : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

lemma hasSum_Li2R_one : HasSum (fun m : ℕ ↦ (1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := (hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
    (by simpa using hasSum_zeta_two)
  simpa using this

lemma Li2R_one : Li2R 1 = π ^ 2 / 6 := hasSum_Li2R_one.tsum_eq

lemma Li2R_zero : Li2R 0 = 0 := by simp [Li2R]

lemma continuousOn_Li2R : ContinuousOn Li2R (Icc (-1) 1) := by
  refine continuousOn_tsum (u := fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) (fun m ↦ by fun_prop)
    summable_inv_sq' fun m x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
  gcongr
  exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨hx.1, hx.2⟩)

lemma mul_Li2d {x : ℝ} (hx : |x| < 1) : x * Li2d x = -log (1 - x) := by
  have h := hasSum_pow_div_log_of_abs_lt_one hx
  have h2 := (h.tsum_eq).symm
  rw [Li2d, ← tsum_mul_left]
  rw [h2]; exact tsum_congr fun m ↦ by ring

lemma hasDerivAt_Li2R {x : ℝ} (hx : |x| < 1) : HasDerivAt Li2R (Li2d x) x := by
  set ρ := (|x| + 1) / 2
  have hρ : |x| < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 ≤ ρ := (abs_nonneg x).trans hρ.le
  have hρp : 0 < ρ := (abs_nonneg x).trans_lt hρ
  have hu : Summable fun m : ℕ ↦ ρ ^ m := summable_geometric_of_lt_one hρ0 hρ1
  refine hasDerivAt_tsum_of_isPreconnected (u := fun m : ℕ ↦ ρ ^ m) (t := Ioo (-ρ) ρ) hu isOpen_Ioo
    isPreconnected_Ioo (g' := fun m y ↦ y ^ m / ((m : ℝ) + 1)) (fun m y _ ↦ ?_) (fun m y hy ↦ ?_)
    (y₀ := 0) ⟨by linarith, by linarith⟩ ?_ (abs_lt.1 hρ)
  · have := (hasDerivAt_pow (m + 1) y).div_const (((m : ℝ) + 1) ^ 2)
    convert this using 1
    push_cast; field_simp
  · simp only [norm_div, norm_pow, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    calc |y| ^ m / ((m : ℝ) + 1) ≤ |y| ^ m := div_le_self (by positivity) (by linarith [
          (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      _ ≤ ρ ^ m := pow_le_pow_left₀ (abs_nonneg _) (abs_lt.2 hy).le m
  · simp

/-- **Euler's reflection** `Li₂(x) + Li₂(1 − x) = π²/6 − log x·log(1 − x)`, `0 < x < 1`. -/
theorem Li2R_reflection {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Li2R x + Li2R (1 - x) = π ^ 2 / 6 - log x * log (1 - x) := by
  set f : ℝ → ℝ := fun y ↦ Li2R y + Li2R (1 - y) + log y * log (1 - y)
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 y := by
    intro y hy
    have h1 : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
    have h2 : |1 - y| < 1 := abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have d1 := hasDerivAt_Li2R h1
    have d2 := (hasDerivAt_Li2R h2).comp y ((hasDerivAt_id y).const_sub 1)
    have d3 := (Real.hasDerivAt_log hy.1.ne').mul
      ((Real.hasDerivAt_log (by linarith [hy.2] : (1 : ℝ) - y ≠ 0)).comp y
        ((hasDerivAt_id y).const_sub 1))
    have := (d1.add d2).add d3
    convert this using 1
    · rfl
    have e1 := mul_Li2d h1
    have e2 := mul_Li2d h2
    rw [show 1 - (1 - y) = y by ring] at e2
    have hy0 : y ≠ 0 := hy.1.ne'
    have hy1 : 1 - y ≠ 0 := by linarith [hy.2]
    have k1 : Li2d y = -log (1 - y) / y := by field_simp; linarith
    have k2 : Li2d (1 - y) = -log y / (1 - y) := by field_simp; linarith
    simp only [Function.comp_apply]
    rw [k1, k2]
    field_simp
    ring
  -- `f` is constant on `(0, 1)`
  have hconst : ∀ a ∈ Ioo (0 : ℝ) 1, f a = f x := by
    intro a ha
    have key : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b → f b = f a := by
      intro a b ha hb hab
      have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
      exact constant_of_has_deriv_right_zero
        (fun y hy ↦ (hderiv y (hsub hy)).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hderiv y (hsub (Ico_subset_Icc_self hy))).hasDerivWithinAt) b
        ⟨hab, le_rfl⟩
    rcases le_total a x with h | h
    · exact (key a x ha ⟨hx0, hx1⟩ h).symm
    · exact key x a ⟨hx0, hx1⟩ ha h
  -- the limit at `0+`
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    have hc1 : Tendsto Li2R (𝓝[>] 0) (𝓝 0) := by
      have hca : ContinuousAt Li2R 0 :=
        (continuousOn_Li2R 0 ⟨by norm_num, by norm_num⟩).continuousAt
        (Icc_mem_nhds (by norm_num) (by norm_num))
      have := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Li2R_zero] at this
    have hc2 : Tendsto (fun y ↦ Li2R (1 - y)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
      rw [← Li2R_one]
      have hcw : ContinuousWithinAt Li2R (Icc (-1) 1) 1 :=
        continuousOn_Li2R 1 ⟨by norm_num, le_rfl⟩
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hc3 : Tendsto (fun y ↦ log y * log (1 - y)) (𝓝[>] 0) (𝓝 0) := by
      have hA : Tendsto (fun y ↦ log y * y) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      have hB : Tendsto (fun y ↦ log (1 - y) / y) (𝓝[>] 0) (𝓝 (-1)) := by
        have hd : HasDerivAt (fun y ↦ log (1 - y)) (-1) 0 := by
          have := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).const_sub 1)
          convert this using 1
          · rfl
          · norm_num
        have := hd.tendsto_slope_zero_right
        refine this.congr fun y ↦ ?_
        simp [div_eq_inv_mul]
      have := hA.mul hB
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have : y ≠ 0 := (mem_Ioi.1 hy).ne'
      field_simp
    have := (hc1.add hc2).add hc3
    simpa using this
  have hev : f =ᶠ[𝓝[>] 0] fun _ ↦ f x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    exact hconst a ha
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simp only [f] at this
  linarith

/-- **Landen**: `Li₂(y) + Li₂(y/(y − 1)) = −½·log²(1 − y)` for `−1 < y ≤ 0`. -/
theorem Li2R_landen {y : ℝ} (hy1 : -1 < y) (hy0 : y ≤ 0) :
    Li2R y + Li2R (y / (y - 1)) = -(log (1 - y)) ^ 2 / 2 := by
  have hw : ∀ x ∈ Icc y 0, x / (x - 1) ∈ Icc (0 : ℝ) (1 / 2) := by
    intro x hx
    have hx1 : x - 1 < 0 := by linarith [hx.2]
    constructor
    · exact div_nonneg_of_nonpos hx.2 hx1.le
    · rw [div_le_iff_of_neg hx1]; linarith [hx.1]
  have hq : ContinuousOn (fun x : ℝ ↦ x / (x - 1)) (Icc y 0) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const) fun x hx ↦ by
      change x - 1 ≠ 0; linarith [hx.2]
  have hL : ContinuousOn Li2R (Icc y 0) := continuousOn_Li2R.mono fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hW : ContinuousOn (fun x : ℝ ↦ Li2R (x / (x - 1))) (Icc y 0) :=
    ContinuousOn.comp (g := Li2R) (f := fun x : ℝ ↦ x / (x - 1)) continuousOn_Li2R hq
      fun x hx ↦ ⟨by linarith [(hw x hx).1], by linarith [(hw x hx).2]⟩
  have h1x : ContinuousOn (fun x : ℝ ↦ 1 - x) (Icc y 0) := continuousOn_const.sub continuousOn_id
  have hlog : ContinuousOn (fun x : ℝ ↦ (log (1 - x)) ^ 2 / 2) (Icc y 0) :=
    ((h1x.log fun x hx ↦ by linarith [hx.2]).pow 2).div_const 2
  have hderiv : ∀ x ∈ Ico y 0, HasDerivWithinAt
      (fun x : ℝ ↦ Li2R x + Li2R (x / (x - 1)) + (log (1 - x)) ^ 2 / 2) 0 (Ici x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2.ne
    have hx1 : x - 1 ≠ 0 := by linarith [hx.2]
    have hxa : |x| < 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hwx := hw x (Ico_subset_Icc_self hx)
    have hwa : |x / (x - 1)| < 1 := abs_lt.2 ⟨by linarith [hwx.1], by linarith [hwx.2]⟩
    have d1 := hasDerivAt_Li2R hxa
    have dq : HasDerivAt (fun x : ℝ ↦ x / (x - 1)) (-1 / (x - 1) ^ 2) x := by
      have := (hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const 1) hx1
      refine this.congr_deriv ?_
      field_simp; ring
    have d2 := HasDerivAt.comp (h₂ := Li2R) (h := fun x : ℝ ↦ x / (x - 1)) x
      (hasDerivAt_Li2R hwa) dq
    have hl1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have d3 : HasDerivAt (fun x : ℝ ↦ (log (1 - x)) ^ 2 / 2) (-(log (1 - x)) / (1 - x)) x := by
      have := (((Real.hasDerivAt_log hl1).comp x
        ((hasDerivAt_id' x).const_sub 1)).pow 2).div_const 2
      refine this.congr_deriv ?_
      simp only [Function.comp_apply]; field_simp; ring
    have := ((d1.add d2).add d3).hasDerivWithinAt (s := Ici x)
    convert this using 1
    · ext z; rfl
    have e1 := mul_Li2d hxa
    have e2 := mul_Li2d hwa
    have hw0 : x / (x - 1) ≠ 0 := div_ne_zero hx0 hx1
    have k1 : Li2d x = -log (1 - x) / x := by field_simp; linarith
    have hl : log (1 - x / (x - 1)) = -log (1 - x) := by
      rw [show 1 - x / (x - 1) = (1 - x)⁻¹ by field_simp; ring, Real.log_inv]
    have k2 : Li2d (x / (x - 1)) = log (1 - x) / (x / (x - 1)) := by
      rw [eq_div_iff hw0, mul_comm]; rw [hl, neg_neg] at e2; exact e2
    rw [k1, k2]
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero ((hL.add hW).add hlog) hderiv 0 ⟨hy0, le_rfl⟩
  norm_num [Li2R_zero] at h
  linarith

/-- `Li₂(x) + Li₂(−x) = Li₂(x²)/2` for `|x| ≤ 1`. -/
theorem Li2R_dup {x : ℝ} (hx : |x| ≤ 1) : Li2R x + Li2R (-x) = Li2R (x ^ 2) / 2 := by
  have hs : ∀ y : ℝ, |y| ≤ 1 → Summable fun m : ℕ ↦ y ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    intro y hy
    refine Summable.of_norm_bounded summable_inv_sq' fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
    gcongr
    exact pow_le_one₀ (abs_nonneg _) hy
  have h1 : HasSum (fun m : ℕ ↦ x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 +
      (-x) ^ (m + 1) / ((m : ℝ) + 1) ^ 2) (Li2R x + Li2R (-x)) :=
    (hs x hx).hasSum.add (hs (-x) (by rwa [abs_neg])).hasSum
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
  have h2 : HasSum (fun m : ℕ ↦ (x ^ 2) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 / 2) (Li2R (x ^ 2) / 2) :=
    ((hs (x ^ 2) hx2).hasSum).div_const 2
  -- split `h1` into even and odd indices
  have hodd : HasSum (fun k : ℕ ↦ x ^ (2 * k + 1 + 1) / ((↑(2 * k + 1) : ℝ) + 1) ^ 2 +
      (-x) ^ (2 * k + 1 + 1) / ((↑(2 * k + 1) : ℝ) + 1) ^ 2) (Li2R (x ^ 2) / 2) := by
    convert h2 using 1
    funext k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, pow_mul, neg_sq]
    push_cast
    field_simp
    ring
  have heven : HasSum (fun k : ℕ ↦ x ^ (2 * k + 1) / ((↑(2 * k) : ℝ) + 1) ^ 2 +
      (-x) ^ (2 * k + 1) / ((↑(2 * k) : ℝ) + 1) ^ 2) 0 := by
    convert hasSum_zero using 1
    funext k
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  have := HasSum.even_add_odd (f := fun m : ℕ ↦ x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 +
      (-x) ^ (m + 1) / ((m : ℝ) + 1) ^ 2) heven hodd
  rw [zero_add] at this
  exact (h1.unique this)

/-- **Classical**: `Li₂(1/φ) = π²/10 − log²φ`. -/
theorem Li2R_inv_gold : Li2R goldenRatio⁻¹ = π ^ 2 / 10 - (log goldenRatio) ^ 2 := by
  set φ := goldenRatio
  have hφ : 1 < φ := one_lt_goldenRatio
  have hφ0 : 0 < φ := goldenRatio_pos
  have hsq : φ ^ 2 = φ + 1 := goldenRatio_sq
  have hi : φ⁻¹ = φ - 1 := by field_simp; nlinarith
  have hi0 : 0 < φ⁻¹ := inv_pos.2 hφ0
  have hi1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  set L := log φ
  -- Euler at `1/φ`
  have e1 := Li2R_reflection hi0 hi1
  have h1 : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by rw [hi]; nlinarith
  rw [h1, Real.log_pow, Real.log_inv] at e1
  -- Landen at `−1/φ`
  have e2 := Li2R_landen (y := -φ⁻¹) (by linarith) (by linarith)
  have h2 : -φ⁻¹ / (-φ⁻¹ - 1) = φ⁻¹ ^ 2 := by
    rw [hi, show -(φ - 1) - 1 = -φ by ring, div_eq_iff (by linarith)]
    nlinarith [hsq]
  have h3 : 1 - -φ⁻¹ = φ := by rw [hi]; ring
  rw [h2, h3] at e2
  -- duplication at `1/φ`
  have e3 := Li2R_dup (x := φ⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  push_cast at e1 e2 e3
  nlinarith [e1, e2, e3]

end MockTheta.V189
