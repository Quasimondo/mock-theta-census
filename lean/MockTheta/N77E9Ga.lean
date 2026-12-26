module

public import MockTheta.N9T249d
import Mathlib.Tactic

/-!
# The block sum of v237 Theorem 249 with a general weight `z`, `z^m = 1`

`q = ζe^{−t}`, `ζ` a primitive `m`-th root of unity, `m` odd, `z^m = 1`, `|z| = 1`. With
`n = jm + r`, `zⁿ(1 − y⁻¹e^{−nt}) q^{n(n+1)/2}(−q; q)_n = z^r(1 − y⁻¹e^{−(mj+r)t}) f_r(j)`, so
`F(z; q) − y⁻¹F(ze^{−t}; q) = Σ_{j≥0} G_z(j)` with
`G_z(x) = Σ_{r<m} z^r (1 − y⁻¹e^{−(mx+r)t}) f_r(x)` (`n77_e9_G`, `n77_e9_hasSum_G`). This is
`N9.n9_G` (the case `z = ζ`) with the weight `ζ^r` replaced by `z^r`; the case `z = 1` gives the
mirror function `F(e^{−t}; q)` of v237 Observation M99 (b). The bound `n9_HB` and
`∑ G_z(j) = ∫_{1/2}^{J+1/2} G_z + O(1)` carry over (`n77_e9_HB_G`, `n77_e9_D_main`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 MockTheta.N9 QSeries.Analytic

/-- `G_z(x) = Σ_{r<m} z^r (1 − y⁻¹e^{−(mx+r)t}) f_r(x)`. -/
def n77_e9_G (m : ℕ) (ζ z : ℂ) (y t : ℝ) (x : ℂ) : ℂ :=
  ∑ r ∈ range m, z ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) * z8_f m ζ t r x

lemma n77_e9_differentiableOn_G {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) (z : ℂ) (y : ℝ)
    {t : ℝ} (ht : 0 < t) : DifferentiableOn ℂ (n77_e9_G m ζ z y t) (z8_Om m) := by
  have : n77_e9_G m ζ z y t = fun x ↦ ∑ r ∈ range m,
      z ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) * z8_f m ζ t r x := rfl
  rw [this]
  refine DifferentiableOn.fun_sum fun r _ ↦ ?_
  exact DifferentiableOn.mul (by fun_prop) (z8_differentiableOn_f hm hζ ht r)

/-- `F(z; q) − y⁻¹F(ze^{−t}; q) = Σ_{j≥0} G_z(j)`. -/
theorem n77_e9_hasSum_G {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {z : ℂ}
    (hzm : z ^ m = 1) (hz1 : ‖z‖ = 1) (y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ n77_e9_G m ζ z y t j)
      (Fz z (ζ * cexp (-(t : ℂ))) -
        (y : ℂ)⁻¹ * Fz (z * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))) := by
  have h1 := n9_hasSum_blocks hodd hζ ht hz1.le
  have hz2 : ‖z * cexp (-(t : ℂ))‖ ≤ 1 := by
    rw [norm_mul, hz1, one_mul, Complex.norm_exp]
    simp only [neg_re, ofReal_re, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact ht.le
  have h2 := (n9_hasSum_blocks hodd hζ ht hz2).mul_left (y : ℂ)⁻¹
  refine (h1.sub h2).congr_fun fun j ↦ ?_
  rw [n77_e9_G, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have e1 : z ^ (j * m + r) = z ^ r := by
    rw [pow_add, mul_comm j m, pow_mul, hzm, one_pow, one_mul]
  have e2 : (z * cexp (-(t : ℂ))) ^ (j * m + r) = z ^ r * cexp (-((m * (j : ℂ) + r) * t)) := by
    rw [mul_pow, e1, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [e1, e2]; ring

/-- The bound `n9_HB` for `G_z`. -/
theorem n77_e9_HB_G {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz1 : ‖z‖ = 1) {y : ℝ} (hy : 0 < y) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      n9_HB ((m : ℝ) ^ 2 * t) K (n77_e9_G m ζ z y t) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z8_bound_f hodd hζ
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m * ((1 + y⁻¹) * K), t₁, by positivity, ht₁, fun t ht ht1 x hx hxi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  have hX : (m : ℂ) ^ 2 * t * x = (T : ℂ) * x := by rw [hT]; push_cast; ring
  have hre : ((m : ℂ) ^ 2 * t * x).re = T * x.re := by rw [hX, re_ofReal_mul]
  have him : ((m : ℂ) ^ 2 * t * x).im = T * x.im := by rw [hX, im_ofReal_mul]
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * t * x).re := by rw [hre]; positivity
  have hXim : |((m : ℂ) ^ 2 * t * x).im| ≤ 1 := by rw [him]; linarith
  rw [n77_e9_G]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ range m, ‖z ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) *
      z8_f m ζ t r x‖ ≤ (1 + y⁻¹) * K *
        Real.exp (((z8_U ((T * x.re : ℝ) : ℂ)).re + 2 * (T * x.im) ^ 2) / T) := fun r hr ↦ by
    have h1 := hb t ht ht1 r (mem_range.1 hr) x hXre hXim
    have hE : ‖cexp (-((m * x + r) * t))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have : (-(((m : ℂ) * x + r) * t)).re = -((m * x.re + r) * t) := by simp
      rw [this]
      have : 0 ≤ (m * x.re + r) * t := by positivity
      linarith
    have h2 : ‖1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))‖ ≤ 1 + y⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hy.le]
      have : y⁻¹ * ‖cexp (-((m * x + r) * t))‖ ≤ y⁻¹ * 1 := by gcongr
      linarith
    rw [norm_mul, norm_mul, norm_pow, hz1, one_pow, one_mul, mul_assoc]
    refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (by positivity)
    have hU : (z8_U ((m : ℂ) ^ 2 * t * x)).re ≤ (z8_U ((T * x.re : ℝ) : ℂ)).re +
        2 * (T * x.im) ^ 2 := by
      have h := z8_re_U_le (T * x.re) (T * x.im) (by linarith)
      have e : ((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I = (m : ℂ) ^ 2 * t * x := by
        rw [hX]; apply Complex.ext <;> simp
      rwa [e] at h
    gcongr
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- `F(z; q) − y⁻¹F(ze^{−t}; q) = ∫_{1/2}^{J+1/2} G_z(x) dx + O(1)`, `J = ⌈7/(m²t)⌉`. -/
theorem n77_e9_D_main {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hzm : z ^ m = 1) (hz1 : ‖z‖ = 1) {y : ℝ} (hy : 0 < y) :
    ∃ C t₀, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) -
        (y : ℂ)⁻¹ * Fz (z * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) -
        ∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2), n77_e9_G m ζ z y t x‖ ≤ C := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := n77_e9_HB_G hodd hζ hz1 hy
  have hm := hodd.pos
  refine ⟨(1 + 1 / (1 - Real.exp (-(1 / 4))) + 160 + 160 + 1 + Real.exp (1 / 2) +
    Real.exp (1 / 2) + 1) * K, min t₁ (1 / (2 * (m : ℝ) ^ 2)), lt_min ht₁ (by positivity),
    fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  have hT : 0 < (m : ℝ) ^ 2 * t := by positivity
  have hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2 := by
    have := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  exact n9_sum_main hm hT hT2 hK (n77_e9_differentiableOn_G hm hζ.pow_eq_one z y ht)
    (hb t ht ht1) (n77_e9_hasSum_G hodd hζ.pow_eq_one hzm hz1 y ht)

end MockTheta.N77
