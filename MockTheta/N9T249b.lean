module

public import MockTheta.N9T249a
public import MockTheta.Z8Lap
import Mathlib.Tactic

/-!
# v237 Theorem 249: the difference `D(t) = F(ζ; q) − y⁻¹F(q; q)` as a sum over blocks

`q = ζe^{−t}`, `ζ` a primitive `m`-th root of unity, `m` odd. With `n = jm + r`,
`ζⁿ(1 − y⁻¹e^{−nt}) q^{n(n+1)/2}(−q; q)_n = ζ^r(1 − y⁻¹e^{−(mj+r)t}) f_r(j)` (`f_r = z8_f`, Lemma
P300 (a) of v231), so `D(t) = Σ_{j≥0} G(j)` with
`G(x) = Σ_{r<m} ζ^r (1 − y⁻¹e^{−(mx+r)t}) f_r(x)` (`n9_G`, `n9_hasSum_G`); `G` is holomorphic on
`Re x > −1/(2m)` and satisfies the bound `n9_HB` (`n9_HB_G`), so that
`D(t) = ∫_{1/2}^{J+1/2} G(x) dx + O(1)` (`n9_D_main`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N9

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- `G(x) = Σ_{r<m} ζ^r (1 − y⁻¹e^{−(mx+r)t}) f_r(x)`. -/
def n9_G (m : ℕ) (ζ : ℂ) (y t : ℝ) (x : ℂ) : ℂ :=
  ∑ r ∈ range m, ζ ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) * z8_f m ζ t r x

lemma n9_differentiableOn_G {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) (y : ℝ) {t : ℝ}
    (ht : 0 < t) : DifferentiableOn ℂ (n9_G m ζ y t) (z8_Om m) := by
  have : n9_G m ζ y t = fun x ↦ ∑ r ∈ range m,
      ζ ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) * z8_f m ζ t r x := rfl
  rw [this]
  refine DifferentiableOn.fun_sum fun r _ ↦ ?_
  exact DifferentiableOn.mul (by fun_prop) (z8_differentiableOn_f hm hζ ht r)

/-- Summation in blocks of `m` for `|z| ≤ 1`: `F(z; q) = Σ_j Σ_{r<m} z^{jm+r} f_r(j)`. -/
theorem n9_hasSum_blocks {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun j : ℕ ↦ ∑ r ∈ range m, z ^ (j * m + r) * z8_f m ζ t r j)
      (Fz z (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have : NeZero m := ⟨hm.ne'⟩
  set q := ζ * cexp (-(t : ℂ)) with hq
  have hs0 := z8_summable_terms (z8_norm_q hm hζ ht)
  have hs : Summable fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n := by
    refine Summable.of_norm_bounded (summable_norm_iff.2 hs0) fun n ↦ ?_
    rw [mul_assoc, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have h1 : HasSum (fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n) (Fz z q) := by
    rw [Fz]; exact hs.hasSum
  replace h1 := (Nat.divModEquiv m).symm.hasSum_iff.mpr h1
  refine h1.prod_fiberwise fun j ↦ ?_
  have : ∑ r ∈ range m, z ^ (j * m + r) * z8_f m ζ t r j =
      ∑ r : Fin m, (fun n : ℕ ↦ z ^ n * q ^ (n * (n + 1) / 2) * pochN q n)
      ((Nat.divModEquiv m).symm (j, r)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ z ^ (j * m + r) * z8_f m ζ t r j)]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.divModEquiv_symm_apply]
    rw [z8_f_nat hodd hζ ht r.2 j]
    ring
  rw [this]
  exact hasSum_fintype _

/-- `D(t) = F(ζ; q) − y⁻¹F(q; q) = Σ_{j≥0} G(j)`. -/
theorem n9_hasSum_G {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) (hζ1 : ‖ζ‖ = 1) (y : ℝ)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ ↦ n9_G m ζ y t j)
      (Fz ζ (ζ * cexp (-(t : ℂ))) -
        (y : ℂ)⁻¹ * Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ)))) := by
  have hm := hodd.pos
  have h1 := n9_hasSum_blocks hodd hζ ht hζ1.le
  have h2 := (n9_hasSum_blocks hodd hζ ht (z8_norm_q hm hζ ht).le).mul_left (y : ℂ)⁻¹
  refine (h1.sub h2).congr_fun fun j ↦ ?_
  rw [n9_G, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have e1 : ζ ^ (j * m + r) = ζ ^ r := by
    rw [pow_add, mul_comm j m, pow_mul, hζ, one_pow, one_mul]
  have e2 : (ζ * cexp (-(t : ℂ))) ^ (j * m + r) = ζ ^ r * cexp (-((m * (j : ℂ) + r) * t)) := by
    rw [z8_pow_q, e1]; congr 2; push_cast; ring
  rw [e1, e2]; ring

/-- The bound `n9_HB` for `G`. -/
theorem n9_HB_G {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy : 0 < y) :
    ∃ K t₁, 0 < K ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ →
      n9_HB ((m : ℝ) ^ 2 * t) K (n9_G m ζ y t) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z8_bound_f hodd hζ
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  refine ⟨m * ((1 + y⁻¹) * K), t₁, by positivity, ht₁, fun t ht ht1 x hx hxi ↦ ?_⟩
  set T := (m : ℝ) ^ 2 * t with hT
  have hT0 : 0 < T := by positivity
  have hX : (m : ℂ) ^ 2 * t * x = (T : ℂ) * x := by rw [hT]; push_cast; ring
  have hre : ((m : ℂ) ^ 2 * t * x).re = T * x.re := by rw [hX, re_ofReal_mul]
  have him : ((m : ℂ) ^ 2 * t * x).im = T * x.im := by rw [hX, im_ofReal_mul]
  have hXre : 0 ≤ ((m : ℂ) ^ 2 * t * x).re := by rw [hre]; positivity
  have hXim : |((m : ℂ) ^ 2 * t * x).im| ≤ 1 := by rw [him]; linarith
  have hU : (z8_U ((m : ℂ) ^ 2 * t * x)).re ≤ (z8_U ((T * x.re : ℝ) : ℂ)).re +
      2 * (T * x.im) ^ 2 := by
    have h := z8_re_U_le (T * x.re) (T * x.im) (by linarith)
    have e : ((T * x.re : ℝ) : ℂ) + ((T * x.im : ℝ) : ℂ) * I = (m : ℂ) ^ 2 * t * x := by
      rw [hX]; apply Complex.ext <;> simp
    rwa [e] at h
  rw [n9_G]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ range m, ‖ζ ^ r * (1 - (y : ℂ)⁻¹ * cexp (-((m * x + r) * t))) *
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
    rw [norm_mul, norm_mul, norm_pow, hζ1, one_pow, one_mul, mul_assoc]
    refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (by positivity)
    gcongr
  refine (sum_le_sum hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- `D(t) = ∫_{1/2}^{J+1/2} G(x) dx + O(1)`, `J = ⌈7/(m²t)⌉`. -/
theorem n9_D_main {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy : 0 < y) :
    ∃ C t₀, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz ζ (ζ * cexp (-(t : ℂ))) -
        (y : ℂ)⁻¹ * Fz (ζ * cexp (-(t : ℂ))) (ζ * cexp (-(t : ℂ))) -
        ∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2), n9_G m ζ y t x‖ ≤ C := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := n9_HB_G hodd hζ hy
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  refine ⟨(1 + 1 / (1 - Real.exp (-(1 / 4))) + 160 + 160 + 1 + Real.exp (1 / 2) +
    Real.exp (1 / 2) + 1) * K, min t₁ (1 / (2 * (m : ℝ) ^ 2)), lt_min ht₁ (by positivity),
    fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  have hT : 0 < (m : ℝ) ^ 2 * t := by positivity
  have hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2 := by
    have := htt.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  exact n9_sum_main hm hT hT2 hK (n9_differentiableOn_G hm hζ.pow_eq_one y ht) (hb t ht ht1)
    (n9_hasSum_G hodd hζ.pow_eq_one hζ1 y ht)

end MockTheta.N9
