module

public import MockTheta.N77AD1P409
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# v288 Theorem 335 (3): Ramanujan's cubic theta identity

For `0 < |q| < 1`, with `ϑ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`:
`(3ϑ₄(q⁹) − ϑ₄(q))/2 = (q²; q²)_∞/(q³; q³)_∞ · Σ_{n∈ℤ} q^{(3n²−n)/2}
 = (−q; q)_∞²/(−q³; q³)_∞ · (q; q)_∞ = (q²; q²)_∞(−q; q³)_∞(−q²; q³)_∞`.

The text obtains the first equality from the imaginary parts of `H(±ω; 1/q)`, which needs
BFR (4.6). Here all four forms are proved directly: `(3ϑ₄(q⁹) − ϑ₄(q))/2 = Σ(−1)ⁿq^{n²}ωⁿ`
(since `1 + ωⁿ + ω⁻ⁿ = 3·[3 ∣ n]`), which is `j(ωq; q²)` by the Jacobi triple product; the other
forms come from the triple product for `j(−q; q³)`, Euler's `(−q; q)_∞(q; q²)_∞ = 1` and
`(−q; q)_∞ = (−q; q³)_∞(−q²; q³)_∞(−q³; q³)_∞`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

/-- `ϑ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}`. -/
def n77_ad1_theta4 (q : ℂ) : ℂ := ∑' n : ℤ, (-1) ^ n * q ^ (n ^ 2)

lemma n77_ad1_hasSum_theta4 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n ^ 2)) (jTheta (q ^ 2) q) := by
  refine (hasSum_jTheta (pow_ne_zero 2 hq0) (QSeries.Analytic.norm_sq_lt_one hq) hq0).congr_fun
    fun n ↦ ?_
  rw [mul_assoc, n77_ad1_zpow_sq hq0]

lemma n77_ad1_neg_one_zpow_neg (n : ℤ) : ((-1 : ℂ)) ^ (-n) = (-1) ^ n := by
  rw [zpow_neg]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, inv_one]
  · rw [h.neg_one_zpow]; norm_num

/-- `1 + ωⁿ + ω⁻ⁿ` is `3` for `3 ∣ n` and `0` otherwise. -/
lemma n77_ad1_omega_sum {ω : ℂ} (hz : IsPrimitiveRoot ω 3) (n : ℤ) :
    1 + ω ^ n + ω ^ (-n) = if (3 : ℤ) ∣ n then 3 else 0 := by
  have h3 : ω ^ 3 = 1 := hz.pow_eq_one
  have hω0 : ω ≠ 0 := hz.ne_zero (by norm_num)
  have hu3 : (ω ^ n) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h3, one_zpow]
  have hu0 : ω ^ n ≠ 0 := zpow_ne_zero n hω0
  rw [zpow_neg]
  split_ifs with h
  · rw [(hz.zpow_eq_one_iff_dvd n).mpr (by exact_mod_cast h)]; norm_num
  · have hu1 : ω ^ n ≠ 1 := fun h' ↦ h (by exact_mod_cast (hz.zpow_eq_one_iff_dvd n).mp h')
    have : (ω ^ n - 1) * ((ω ^ n) ^ 2 + ω ^ n + 1) = 0 := by linear_combination hu3
    have h2 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu1)
    field_simp
    linear_combination (ω ^ n) * h2 - hu3

/-- `(3ϑ₄(q⁹) − ϑ₄(q))/2 = j(ωq; q²)`. -/
lemma n77_ad1_theta_comb {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : IsPrimitiveRoot ω 3) :
    (3 * n77_ad1_theta4 (q ^ 9) - n77_ad1_theta4 q) / 2 = jTheta (q ^ 2) (ω * q) := by
  have hω0 : ω ≠ 0 := hz.ne_zero (by norm_num)
  have hq2 := QSeries.Analytic.norm_sq_lt_one hq
  have hT : HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n ^ 2) * ω ^ n) (jTheta (q ^ 2) (ω * q)) := by
    refine (hasSum_jTheta (pow_ne_zero 2 hq0) hq2 (mul_ne_zero hω0 hq0)).congr_fun fun n ↦ ?_
    rw [mul_zpow, ← n77_ad1_zpow_sq hq0 n]; ring
  have hT2 : HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n ^ 2) * ω ^ (-n))
      (jTheta (q ^ 2) (ω * q)) := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hT).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_sq, n77_ad1_neg_one_zpow_neg]
  have hθ := n77_ad1_hasSum_theta4 hq0 hq
  have hq9 : ‖q ^ 9‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hθ9 := n77_ad1_hasSum_theta4 (pow_ne_zero 9 hq0) hq9
  have hsum := (hθ.add hT).add hT2
  -- the combined series is supported on `3ℤ`
  set f : ℤ → ℂ := fun n ↦ (-1) ^ n * q ^ (n ^ 2) + (-1) ^ n * q ^ (n ^ 2) * ω ^ n +
    (-1) ^ n * q ^ (n ^ 2) * ω ^ (-n) with hf
  have hinj : Function.Injective (fun n : ℤ ↦ 3 * n) := fun a b h ↦ by simpa using h
  have hsupp : ∀ n ∉ Set.range (fun n : ℤ ↦ 3 * n), f n = 0 := by
    intro n hn
    have h3 : ¬ (3 : ℤ) ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    have := n77_ad1_omega_sum hz n
    rw [ite_eq_right h3] at this
    simp only [hf]
    linear_combination (-1) ^ n * q ^ (n ^ 2) * this
  have h9 : HasSum (f ∘ fun n : ℤ ↦ 3 * n) (3 * jTheta ((q ^ 9) ^ 2) (q ^ 9)) := by
    refine (hθ9.mul_left 3).congr_fun fun n ↦ ?_
    have := n77_ad1_omega_sum hz (3 * n)
    rw [ite_eq_left (dvd_mul_right 3 n)] at this
    simp only [Function.comp_apply, hf]
    have e1 : ((-1 : ℂ)) ^ (3 * n) = (-1) ^ n := by
      rw [zpow_mul]; norm_num
    have e2 : q ^ ((3 * n) ^ 2) = (q ^ 9) ^ (n ^ 2) := by
      rw [← zpow_natCast q 9, ← zpow_mul]; congr 1; push_cast; ring
    rw [e1, e2]
    linear_combination (-1) ^ n * (q ^ 9) ^ (n ^ 2) * this
  have h9' := (hinj.hasSum_iff hsupp).mp h9
  have hval := h9'.unique hsum
  rw [n77_ad1_theta4, n77_ad1_theta4, hθ.tsum_eq, hθ9.tsum_eq]
  linear_combination hval / 2

/-- **v288 Theorem 335 (3)** (Ramanujan's cubic theta identity): for `0 < |q| < 1`,
`(3ϑ₄(q⁹) − ϑ₄(q))/2 = (q²; q²)_∞/(q³; q³)_∞ · Σ_{n∈ℤ} q^{(3n²−n)/2}
 = (−q; q)_∞²/(−q³; q³)_∞ · (q; q)_∞ = (q²; q²)_∞(−q; q³)_∞(−q²; q³)_∞`.
Scope: proved directly (Jacobi triple product), without BFR (4.6) and without the imaginary
parts of `H(±ω; 1/q)` used in the text; `q ≠ 0` is assumed (at `q = 0` all four are `1`).
[formalises: v288 Theorem 335 (3)] -/
theorem n77_ad1_thm335_three {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (3 * n77_ad1_theta4 (q ^ 9) - n77_ad1_theta4 q) / 2 =
      (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ * ∑' n : ℤ, q ^ ((3 * n ^ 2 - n) / 2) ∧
    (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ * ∑' n : ℤ, q ^ ((3 * n ^ 2 - n) / 2) =
      (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ * (q; q)_∞ ∧
    (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ * (q; q)_∞ =
      (q ^ 2; q ^ 2)_∞ * (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ := by
  obtain ⟨ω, hz⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have := hz.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  obtain ⟨hω0, -, hωi, -⟩ := n77_ad1_omega_facts hω
  have hq2 := QSeries.Analytic.norm_sq_lt_one hq
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq30 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  -- the products
  have S := QSeries.AppellLerch.qPochhammerInf_split_cube (-q) hq
  rw [show -q * q = -q ^ 2 by ring, show -q * q ^ 2 = -q ^ 3 by ring] at S
  have E1 := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq
  have E3 := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at E3
  have M := QSeries.AppellLerch.qPochhammerInf_mul_neg hq q
  have hc0 : (-q ^ 3; q ^ 3)_∞ ≠ 0 := qPochhammerInf_neg_self_ne_zero hq3
  have hQ3 : (q ^ 3; q ^ 3)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq3
  -- `j(ωq; q²)`
  have key : jTheta (q ^ 2) (ω * q) * (q; q ^ 2)_∞ = (q ^ 3; q ^ 6)_∞ * (q ^ 2; q ^ 2)_∞ := by
    have hc := n77_ad1_poch_cube_inf hω q hq2
    rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at hc
    rw [jTheta, show q ^ 2 / (ω * q) = ω ^ 2 * q by
      rw [← hωi]; field_simp, ← hc]
    ring
  set D := (q ^ 2; q ^ 2)_∞ * (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ with hD
  have hTD : jTheta (q ^ 2) (ω * q) = D := by
    linear_combination (-jTheta (q ^ 2) (ω * q)) * E1 + (-q; q)_∞ * key +
      (q ^ 2; q ^ 2)_∞ * (q ^ 3; q ^ 6)_∞ * S +
      (q ^ 2; q ^ 2)_∞ * (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ * E3
  -- the pentagonal series
  have hB : ∑' n : ℤ, q ^ ((3 * n ^ 2 - n) / 2) =
      (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ * (q ^ 3; q ^ 3)_∞ := by
    have h := hasSum_jTheta hq30 hq3 (neg_ne_zero.mpr hq0)
    rw [jTheta, show q ^ 3 / -q = -q ^ 2 by field_simp] at h
    refine (h.congr_fun fun n ↦ ?_).tsum_eq
    have e : (3 * n ^ 2 - n) / 2 = 3 * zChoose2 n + n := by
      refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
      linear_combination -3 * zChoose2_mul_two n
    rw [e, zpow_add₀ hq0, show (q ^ 3) ^ zChoose2 n = q ^ (3 * zChoose2 n) by
      rw [← zpow_natCast q 3, ← zpow_mul]; norm_num, show -q = (-1) * q by ring, mul_zpow]
    have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
    linear_combination (-(q ^ (3 * zChoose2 n) * q ^ n)) * h1
  have hC : (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ * (q; q)_∞ = D := by
    rw [div_mul_eq_mul_div, div_eq_iff hc0]
    linear_combination (-q; q)_∞ * M + (q ^ 2; q ^ 2)_∞ * S
  have hBD : (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ * ∑' n : ℤ, q ^ ((3 * n ^ 2 - n) / 2) = D := by
    rw [hB]; field_simp; exact hD.symm
  refine ⟨?_, ?_, hC⟩
  · rw [n77_ad1_theta_comb hq0 hq hz, hTD, hBD]
  · rw [hBD, hC]

end MockTheta.N77
