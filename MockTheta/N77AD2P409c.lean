module

public import MockTheta.N77AD1Thm335
public import QSeries.AppellLerch.ZwegersMu
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): the Zwegers `μ`-representation of `𝒞₁ − 𝒞₂`

For `τ ∈ ℍ`, `q = e^{2πiτ}`, `ω = e^{2πi/3}`, with Zwegers' `μ` (`QSeries.AppellLerch.zwMu`):
`𝒞₁(q) − 𝒞₂(q) = 2i q^{−1/4}(μ(2/3, τ; 2τ) − μ(1/3, τ; 2τ))`, `q^{−1/4} = e^{−πiτ/2}`
(`n77_ad2_C1_sub_C2_mu`). The proof is the text's: the odd part of Lemma P409 (1),
`H(−x) − H(x) = 2x − 2x(1 − x²)(−q)_∞/(q)_∞·Σ(−1)ⁿq^{n²+2n}/(1 − x²q^{2n})`
(`n77_ad2_H_odd`), `ϑ(τ; 2τ) = −iq^{−1/4}ϑ₄(q)` (`QSeries.AppellLerch.zwTheta_two`), and the
elimination of the constants between `x = ω` and `x = ω²`.
-/

@[expose] public section

open Finset Filter Topology Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

/-- `S(z) = Σ_{n∈ℤ} (−1)ⁿq^{n²+2n}/(1 − zq^{2n})`. -/
def n77_ad2_S (z q : ℂ) : ℂ := ∑' n : ℤ, (-1) ^ n * q ^ (n ^ 2 + 2 * n) / (1 - z * q ^ (2 * n))

/-- The odd part of Lemma P409 (1):
`H(−x) − H(x) = 2x − 2x(1 − x²)·(−q)_∞/(q)_∞·S(x²)`. -/
theorem n77_ad2_H_odd {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (hxm : ∀ k : ℤ, -x ≠ q ^ k) :
    n77_ad1_H (-x) q - n77_ad1_H x q =
      2 * x - 2 * x * (1 - x ^ 2) * ((-q; q)_∞ / (q; q)_∞) * n77_ad2_S (x ^ 2) q := by
  have e1 := n77_ad1_H_eq_in hq0 hq hx0 hx
  have e2 := n77_ad1_H_eq_in hq0 hq (neg_ne_zero.mpr hx0) hxm
  obtain ⟨a1, p1⟩ := n77_ad1_lemmaP409_one hq0 hq hx0 hx
  obtain ⟨a2, p2⟩ := n77_ad1_lemmaP409_one hq0 hq (neg_ne_zero.mpr hx0) hxm
  have hd := a2.sub a1
  have hterm : ∀ n : ℤ, n77_ad1_ALt (-x) q n - n77_ad1_ALt x q n =
      -2 * x * ((-1) ^ n * q ^ (n ^ 2 + 2 * n) / (1 - x ^ 2 * q ^ (2 * n))) := by
    intro n
    have h1 : 1 - x * q ^ n ≠ 0 := fun h ↦ hx (-n) (by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h))
    have h2 : 1 + x * q ^ n ≠ 0 := fun h ↦ hxm (-n) (by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h))
    have e3 : q ^ (n ^ 2 + 2 * n) = q ^ (n ^ 2 + n) * q ^ n := by
      rw [← zpow_add₀ hq0]; ring_nf
    have e4 : x ^ 2 * q ^ (2 * n) = (x * q ^ n) ^ 2 := by
      rw [mul_pow, ← zpow_natCast (q ^ n) 2, ← zpow_mul]; ring_nf
    rw [n77_ad1_ALt, n77_ad1_ALt, e3, e4, show -x * q ^ n = -(x * q ^ n) by ring]
    have h3 : 1 - (x * q ^ n) ^ 2 ≠ 0 := by
      rw [show 1 - (x * q ^ n) ^ 2 = (1 - x * q ^ n) * (1 + x * q ^ n) by ring]
      exact mul_ne_zero h1 h2
    rw [show (1 : ℂ) - -(x * q ^ n) = 1 + x * q ^ n by ring]
    have h3' : 1 - x ^ 2 * (q ^ n) ^ 2 ≠ 0 := by rw [← mul_pow]; exact h3
    field_simp
    ring
  have hS : HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n ^ 2 + 2 * n) / (1 - x ^ 2 * q ^ (2 * n)))
      ((n77_ad1_AL (-x) q - n77_ad1_AL x q) / (-2 * x)) := by
    have hx2 : (-2 : ℂ) * x ≠ 0 := mul_ne_zero (by norm_num) hx0
    refine (hd.div_const (-2 * x)).congr_fun fun n ↦ ?_
    rw [hterm n]
    field_simp
  rw [n77_ad2_S, hS.tsum_eq, e1, e2, p1, p2]
  have hx2 : (-2 : ℂ) * x ≠ 0 := mul_ne_zero (by norm_num) hx0
  field_simp
  ring

/-! ### Roots of unity -/

lemma n77_ad2_omega_root : (cexp (2 * π * I / 3)) ^ 2 + cexp (2 * π * I / 3) + 1 = 0 := by
  have hz := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have := hz.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  push_cast at this
  linear_combination this

lemma n77_ad2_exp_facts :
    cexp (π * I * (2 / 3)) = cexp (2 * π * I / 3) ∧
    cexp (2 * π * I * (2 / 3)) = cexp (2 * π * I / 3) ^ 2 ∧
    cexp (2 * π * I * (1 / 3)) = cexp (2 * π * I / 3) ∧
    cexp (π * I * (1 / 3)) = -cexp (2 * π * I / 3) ^ 2 := by
  refine ⟨by congr 1; ring, ?_, by congr 1; ring, ?_⟩
  · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · set ζ := cexp (π * I * (1 / 3)) with hζ
    have h2 : cexp (2 * π * I / 3) = ζ ^ 2 := by
      rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : ζ ^ 3 = -1 := by
      rw [hζ, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (π * I * (1 / 3)) = π * I by
        push_cast; ring, exp_pi_mul_I]
    rw [h2]
    linear_combination ζ * h3

/-- **v288 Lemma P409 (3)**, the `μ`-representation: for `τ ∈ ℍ`, `q = e^{2πiτ}`,
`ω = e^{2πi/3}`: `𝒞₁(q) − 𝒞₂(q) = 2i·e^{−πiτ/2}(μ(2/3, τ; 2τ) − μ(1/3, τ; 2τ))`. -/
theorem n77_ad2_C1_sub_C2_mu {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) =
      2 * I * cexp (-(π * I * τ / 2)) * (zwMu (2 / 3) τ (2 * τ) - zwMu (1 / 3) τ (2 * τ)) := by
  set q := cexp (2 * π * I * τ) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp]
    have : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_re, mul_im]
    rw [this, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  set ω := cexp (2 * π * I / 3) with hωdef
  have hω : ω ^ 2 + ω + 1 = 0 := n77_ad2_omega_root
  obtain ⟨f1, f2, f3, f4⟩ := n77_ad2_exp_facts
  rw [← hωdef] at f1 f2 f3 f4
  obtain ⟨hω0, hω3, hωi, -⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, hω2i, -, hpos, hpos2, hneg, hneg2⟩ := n77_ad1_omega_sq_facts hq0 hq1 hω
  obtain ⟨eC1, eC2, -⟩ := (n77_ad1_lemmaP409_two hq0 hq1).2 ω hω
  rw [← eC1, ← eC2]
  -- the two odd-part identities
  have o1 := n77_ad2_H_odd hq0 hq1 hω0 hpos hneg
  have o2 := n77_ad2_H_odd hq0 hq1 (pow_ne_zero 2 hω0) hpos2 hneg2
  have hHm : n77_ad1_H (-ω ^ 2) q = n77_ad1_H (-ω) q := by
    rw [show -ω ^ 2 = (-ω)⁻¹ by rw [inv_neg, hωi]]
    exact n77_ad1_H_inv (-ω) q hq0 (neg_ne_zero.mpr hω0)
  have hHp : n77_ad1_H (ω ^ 2) q = n77_ad1_H ω q := by
    rw [← hωi]; exact n77_ad1_H_inv ω q hq0 hω0
  rw [hHm, hHp, show (ω ^ 2) ^ 2 = ω by linear_combination ω * hω3] at o2
  -- `μ` at `u = 2/3` and `u = 1/3`
  have hJ := n77_ad1_c_mul_theta4 hq1
  have hθ := zwTheta_two hτ
  rw [← hq] at hθ
  have m2 := zwMu_two (2 / 3) τ
  have m1 := zwMu_two (1 / 3) τ
  rw [← hq, f1, f2] at m2
  rw [← hq, f3, f4] at m1
  rw [← n77_ad2_S] at m1 m2
  rw [m1, m2, hθ]
  set c := (-q; q)_∞ / (q; q)_∞
  set J := jTheta (q ^ 2) q
  have hJ0 : J ≠ 0 := right_ne_zero_of_mul (by rw [hJ]; exact one_ne_zero)
  have hQ0 : cexp (-(π * I * τ / 2)) ≠ 0 := exp_ne_zero _
  have hc : c = J⁻¹ := eq_inv_of_mul_eq_one_left hJ
  rw [hc] at o1 o2
  set a := J⁻¹ * n77_ad2_S (ω ^ 2) q
  set b := J⁻¹ * n77_ad2_S ω q
  have o1' : n77_ad1_H (-ω) q - n77_ad1_H ω q = 2 * ω - 2 * ω * (1 - ω ^ 2) * a := by
    rw [o1]; ring
  have o2' : n77_ad1_H (-ω) q - n77_ad1_H ω q = 2 * ω ^ 2 - 2 * ω ^ 2 * (1 - ω) * b := by
    rw [o2]; ring
  have key : n77_ad1_H (-ω) q - n77_ad1_H ω q = -2 * ω * a - 2 * ω ^ 2 * b := by
    linear_combination (1 - ω) / 3 * o1' + (ω + 2) / 3 * o2' +
      (-2 * ω * (a * ω - 2 * a - b * ω - 1) / 3) * hω
  rw [key]
  simp only [a, b]
  field_simp

end MockTheta.N77
