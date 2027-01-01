module

public import MockTheta.N77AD2P409d
public import QSeries.Indefinite.ErfcLaplace
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): the Eichler-integral form of `𝓡_D`

With the weight-`3/2` unary theta series `g(z) = Σ_{n≥1}(−1)ⁿ(n/3)n e^{2πin²z}` (`n77_ad2_g`)
and `τ ∈ ℍ`, `y = Im τ`:
`𝓡_D(τ) − 1 = −3√2 ∫₀^∞ g(−τ̄ + is)/√(2y + s) ds` (`n77_ad2_RD_eichler`), which is the text's
`−3√2∫_{−τ̄}^{i∞} g(z)/√(−i(z + τ)) (−i dz)` after `z = −τ̄ + is` (`−i(z + τ) = 2y + s`).
Termwise, `∫₀^∞ n e^{2πin²(−τ̄+is)}/√(2y + s) ds = erfc(2n√(πy))e^{−2πin²τ}/√2`
(`QSeries.Indefinite.integral_exp_div_sqrt_add`).
-/

@[expose] public section

open Finset Filter Topology Complex Real MeasureTheory Set
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Indefinite

/-- `g(z) = Σ_{n≥0}(−1)ⁿ(n/3)n e^{2πin²z}` (the `n = 0` term vanishes). -/
def n77_ad2_g (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * n77_ad1_chi3 n * n * cexp (2 * π * I * (n : ℂ) ^ 2 * z)

/-- The coefficient `(−1)ⁿ(n/3)n e^{−2πin²τ}e^{−4πn²y}`. -/
def n77_ad2_eA (τ : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * n77_ad1_chi3 n * n * cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) *
    (rexp (-(4 * π * n ^ 2 * τ.im)) : ℂ)

/-- The real kernel `e^{−2πn²s}/√(2y + s)`. -/
def n77_ad2_ek (y : ℝ) (n : ℕ) (s : ℝ) : ℝ := rexp (-π * (√2 * n) ^ 2 * s) / √(2 * y + s)

lemma n77_ad2_eterm (τ : ℂ) (n : ℕ) (s : ℝ) :
    (-1) ^ n * n77_ad1_chi3 n * n * cexp (2 * π * I * (n : ℂ) ^ 2 * (-(starRingEnd ℂ) τ + I * s)) /
      ((√(2 * τ.im + s) : ℝ) : ℂ) = n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ) := by
  rw [n77_ad2_eA, n77_ad2_ek, ofReal_div, ofReal_exp, ofReal_exp]
  have hs2 : (√2 * (n : ℝ)) ^ 2 = 2 * n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hs2]
  have he : cexp (2 * π * I * (n : ℂ) ^ 2 * (-(starRingEnd ℂ) τ + I * s)) =
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) * cexp (((-(4 * π * n ^ 2 * τ.im) : ℝ) : ℂ)) *
        cexp (((-π * (2 * n ^ 2) * s : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc : (starRingEnd ℂ) τ = τ - 2 * I * τ.im := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [hc]
    push_cast
    linear_combination (4 * π * (n : ℂ) ^ 2 * τ.im + 2 * π * (n : ℂ) ^ 2 * s) * I_sq
  rw [he]
  ring

lemma n77_ad2_ek_integral {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ} (hn : 1 ≤ n) :
    ∫ s in Ioi 0, n77_ad2_ek τ.im n s =
      rexp (4 * π * n ^ 2 * τ.im) / (√2 * n) * (1 - erfE (2 * n * √τ.im)) := by
  have hc : 0 < √2 * (n : ℝ) := mul_pos (by positivity) (by exact_mod_cast hn)
  rw [show (fun s ↦ n77_ad2_ek τ.im n s) = fun s ↦ rexp (-π * (√2 * n) ^ 2 * s) /
    √(2 * τ.im + s) from rfl, integral_exp_div_sqrt_add (by linarith) hc]
  have hs2 : (√2 * (n : ℝ)) ^ 2 = 2 * n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h3 : √2 * (n : ℝ) * √(2 * τ.im) = 2 * n * √τ.im := by
    rw [Real.sqrt_mul (by norm_num)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination (n : ℝ) * √τ.im * this
  rw [hs2, h3]
  ring_nf

lemma n77_ad2_ek_integrable {τ : ℂ} (hτ : 0 < τ.im) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (n77_ad2_ek τ.im n) (Ioi 0) :=
  integrableOn_exp_div_sqrt_add (by linarith) (mul_pos (by positivity) (by exact_mod_cast hn))

/-- The termwise Eichler integral:
`∫₀^∞ (coefficient)·e^{2πin²(−τ̄+is)}/√(2y+s) ds = (−1)ⁿ(n/3)(1 − E(2n√y))e^{−2πin²τ}/√2`. -/
lemma n77_ad2_term_integral {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ∫ s in Ioi 0, n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ) =
      (-1) ^ n * n77_ad1_chi3 n * (1 - (erfE (2 * n * √τ.im) : ℂ)) *
        cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) / (√2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n77_ad2_eA, n77_ad1_chi3]
  rw [integral_const_mul, integral_complex_ofReal, n77_ad2_ek_integral hτ hn, n77_ad2_eA]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : rexp (-(4 * π * n ^ 2 * τ.im)) * (rexp (4 * π * n ^ 2 * τ.im) / (√2 * n) *
      (1 - erfE (2 * n * √τ.im))) = (1 - erfE (2 * n * √τ.im)) / (√2 * n) := by
    rw [Real.exp_neg]
    field_simp
  rw [mul_assoc _ (rexp _ : ℂ), ← ofReal_mul, hr]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (√2 : ℝ) ≠ 0 by positivity)
  have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp

lemma n77_ad2_norm_eA_le {τ : ℂ} (n : ℕ) :
    ‖n77_ad2_eA τ n‖ ≤ n * rexp (-(2 * π * n ^ 2 * τ.im)) := by
  rw [n77_ad2_eA, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_natCast]
  have hre : (-(2 * π * I * (n : ℂ) ^ 2 * τ)).re = 2 * π * n ^ 2 * τ.im := by
    simp [mul_re, mul_im, pow_two]
  rw [hre]
  have hchi : ‖n77_ad1_chi3 n‖ ≤ 1 := by
    unfold n77_ad1_chi3; split_ifs <;> simp
  have e1 : rexp (2 * π * n ^ 2 * τ.im) * rexp (-(4 * π * n ^ 2 * τ.im)) =
      rexp (-(2 * π * n ^ 2 * τ.im)) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖n77_ad1_chi3 n‖ * n * rexp (2 * π * n ^ 2 * τ.im) * rexp (-(4 * π * n ^ 2 * τ.im))
      = ‖n77_ad1_chi3 n‖ * (n * rexp (-(2 * π * n ^ 2 * τ.im))) := by rw [← e1]; ring
    _ ≤ 1 * (n * rexp (-(2 * π * n ^ 2 * τ.im))) := by gcongr
    _ = _ := one_mul _

lemma n77_ad2_norm_term_integral {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    ∫ s in Ioi 0, ‖n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ)‖ ≤
      rexp (-(2 * π * τ.im)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [n77_ad2_eA, n77_ad1_chi3]
  have hk : ∀ s ∈ Ioi (0 : ℝ), ‖n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ)‖ =
      ‖n77_ad2_eA τ n‖ * n77_ad2_ek τ.im n s := by
    intro s _
    rw [norm_mul, norm_real, Real.norm_of_nonneg]
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [setIntegral_congr_fun measurableSet_Ioi hk, integral_const_mul,
    n77_ad2_ek_integral hτ hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE := one_sub_erfE_le (show 0 ≤ 2 * (n : ℝ) * √τ.im by positivity)
  have hsq : (2 * (n : ℝ) * √τ.im) ^ 2 = 4 * n ^ 2 * τ.im := by
    rw [mul_pow, Real.sq_sqrt hτ.le]; ring
  rw [hsq] at hE
  have hE0 : 0 ≤ 1 - erfE (2 * n * √τ.im) := by linarith [erfE_le_one (2 * n * √τ.im)]
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hA := n77_ad2_norm_eA_le (τ := τ) n
  calc ‖n77_ad2_eA τ n‖ * (rexp (4 * π * n ^ 2 * τ.im) / (√2 * n) *
        (1 - erfE (2 * n * √τ.im)))
      ≤ (n * rexp (-(2 * π * n ^ 2 * τ.im))) * (rexp (4 * π * n ^ 2 * τ.im) / (1 * n) *
        rexp (-π * (4 * n ^ 2 * τ.im))) := by
        gcongr
    _ = rexp (-(2 * π * τ.im) * n ^ 2) := by
        rw [div_eq_mul_inv, one_mul]
        have : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
        rw [show ∀ a b c : ℝ, (n : ℝ) * a * (b * (n : ℝ)⁻¹ * c) = (n * (n : ℝ)⁻¹) * (a * b * c)
          by intros; ring, this, one_mul, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ rexp (-(2 * π * τ.im) * n) := by
        apply Real.exp_le_exp.mpr
        have : (n : ℝ) ≤ n ^ 2 := by nlinarith
        have h0 : 0 ≤ 2 * π * τ.im := by positivity
        nlinarith
    _ = rexp (-(2 * π * τ.im)) ^ n := by rw [← Real.exp_nat_mul]; ring_nf

/-- `𝓡_D` from its erfc series, indexed from `n = 0`. -/
lemma n77_ad2_RD_hasSum0 {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * n77_ad1_chi3 n * (1 - (erfE (2 * n * √τ.im) : ℂ)) *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ))) ((1 - n77_ad2_RD τ) / 3) := by
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
  simp only [n77_ad1_chi3, Nat.zero_mod, zero_ne_one, ite_false, OfNat.zero_ne_ofNat,
    mul_zero, zero_mul, sub_zero]
  have := n77_ad2_RD_erfc hτ
  convert this using 2 with n
  push_cast
  rfl

/-- **v288 Lemma P409 (3)**, the Eichler-integral form: for `τ ∈ ℍ`, `y = Im τ`,
`𝓡_D(τ) − 1 = −3√2 ∫₀^∞ g(−τ̄ + is)/√(2y + s) ds`, `g(z) = Σ_{n≥1}(−1)ⁿ(n/3)n e^{2πin²z}`;
this is `−3√2∫_{−τ̄}^{i∞} g(z)/√(−i(z + τ)) (−i dz)` with `z = −τ̄ + is`. -/
theorem n77_ad2_RD_eichler {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad2_RD τ - 1 = -3 * ((√2 : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ),
      n77_ad2_g (-(starRingEnd ℂ) τ + I * s) / ((√(2 * τ.im + s) : ℝ) : ℂ) := by
  have hfun : (fun s : ℝ ↦ n77_ad2_g (-(starRingEnd ℂ) τ + I * s) /
      ((√(2 * τ.im + s) : ℝ) : ℂ)) =
      fun s ↦ ∑' n : ℕ, n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ) := by
    funext s
    rw [n77_ad2_g, ← tsum_div_const]
    exact tsum_congr fun n ↦ n77_ad2_eterm τ n s
  have hint : ∀ n : ℕ, Integrable (fun s : ℝ ↦ n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ))
      (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [n77_ad2_eA, n77_ad1_chi3]
    exact ((n77_ad2_ek_integrable hτ hn).ofReal).const_mul _
  have hρ : rexp (-(2 * π * τ.im)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hsum : Summable fun n : ℕ ↦
      ∫ s in Ioi 0, ‖n77_ad2_eA τ n * (n77_ad2_ek τ.im n s : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (n77_ad2_norm_term_integral hτ) (summable_geometric_of_lt_one (Real.exp_pos _).le hρ)
  rw [hfun, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [n77_ad2_term_integral hτ]
  rw [tsum_div_const, (n77_ad2_RD_hasSum0 hτ).tsum_eq]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (√2 : ℝ) ≠ 0 by positivity)
  field_simp
  ring

/-- **v288 Lemma P409 (3)**. For `τ ∈ ℍ`, `q = e^{2πiτ}`, `y = Im τ`, with Zwegers' `μ`,
`μ̂ = μ + (i/2)R(u − v)` and `R`:
* `𝒞₁(q) − 𝒞₂(q) = 2ie^{−πiτ/2}(μ(2/3, τ; 2τ) − μ(1/3, τ; 2τ))`;
* `D̂ := (𝒞₁ − 𝒞₂) + 𝓡_D = 2ie^{−πiτ/2}(μ̂(2/3, τ; 2τ) − μ̂(1/3, τ; 2τ))`, with
  `𝓡_D = −e^{−πiτ/2}(R(2/3 − τ; 2τ) − R(1/3 − τ; 2τ))`;
* `𝓡_D = 1 − 3Σ_{n≥1}(−1)ⁿ(n/3)erfc(2n√(πy))e^{−2πin²τ}` (absolutely convergent;
  `erfc(2n√(πy)) = 1 − E(2n√y)`);
* `𝓡_D − 1 = −3√2∫₀^∞ g(−τ̄ + is)/√(2y + s) ds`, the Eichler integral of the text after
  `z = −τ̄ + is`;
* the partners `1 ∓ ½𝓡_D^hol` with `𝓡_D^hol = 1 − 3F` are `½ + (3/2)F`, `3/2 − (3/2)F`.

Scope: the "Consequently" sentence, that `𝒞₁ − ½` and `𝒞₂ − 3/2` are mock modular of weight
`1/2` with shadows `±½g`, needs the transformation law of `μ̂` (Zwegers Theorem 1.11), which is
not formalised; it is not covered. "Canonical" for the partners is a definition (the recipe
`1 ∓ ½𝓡_D^hol`), as in the check note of the text; `g` is used as a series, its modularity is
not stated.
[formalises: v288 Lemma P409 (3, mu form, completion, erfc and Eichler forms, partners)] -/
theorem n77_ad2_lemmaP409_three_full {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) =
      2 * I * cexp (-(π * I * τ / 2)) * (zwMu (2 / 3) τ (2 * τ) - zwMu (1 / 3) τ (2 * τ)) ∧
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) + n77_ad2_RD τ =
      2 * I * cexp (-(π * I * τ / 2)) *
        (zwMuHat (2 / 3) τ (2 * τ) - zwMuHat (1 / 3) τ (2 * τ)) ∧
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * n77_ad1_chi3 (n + 1) *
        (1 - (erfE (2 * (n + 1 : ℕ) * √τ.im) : ℂ)) *
        cexp (-(2 * π * I * (((n + 1 : ℕ) : ℂ)) ^ 2 * τ))) ((1 - n77_ad2_RD τ) / 3) ∧
    n77_ad2_RD τ - 1 = -3 * ((√2 : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ),
      n77_ad2_g (-(starRingEnd ℂ) τ + I * s) / ((√(2 * τ.im + s) : ℝ) : ℂ) ∧
    ∀ Q : ℂ, 1 - n77_ad2_RDhol Q / 2 = 1 / 2 + 3 / 2 * n77_ad1_F Q ∧
      1 + n77_ad2_RDhol Q / 2 = 3 / 2 - 3 / 2 * n77_ad1_F Q :=
  let h := n77_ad2_lemmaP409_three hτ
  ⟨h.1, h.2.1, h.2.2.1, n77_ad2_RD_eichler hτ, h.2.2.2⟩

end MockTheta.N77
