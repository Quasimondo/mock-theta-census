module

public import MockTheta.N77AD2P409c
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): the non-holomorphic part `𝓡_D` in erfc form, the completion, partners

For `τ ∈ ℍ`, `y = Im τ`, with Zwegers' `R` (`QSeries.AppellLerch.zwR`) and `E`
(`QSeries.Indefinite.erfE`, `E(x) = erf(√π x)`, so `1 − E(2n√y) = erfc(2n√(πy))`):

* `𝓡_D(τ) := −e^{−πiτ/2}(R(2/3 − τ; 2τ) − R(1/3 − τ; 2τ))
   = 1 − 3Σ_{n≥1} (−1)ⁿ(n/3)(1 − E(2n√y))e^{−2πin²τ}` (`n77_ad2_RD_erfc`);
* `D̂ = (𝒞₁ − 𝒞₂) + 𝓡_D = 2ie^{−πiτ/2}(μ̂(2/3, τ; 2τ) − μ̂(1/3, τ; 2τ))` (`n77_ad2_Dhat`);
* the partners `1 ∓ ½𝓡_D^hol(Q)` with `𝓡_D^hol(Q) = 1 − 3F(Q)` are `½ + (3/2)F(Q)`,
  `3/2 − (3/2)F(Q)` (by definition).
-/

@[expose] public section

open Finset Filter Topology Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Indefinite

/-- `𝓡_D(τ) = −e^{−πiτ/2}(R(2/3 − τ; 2τ) − R(1/3 − τ; 2τ))`. -/
def n77_ad2_RD (τ : ℂ) : ℂ :=
  -cexp (-(π * I * τ / 2)) * (zwR (2 / 3 - τ) (2 * τ) - zwR (1 / 3 - τ) (2 * τ))

/-- The terms of `R(r − τ; 2τ)` for real `r`, simplified. -/
def n77_ad2_Rt (τ : ℂ) (r : ℝ) (n : ℤ) : ℂ :=
  (zwSign n - (erfE (n * √(4 * τ.im)) : ℂ)) * (-1) ^ n *
    cexp (π * I * τ / 2 - 2 * π * I * (n : ℂ) ^ 2 * τ - 2 * π * I * ((n : ℂ) + 1 / 2) * r)

lemma n77_ad2_zwR_eq {τ : ℂ} (hτ : 0 < τ.im) (r : ℝ) :
    zwR ((r : ℂ) - τ) (2 * τ) = ∑' n : ℤ, n77_ad2_Rt τ r n := by
  rw [zwR]
  refine tsum_congr fun n ↦ ?_
  have h1 : ((r : ℂ) - τ).im = -τ.im := by simp
  have h2 : (2 * τ).im = 2 * τ.im := by simp
  have harg : ((n : ℝ) + 1 / 2 + -τ.im / (2 * τ.im)) * √(2 * (2 * τ.im)) = n * √(4 * τ.im) := by
    rw [show (2 : ℝ) * (2 * τ.im) = 4 * τ.im by ring]
    field_simp
    ring
  rw [n77_ad2_Rt, h1, h2, harg]
  congr 2
  ring

lemma n77_ad2_sign_bound {y : ℝ} (hy : 0 < y) (n : ℤ) :
    ‖zwSign n - (erfE (n * √(4 * y)) : ℂ)‖ ≤ rexp (-π * (n * √(4 * y)) ^ 2) := by
  have h0 : 0 < √(4 * y) := Real.sqrt_pos.mpr (by linarith)
  have key : ∀ s : ℝ, zwSign n = (s : ℂ) → Real.sign ((n : ℝ) * √(4 * y)) = s →
      ‖zwSign n - (erfE (n * √(4 * y)) : ℂ)‖ ≤ rexp (-π * (n * √(4 * y)) ^ 2) := by
    intro s hs hs'
    rw [hs, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm, ← hs']
    exact abs_erfE_sub_sign_le _
  rcases lt_trichotomy n 0 with h | rfl | h
  · refine key (-1) (by simp [zwSign, show ¬ 0 ≤ n by omega]) ?_
    exact Real.sign_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast h) h0)
  · simp [zwSign]
  · refine key 1 (by simp [zwSign, h.le]) ?_
    exact Real.sign_of_pos (mul_pos (by exact_mod_cast h) h0)

lemma n77_ad2_Rt_norm_le {τ : ℂ} (hτ : 0 < τ.im) (r : ℝ) (n : ℤ) :
    ‖n77_ad2_Rt τ r n‖ ≤ rexp (-(2 * π * τ.im)) ^ n.natAbs := by
  set y := τ.im with hy
  have hb := n77_ad2_sign_bound hτ n
  have hre : (π * I * τ / 2 - 2 * π * I * (n : ℂ) ^ 2 * τ -
      2 * π * I * ((n : ℂ) + 1 / 2) * r).re = -(π * y / 2) + 2 * π * n ^ 2 * y := by
    simp [mul_re, mul_im, sub_re, pow_two]
    ring
  rw [n77_ad2_Rt, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_exp, hre]
  have hsq : (n * √(4 * y)) ^ 2 = 4 * y * n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  rw [hsq] at hb
  have habs : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (n.natAbs : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1, ← sq_abs]
    rcases (abs_nonneg (n : ℝ)).eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by rintro rfl; simp at h)
      nlinarith
  calc ‖zwSign n - (erfE (n * √(4 * y)) : ℂ)‖ * rexp (-(π * y / 2) + 2 * π * n ^ 2 * y)
      ≤ rexp (-π * (4 * y * n ^ 2)) * rexp (-(π * y / 2) + 2 * π * n ^ 2 * y) := by gcongr
    _ = rexp (-(2 * π * y) * n ^ 2 - π * y / 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ rexp (-(2 * π * y) * n.natAbs) := by
        gcongr
        have := mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 2 * π * y)
        nlinarith [Real.pi_pos]
    _ = rexp (-(2 * π * y)) ^ n.natAbs := by rw [← Real.exp_nat_mul]; ring_nf

lemma n77_ad2_Rt_summable {τ : ℂ} (hτ : 0 < τ.im) (r : ℝ) : Summable (n77_ad2_Rt τ r) := by
  have hρ : rexp (-(2 * π * τ.im)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hg := summable_geometric_of_lt_one (Real.exp_pos _).le hρ
  refine Summable.of_norm_bounded (Summable.of_nat_of_neg_add_one ?_ ?_)
    (n77_ad2_Rt_norm_le hτ r)
  · simpa using hg
  · refine ((summable_nat_add_iff 1).mpr hg).congr fun n ↦ ?_
    congr 1

/-- `ζ = e^{πi/3}`: `ζ³ = −1`, `ζ² − ζ + 1 = 0`. -/
lemma n77_ad2_zeta_facts :
    cexp (π * I / 3) ^ 3 = -1 ∧ cexp (π * I / 3) ^ 2 - cexp (π * I / 3) + 1 = 0 := by
  have h3 : cexp (π * I / 3) ^ 3 = -1 := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (π * I / 3) = π * I by push_cast; ring,
      exp_pi_mul_I]
  refine ⟨h3, ?_⟩
  obtain ⟨-, -, -, f4⟩ := n77_ad2_exp_facts
  have hω := n77_ad2_omega_root
  obtain ⟨-, hω3, -, -⟩ := n77_ad1_omega_facts hω
  rw [show π * I / 3 = π * I * (1 / 3) by ring, f4]
  linear_combination hω3 * cexp (2 * π * I / 3) + hω

lemma n77_ad2_zeta_period (k j : ℤ) : cexp (π * I / 3) ^ (k + 6 * j) = cexp (π * I / 3) ^ k := by
  obtain ⟨h3, -⟩ := n77_ad2_zeta_facts
  have h6 : cexp (π * I / 3) ^ (6 : ℤ) = 1 := by
    rw [show (6 : ℤ) = ((3 * 2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_mul, h3]; norm_num
  rw [zpow_add₀ (Complex.exp_ne_zero _), zpow_mul, h6, one_zpow, mul_one]

/-- The bracket `(e_{2/3}(m) − e_{1/3}(m)) − (e_{2/3}(−m) − e_{1/3}(−m)) = 3(m/3)` with
`e_r(n) = ζ^{−(6r)(n+½)}`, `ζ = e^{πi/3}`. -/
lemma n77_ad2_bracket (m : ℕ) :
    cexp (π * I / 3) ^ (-(4 * (m : ℤ) + 2)) - cexp (π * I / 3) ^ (-(2 * (m : ℤ) + 1)) -
      (cexp (π * I / 3) ^ (-(4 * -(m : ℤ) + 2)) - cexp (π * I / 3) ^ (-(2 * -(m : ℤ) + 1))) =
      3 * n77_ad1_chi3 m := by
  set ζ := cexp (π * I / 3) with hζ
  obtain ⟨h3, h2⟩ := n77_ad2_zeta_facts
  rw [← hζ] at h3 h2
  have P := n77_ad2_zeta_period
  rw [← hζ] at P
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r : ℕ, r < 3 ∧ m = r + 3 * j :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div m 3).symm⟩
  have hchi : n77_ad1_chi3 (r + 3 * j) = n77_ad1_chi3 r := by
    simp [n77_ad1_chi3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hchi]
  push_cast
  rw [show -(4 * ((r : ℤ) + 3 * j) + 2) = -(4 * (r : ℤ) + 2) + 6 * (-2 * j) by ring,
    show -(2 * ((r : ℤ) + 3 * j) + 1) = -(2 * (r : ℤ) + 1) + 6 * (-j) by ring,
    show -(4 * -((r : ℤ) + 3 * j) + 2) = -(4 * -(r : ℤ) + 2) + 6 * (2 * j) by ring,
    show -(2 * -((r : ℤ) + 3 * j) + 1) = -(2 * -(r : ℤ) + 1) + 6 * j by ring, P, P, P, P]
  interval_cases r
  · simp [n77_ad1_chi3]
  · rw [show -(4 * ((1 : ℕ) : ℤ) + 2) = 0 + 6 * (-1) by norm_num,
      show -(2 * ((1 : ℕ) : ℤ) + 1) = 3 + 6 * (-1) by norm_num,
      show -(4 * -((1 : ℕ) : ℤ) + 2) = 2 + 6 * 0 by norm_num,
      show -(2 * -((1 : ℕ) : ℤ) + 1) = 1 + 6 * 0 by norm_num, P, P, P, P]
    simp only [n77_ad1_chi3]
    norm_num
    linear_combination -h3 - h2
  · rw [show -(4 * ((2 : ℕ) : ℤ) + 2) = 2 + 6 * (-2) by norm_num,
      show -(2 * ((2 : ℕ) : ℤ) + 1) = 1 + 6 * (-1) by norm_num,
      show -(4 * -((2 : ℕ) : ℤ) + 2) = 0 + 6 * 1 by norm_num,
      show -(2 * -((2 : ℕ) : ℤ) + 1) = 3 + 6 * 0 by norm_num, P, P, P, P]
    simp only [n77_ad1_chi3]
    norm_num
    linear_combination h3 + h2

lemma n77_ad2_exp_r (n : ℤ) :
    cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * (((2 / 3 : ℝ)) : ℂ))) =
      cexp (π * I / 3) ^ (-(4 * n + 2)) ∧
    cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * (((1 / 3 : ℝ)) : ℂ))) =
      cexp (π * I / 3) ^ (-(2 * n + 1)) := by
  constructor <;> rw [← Complex.exp_int_mul] <;> congr 1 <;> push_cast <;> ring

/-- The `n`-th term of `𝓡_D`. -/
def n77_ad2_RDt (τ : ℂ) (n : ℤ) : ℂ :=
  -cexp (-(π * I * τ / 2)) * (n77_ad2_Rt τ (2 / 3) n - n77_ad2_Rt τ (1 / 3) n)

lemma n77_ad2_RDt_eq (τ : ℂ) (n : ℤ) :
    n77_ad2_RDt τ n = -((zwSign n - (erfE (n * √(4 * τ.im)) : ℂ)) * (-1) ^ n *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) *
      (cexp (π * I / 3) ^ (-(4 * n + 2)) - cexp (π * I / 3) ^ (-(2 * n + 1)))) := by
  obtain ⟨e1, e2⟩ := n77_ad2_exp_r n
  rw [n77_ad2_RDt, n77_ad2_Rt, n77_ad2_Rt, ← e1, ← e2]
  have hs : ∀ r : ℝ, cexp (π * I * τ / 2 - 2 * π * I * (n : ℂ) ^ 2 * τ -
      2 * π * I * ((n : ℂ) + 1 / 2) * r) = cexp (π * I * τ / 2) *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) * cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * r)) := by
    intro r; rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  rw [hs, hs]
  have hQ : cexp (-(π * I * τ / 2)) * cexp (π * I * τ / 2) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(zwSign n - (erfE (n * √(4 * τ.im)) : ℂ)) * (-1) ^ n *
      cexp (-(2 * π * I * (n : ℂ) ^ 2 * τ)) *
      (cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * (((2 / 3 : ℝ)) : ℂ))) -
        cexp (-(2 * π * I * ((n : ℂ) + 1 / 2) * (((1 / 3 : ℝ)) : ℂ))))) * hQ

lemma n77_ad2_RDt_pair (τ : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    n77_ad2_RDt τ m + n77_ad2_RDt τ (-(m : ℤ)) = -3 * ((-1) ^ m * n77_ad1_chi3 m *
      (1 - (erfE (2 * m * √τ.im) : ℂ)) * cexp (-(2 * π * I * (m : ℂ) ^ 2 * τ))) := by
  rw [n77_ad2_RDt_eq, n77_ad2_RDt_eq]
  have hb := n77_ad2_bracket m
  have s1 : zwSign (m : ℤ) = 1 := by simp [zwSign]
  have s2 : zwSign (-(m : ℤ)) = -1 := by simp [zwSign]; omega
  have hsq : √(4 * τ.im) = 2 * √τ.im := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have he : erfE (((-(m : ℤ) : ℤ) : ℝ) * √(4 * τ.im)) = -erfE (2 * m * √τ.im) := by
    rw [← erfE_neg, hsq]; push_cast; ring_nf
  have he' : erfE (((m : ℤ) : ℝ) * √(4 * τ.im)) = erfE (2 * m * √τ.im) := by
    rw [hsq]; push_cast; ring_nf
  rw [s1, s2, he, he', n77_ad1_neg_one_zpow_neg, zpow_natCast]
  push_cast
  rw [neg_sq]
  linear_combination (-(1 - (erfE (2 * m * √τ.im) : ℂ)) * (-1) ^ m *
    cexp (-(2 * π * I * (m : ℂ) ^ 2 * τ))) * hb

/-- **v288 Lemma P409 (3)**, `𝓡_D` in erfc form: for `τ ∈ ℍ`, `y = Im τ`,
`𝓡_D(τ) = −e^{−πiτ/2}(R(2/3 − τ; 2τ) − R(1/3 − τ; 2τ))
 = 1 − 3Σ_{n≥1}(−1)ⁿ(n/3)(1 − E(2n√y))e^{−2πin²τ}`, `1 − E(2n√y) = erfc(2n√(πy))`;
the series converges absolutely. -/
theorem n77_ad2_RD_erfc {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * n77_ad1_chi3 (n + 1) *
        (1 - (erfE (2 * (n + 1 : ℕ) * √τ.im) : ℂ)) *
        cexp (-(2 * π * I * (((n + 1 : ℕ) : ℂ)) ^ 2 * τ))) ((1 - n77_ad2_RD τ) / 3) := by
  have hs2 := n77_ad2_Rt_summable hτ (2 / 3)
  have hs1 := n77_ad2_Rt_summable hτ (1 / 3)
  have hf : HasSum (n77_ad2_RDt τ) (n77_ad2_RD τ) := by
    have := (hs2.hasSum.sub hs1.hasSum).mul_left (-cexp (-(π * I * τ / 2)))
    rw [n77_ad2_RD, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; ring,
      n77_ad2_zwR_eq hτ, n77_ad2_zwR_eq hτ]
    exact this
  have h0 : n77_ad2_RDt τ 0 = 1 := by
    rw [n77_ad2_RDt_eq]
    obtain ⟨h3, h2⟩ := n77_ad2_zeta_facts
    simp only [zwSign, le_refl, ite_true, Int.cast_zero, zero_mul, erfE_zero, ofReal_zero,
      sub_zero, zpow_zero, mul_one, zero_pow two_ne_zero, mul_zero, neg_zero, Complex.exp_zero,
      zero_add]
    rw [show (-2 : ℤ) = 4 + 6 * (-1) by norm_num, show (-1 : ℤ) = 5 + 6 * (-1) by norm_num,
      n77_ad2_zeta_period, n77_ad2_zeta_period]
    norm_num
    linear_combination (cexp (π * I / 3) ^ 2 - cexp (π * I / 3) + 1) * h3 -
      (cexp (π * I / 3) + 2) * h2
  have hp := hf.nat_add_neg
  rw [h0] at hp
  have hp' := (hasSum_nat_add_iff' 1).mpr hp
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, h0] at hp'
  have hp'' := hp'.mul_left (-1 / 3)
  convert hp'' using 1
  · funext n
    rw [n77_ad2_RDt_pair τ (n + 1) (by omega)]
    push_cast
    ring
  · ring

/-- The completion: `D̂(τ) := (𝒞₁ − 𝒞₂) + 𝓡_D = 2ie^{−πiτ/2}(μ̂(2/3, τ; 2τ) − μ̂(1/3, τ; 2τ))`. -/
theorem n77_ad2_Dhat {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) + n77_ad2_RD τ =
      2 * I * cexp (-(π * I * τ / 2)) *
        (zwMuHat (2 / 3) τ (2 * τ) - zwMuHat (1 / 3) τ (2 * τ)) := by
  rw [n77_ad2_C1_sub_C2_mu hτ, n77_ad2_RD, zwMuHat, zwMuHat]
  linear_combination (-cexp (-(π * I * τ / 2)) *
    (zwR (2 / 3 - τ) (2 * τ) - zwR (1 / 3 - τ) (2 * τ))) * I_sq

/-- `𝓡_D^hol(Q) = 1 − 3F(Q)`: `𝓡_D` with `erfc → 1` and `e^{−2πin²τ} → Qⁿ²`. -/
def n77_ad2_RDhol (Q : ℂ) : ℂ := 1 - 3 * n77_ad1_F Q

/-- The partners `1 ∓ ½𝓡_D^hol(Q)`. -/
theorem n77_ad2_partners (Q : ℂ) :
    1 - n77_ad2_RDhol Q / 2 = 1 / 2 + 3 / 2 * n77_ad1_F Q ∧
    1 + n77_ad2_RDhol Q / 2 = 3 / 2 - 3 / 2 * n77_ad1_F Q := by
  constructor <;> rw [n77_ad2_RDhol] <;> ring

/-- **v288 Lemma P409 (3)**, `μ`-representation, completion, erfc form and partners.
For `τ ∈ ℍ`, `q = e^{2πiτ}`, `y = Im τ`, with Zwegers' `μ`, `μ̂ = μ + (i/2)R(u − v)`, `R`:
* `𝒞₁(q) − 𝒞₂(q) = 2ie^{−πiτ/2}(μ(2/3, τ; 2τ) − μ(1/3, τ; 2τ))`;
* `D̂ := (𝒞₁ − 𝒞₂) + 𝓡_D = 2ie^{−πiτ/2}(μ̂(2/3, τ; 2τ) − μ̂(1/3, τ; 2τ))`, with
  `𝓡_D = −e^{−πiτ/2}(R(2/3 − τ; 2τ) − R(1/3 − τ; 2τ))`;
* `𝓡_D = 1 − 3Σ_{n≥1}(−1)ⁿ(n/3)erfc(2n√(πy))e^{−2πin²τ}` (absolutely convergent; here
  `erfc(2n√(πy)) = 1 − E(2n√y)`);
* the partners `1 ∓ ½𝓡_D^hol` with `𝓡_D^hol = 1 − 3F` are `½ + (3/2)F`, `3/2 − (3/2)F`.

The Eichler-integral form is added in `MockTheta.N77AD2P409e`. -/
theorem n77_ad2_lemmaP409_three {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) =
      2 * I * cexp (-(π * I * τ / 2)) * (zwMu (2 / 3) τ (2 * τ) - zwMu (1 / 3) τ (2 * τ)) ∧
    n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) + n77_ad2_RD τ =
      2 * I * cexp (-(π * I * τ / 2)) *
        (zwMuHat (2 / 3) τ (2 * τ) - zwMuHat (1 / 3) τ (2 * τ)) ∧
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * n77_ad1_chi3 (n + 1) *
        (1 - (erfE (2 * (n + 1 : ℕ) * √τ.im) : ℂ)) *
        cexp (-(2 * π * I * (((n + 1 : ℕ) : ℂ)) ^ 2 * τ))) ((1 - n77_ad2_RD τ) / 3) ∧
    ∀ Q : ℂ, 1 - n77_ad2_RDhol Q / 2 = 1 / 2 + 3 / 2 * n77_ad1_F Q ∧
      1 + n77_ad2_RDhol Q / 2 = 3 / 2 - 3 / 2 * n77_ad1_F Q :=
  ⟨n77_ad2_C1_sub_C2_mu hτ, n77_ad2_Dhat hτ, n77_ad2_RD_erfc hτ, n77_ad2_partners⟩

end MockTheta.N77
