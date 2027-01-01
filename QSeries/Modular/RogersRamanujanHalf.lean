module

public import QSeries.Modular.RogersRamanujanVector
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan functions at `4x` and at `x + ½`

With `g = q^{−1/60}G` (`rrG`), `h = q^{11/60}H` (`rrH`), `A = (2/√5)cos(π/10) = (2/√5)sin(2π/5)`
(`rrCosA`), `B = (2/√5)cos(3π/10) = (2/√5)sin(π/5)` (`rrCosB`) and `σ = −1/(4x)`:

* `rrG_four_mul`, `rrH_four_mul`: `g(4x) = A g(σ) + B h(σ)`, `h(4x) = B g(σ) − A h(σ)`
  (the `S`-law at `σ`);
* `rrG_add_half`, `rrH_add_half`: `g(x + ½) = B g(σ + ½) + A e^{−πi/5} h(σ + ½)`,
  `h(x + ½) = A e^{πi/5} g(σ + ½) − B h(σ + ½)`.

For the second pair, `σ + ½` is the image of `x + ½` under `τ ↦ (τ − 1)/(2τ − 1)`: the chain
`x + ½ → x − ½ → −1/(x − ½) → −1/(x − ½) − 2 → σ + ½` uses the laws of `g`, `h` under `τ ↦ τ + 1`
and `τ ↦ −1/τ` (`rrG_add_one`, `rrG_S_cos`, …), and the product of the four matrices is evaluated
in `ℚ(ω)`, `ω = e^{πi/10}` (`zeta20`), where `A = 1/(ω³ + ω⁻³)`, `B = 1/(ω + ω⁻¹)`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-! ### The field `ℚ(e^{πi/10})` -/

/-- `ω = e^{πi/10}`, a primitive 20th root of unity. -/
def zeta20 : ℂ := cexp (π * I / 10)

lemma zeta20_pow (k : ℕ) : zeta20 ^ k = cexp (k * (π * I / 10)) := by
  rw [zeta20, ← Complex.exp_nat_mul]

lemma zeta20_pow_ten : zeta20 ^ 10 = -1 := by
  rw [zeta20_pow, ← Complex.exp_pi_mul_I]
  congr 1; push_cast; ring

lemma exp_neg_eq_zeta20 {k : ℕ} (hk : k ≤ 10) :
    cexp (-(k * (π * I / 10))) = -zeta20 ^ (10 - k) := by
  have h1 : cexp (-(k * (π * I / 10))) * zeta20 ^ k = 1 := by
    rw [zeta20_pow, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : -zeta20 ^ (10 - k) * zeta20 ^ k = 1 := by
    rw [neg_mul, ← pow_add, Nat.sub_add_cancel hk, zeta20_pow_ten, neg_neg]
  exact mul_right_cancel₀ (pow_ne_zero k (Complex.exp_ne_zero _)) (h1.trans h2.symm)

lemma two_cos_pi_div_ten : 2 * ((Real.cos (π / 10) : ℝ) : ℂ) = zeta20 - zeta20 ^ 9 := by
  have h1 := zeta20_pow 1
  have h2 := exp_neg_eq_zeta20 (k := 1) (by norm_num)
  rw [pow_one, Nat.cast_one, one_mul] at h1
  rw [Nat.cast_one, one_mul] at h2
  rw [Complex.ofReal_cos, Complex.cos,
    show ((π / 10 : ℝ) : ℂ) * I = π * I / 10 by push_cast; ring,
    show -((π / 10 : ℝ) : ℂ) * I = -(π * I / 10) by push_cast; ring, ← h1, h2]
  ring

lemma two_cos_three_pi_div_ten :
    2 * ((Real.cos (3 * π / 10) : ℝ) : ℂ) = zeta20 ^ 3 - zeta20 ^ 7 := by
  have h1 := zeta20_pow 3
  have h2 := exp_neg_eq_zeta20 (k := 3) (by norm_num)
  rw [Complex.ofReal_cos, Complex.cos,
    show ((3 * π / 10 : ℝ) : ℂ) * I = (3 : ℕ) * (π * I / 10) by push_cast; ring,
    show -((3 * π / 10 : ℝ) : ℂ) * I = -((3 : ℕ) * (π * I / 10)) by push_cast; ring, ← h1, h2]
  ring

lemma four_cos_mul_cos : 4 * Real.cos (π / 10) * Real.cos (3 * π / 10) = √5 := by
  have h := Real.cos_add_cos (2 * (π / 5)) (π / 5)
  rw [show (2 * (π / 5) + π / 5) / 2 = 3 * π / 10 by ring,
    show (2 * (π / 5) - π / 5) / 2 = π / 10 by ring, Real.cos_two_mul,
    Real.cos_pi_div_five] at h
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-2 : ℝ) * h + (1 / 4 : ℝ) * h5

/-- `ω⁸ − ω⁶ + ω⁴ − ω² + 1 = 0` (the 20th cyclotomic polynomial). -/
lemma zeta20_cyclotomic : zeta20 ^ 8 - zeta20 ^ 6 + zeta20 ^ 4 - zeta20 ^ 2 + 1 = 0 := by
  have h : (zeta20 ^ 2 + 1) * (zeta20 ^ 8 - zeta20 ^ 6 + zeta20 ^ 4 - zeta20 ^ 2 + 1) = 0 := by
    linear_combination zeta20_pow_ten
  refine (mul_eq_zero.1 h).resolve_left ?_
  have e : zeta20 ^ 2 + 1 = zeta20 * (2 * ((Real.cos (π / 10) : ℝ) : ℂ)) := by
    rw [two_cos_pi_div_ten]; linear_combination zeta20_pow_ten
  have hc : 0 < Real.cos (π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [e]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hc.ne'))

lemma rrCosA_mul : (rrCosA : ℂ) * (zeta20 ^ 3 - zeta20 ^ 7) = 1 := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have h : rrCosA * (2 * Real.cos (3 * π / 10)) = 1 := by
    rw [rrCosA, show 2 / √5 * Real.cos (π / 10) * (2 * Real.cos (3 * π / 10)) =
      4 * Real.cos (π / 10) * Real.cos (3 * π / 10) / √5 by ring, four_cos_mul_cos,
      div_self h5.ne']
  rw [← two_cos_three_pi_div_ten]
  exact_mod_cast h

lemma rrCosB_mul : (rrCosB : ℂ) * (zeta20 - zeta20 ^ 9) = 1 := by
  have h5 : (0 : ℝ) < √5 := Real.sqrt_pos.2 (by norm_num)
  have h : rrCosB * (2 * Real.cos (π / 10)) = 1 := by
    rw [rrCosB, show 2 / √5 * Real.cos (3 * π / 10) * (2 * Real.cos (π / 10)) =
      4 * Real.cos (π / 10) * Real.cos (3 * π / 10) / √5 by ring, four_cos_mul_cos,
      div_self h5.ne']
  rw [← two_cos_pi_div_ten]
  exact_mod_cast h

/-- `A = (−3ω⁷ + ω⁵ + ω³ + 2ω)/5`. -/
lemma rrCosA_eq_zeta20 :
    (rrCosA : ℂ) = (-3 * zeta20 ^ 7 + zeta20 ^ 5 + zeta20 ^ 3 + 2 * zeta20) / 5 := by
  linear_combination (-3 * zeta20 ^ 7 + zeta20 ^ 5 + zeta20 ^ 3 + 2 * zeta20) / 5 * rrCosA_mul -
    (rrCosA : ℂ) * (3 / 5 * zeta20 ^ 6 + 2 / 5 * zeta20 ^ 4 - zeta20 ^ 2 - 1) * zeta20_cyclotomic

/-- `B = (−ω⁷ + 2ω⁵ − 3ω³ + 4ω)/5`. -/
lemma rrCosB_eq_zeta20 :
    (rrCosB : ℂ) = (-zeta20 ^ 7 + 2 * zeta20 ^ 5 - 3 * zeta20 ^ 3 + 4 * zeta20) / 5 := by
  linear_combination (-zeta20 ^ 7 + 2 * zeta20 ^ 5 - 3 * zeta20 ^ 3 + 4 * zeta20) / 5 *
      rrCosB_mul -
    (rrCosB : ℂ) * (1 / 5 * zeta20 ^ 8 - 1 / 5 * zeta20 ^ 6 + 1 / 5 * zeta20 ^ 4 -
      1 / 5 * zeta20 ^ 2 - 1) * zeta20_cyclotomic

lemma rr_half_c1 :
    -zeta20 ^ 9 * (rrCosA : ℂ) ^ 2 + zeta20 ^ 7 * (rrCosB : ℂ) ^ 2 - rrCosB = 0 := by
  rw [rrCosA_eq_zeta20, rrCosB_eq_zeta20]
  linear_combination (-9 * zeta20 ^ 15 / 25 - 2 * zeta20 ^ 13 / 25 + 8 * zeta20 ^ 11 / 25 +
    21 * zeta20 ^ 9 / 25 - zeta20 ^ 7 / 5 + zeta20 ^ 5 / 5 - zeta20 ^ 3 / 5 - 4 * zeta20 / 5) *
    zeta20_cyclotomic

lemma rr_half_c2 : (rrCosB : ℂ) * (zeta20 ^ 9 + zeta20 ^ 7) = zeta20 ^ 8 := by
  linear_combination zeta20 ^ 8 * rrCosB_mul + (rrCosB : ℂ) * zeta20 ^ 7 * zeta20_pow_ten

lemma rr_half_c3 : (rrCosB : ℂ) * (zeta20 ^ 3 + zeta20) = zeta20 ^ 2 := by
  linear_combination zeta20 ^ 2 * rrCosB_mul + (rrCosB : ℂ) * zeta20 * zeta20_pow_ten

lemma rr_half_c4 :
    zeta20 ^ 3 * (rrCosB : ℂ) ^ 2 - zeta20 * (rrCosA : ℂ) ^ 2 + rrCosB = 0 := by
  rw [rrCosA_eq_zeta20, rrCosB_eq_zeta20]
  linear_combination (zeta20 ^ 9 / 25 - 12 * zeta20 ^ 7 / 25 + 3 * zeta20 ^ 5 / 25 +
    zeta20 ^ 3 / 25 + 4 * zeta20 / 5) * zeta20_cyclotomic

/-! ### The laws -/

/-- `g(4x) = A g(−1/(4x)) + B h(−1/(4x))`. -/
theorem rrG_four_mul {x : ℂ} (hx : 0 < x.im) :
    rrG (4 * x) = rrCosA * rrG (-1 / (4 * x)) + rrCosB * rrH (-1 / (4 * x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hx4 : 0 < (4 * x).im := by rw [show (4 * x).im = 4 * x.im by simp]; positivity
  have h := rrG_S_cos (im_neg_one_div_pos hx4)
  rwa [show -1 / (-1 / (4 * x)) = 4 * x by field_simp] at h

/-- `h(4x) = B g(−1/(4x)) − A h(−1/(4x))`. -/
theorem rrH_four_mul {x : ℂ} (hx : 0 < x.im) :
    rrH (4 * x) = rrCosB * rrG (-1 / (4 * x)) - rrCosA * rrH (-1 / (4 * x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hx4 : 0 < (4 * x).im := by rw [show (4 * x).im = 4 * x.im by simp]; positivity
  have h := rrH_S_cos (im_neg_one_div_pos hx4)
  rwa [show -1 / (-1 / (4 * x)) = 4 * x by field_simp] at h

/-- The chain `x + ½ → x − ½ → −1/(x − ½) → −1/(x − ½) − 2 → −1/(4x) + ½` for `g`, `h`. -/
lemma rr_half_chain {x : ℂ} (hx : 0 < x.im) :
    rrG (x + 1 / 2) = cexp (-(2 * π * I / 60)) *
      (rrCosA * (cexp (-(2 * π * I / 60)) ^ 2 *
          (rrCosA * rrG (-1 / (4 * x) + 1 / 2) + rrCosB * rrH (-1 / (4 * x) + 1 / 2))) +
        rrCosB * (cexp (2 * π * I * 11 / 60) ^ 2 *
          (rrCosB * rrG (-1 / (4 * x) + 1 / 2) - rrCosA * rrH (-1 / (4 * x) + 1 / 2)))) ∧
    rrH (x + 1 / 2) = cexp (2 * π * I * 11 / 60) *
      (rrCosB * (cexp (-(2 * π * I / 60)) ^ 2 *
          (rrCosA * rrG (-1 / (4 * x) + 1 / 2) + rrCosB * rrH (-1 / (4 * x) + 1 / 2))) -
        rrCosA * (cexp (2 * π * I * 11 / 60) ^ 2 *
          (rrCosB * rrG (-1 / (4 * x) + 1 / 2) - rrCosA * rrH (-1 / (4 * x) + 1 / 2)))) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℂ, t1 = x - 1 / 2 := ⟨_, rfl⟩
  have h1 : 0 < t1.im := by simpa [ht1] using hx
  have h10 : t1 ≠ 0 := fun h ↦ by rw [h, zero_im] at h1; exact lt_irrefl _ h1
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℂ, t2 = -1 / t1 := ⟨_, rfl⟩
  have h2 : 0 < t2.im := by rw [ht2]; exact im_neg_one_div_pos h1
  obtain ⟨t3, ht3⟩ : ∃ t3 : ℂ, t3 = t2 - 2 := ⟨_, rfl⟩
  have h3 : 0 < t3.im := by simpa [ht3] using h2
  have h30 : t3 ≠ 0 := fun h ↦ by rw [h, zero_im] at h3; exact lt_irrefl _ h3
  obtain ⟨t4, ht4⟩ : ∃ t4 : ℂ, t4 = -1 / t3 := ⟨_, rfl⟩
  have h4 : 0 < t4.im := by rw [ht4]; exact im_neg_one_div_pos h3
  have e3' : t3 = -2 * x / t1 := by
    rw [ht3, ht2, eq_div_iff h10, sub_mul, div_mul_cancel₀ _ h10, ht1]; ring
  have e4 : -1 / (4 * x) + 1 / 2 = t4 := by
    rw [ht4, e3']; field_simp; rw [ht1]; ring
  have e1 : x + 1 / 2 = t1 + 1 := by rw [ht1]; ring
  have e2 : t1 = -1 / t2 := by rw [ht2]; field_simp
  have e3 : t2 = t3 + 1 + 1 := by rw [ht3]; ring
  have e5 : t3 = -1 / t4 := by rw [ht4]; field_simp
  have G1 := rrG_add_one t1
  have H1 := rrH_add_one t1
  have G2 := rrG_S_cos h2
  have H2 := rrH_S_cos h2
  have G3 : rrG t2 = cexp (-(2 * π * I / 60)) ^ 2 * rrG t3 := by
    rw [e3, rrG_add_one, rrG_add_one]; ring
  have H3 : rrH t2 = cexp (2 * π * I * 11 / 60) ^ 2 * rrH t3 := by
    rw [e3, rrH_add_one, rrH_add_one]; ring
  have G4 := rrG_S_cos h4
  have H4 := rrH_S_cos h4
  rw [← e2] at G2 H2
  rw [← e5] at G4 H4
  rw [e4, e1, G1, H1, G2, H2, G3, H3, G4, H4]
  exact ⟨rfl, rfl⟩

lemma rr_half_t13 : cexp (-(2 * π * I / 60)) ^ 3 = -zeta20 ^ 9 := by
  have h := exp_neg_eq_zeta20 (k := 1) (by norm_num)
  rw [← h, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma rr_half_t122 :
    cexp (-(2 * π * I / 60)) * cexp (2 * π * I * 11 / 60) ^ 2 = zeta20 ^ 7 := by
  rw [zeta20_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma rr_half_t221 :
    cexp (2 * π * I * 11 / 60) * cexp (-(2 * π * I / 60)) ^ 2 = zeta20 ^ 3 := by
  rw [zeta20_pow, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma rr_half_t23 : cexp (2 * π * I * 11 / 60) ^ 3 = -zeta20 := by
  have h : zeta20 ^ 11 = -zeta20 := by linear_combination zeta20 * zeta20_pow_ten
  rw [← h, zeta20_pow, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- `g(x + ½) = B g(σ + ½) + A e^{−πi/5} h(σ + ½)`, `σ = −1/(4x)`. -/
theorem rrG_add_half {x : ℂ} (hx : 0 < x.im) :
    rrG (x + 1 / 2) = rrCosB * rrG (-1 / (4 * x) + 1 / 2) +
      rrCosA * cexp (-(π * I / 5)) * rrH (-1 / (4 * x) + 1 / 2) := by
  have hE : cexp (-(π * I / 5)) = -zeta20 ^ 8 := by
    have h := exp_neg_eq_zeta20 (k := 2) (by norm_num)
    rw [← h]; congr 1; push_cast; ring
  rw [(rr_half_chain hx).1, hE]
  set g := rrG (-1 / (4 * x) + 1 / 2)
  set h := rrH (-1 / (4 * x) + 1 / 2)
  linear_combination ((rrCosA : ℂ) ^ 2 * g + rrCosA * rrCosB * h) * rr_half_t13 +
    ((rrCosB : ℂ) ^ 2 * g - rrCosA * rrCosB * h) * rr_half_t122 + g * rr_half_c1 -
    h * rrCosA * rr_half_c2

/-- `h(x + ½) = A e^{πi/5} g(σ + ½) − B h(σ + ½)`, `σ = −1/(4x)`. -/
theorem rrH_add_half {x : ℂ} (hx : 0 < x.im) :
    rrH (x + 1 / 2) = rrCosA * cexp (π * I / 5) * rrG (-1 / (4 * x) + 1 / 2) -
      rrCosB * rrH (-1 / (4 * x) + 1 / 2) := by
  have hE : cexp (π * I / 5) = zeta20 ^ 2 := by
    rw [zeta20_pow]; congr 1; push_cast; ring
  rw [(rr_half_chain hx).2, hE]
  set g := rrG (-1 / (4 * x) + 1 / 2)
  set h := rrH (-1 / (4 * x) + 1 / 2)
  linear_combination ((rrCosA : ℂ) * rrCosB * g + (rrCosB : ℂ) ^ 2 * h) * rr_half_t221 -
    ((rrCosA : ℂ) * rrCosB * g - (rrCosA : ℂ) ^ 2 * h) * rr_half_t23 + g * rrCosA * rr_half_c3 +
    h * rr_half_c4

end QSeries.Modular
