module

public import MockTheta.LemmaP261
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v221: Lemma P280, `θ₄` at the sixth root of unity `ζ = e^{iπ/3}`

`θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²}`. The coefficient `(−1)^kζ^{k²}` is `1` for `3 ∣ k` and
`e^{4πi/3} = ω²` otherwise, so `θ₄(ζe^{−τ}) = ω²Σ_k e^{−τk²} + (1 − ω²)Σ_m e^{−9τm²}`, and
Poisson summation (`Complex.tsum_exp_neg_quadratic`) gives
`θ₄(ζe^{−τ}) = (π/τ)^{1/2}Σ_j â_j e^{−π²j²/(9τ)}`, `â_j = ⅓Σ_r a_r e^{2πijr/3}`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.V221

open V216 V215

/-- `θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²}`. -/
def th4 (q : ℂ) : ℂ := ∑' k : ℤ, (-1) ^ k.natAbs * q ^ (k.natAbs ^ 2)

/-- `a₀ = 1`, `a₁ = a₂ = e^{4πi/3} = ω²`. -/
def aR : Fin 3 → ℂ := ![1, om ^ 2, om ^ 2]

/-- `â_j = ⅓·Σ_{r=0}^{2} a_r·e^{2πijr/3}`. -/
def ahat (j : ℤ) : ℂ := 1 / 3 * ∑ r : Fin 3, aR r * cexp (2 * π * I * j * (r : ℕ) / 3)

lemma om_sq_eq : om ^ 2 = cexp (4 * π * I / 3) := by
  rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-! ### The Gaussian sums -/

lemma summable_gauss {a : ℂ} (ha : 0 < a.re) : Summable fun k : ℤ ↦ cexp (-a * (k : ℂ) ^ 2) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (I * a / π)).2 (by
    rw [show I * a / π = I * (a / π) by ring, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      div_ofReal_re]
    exact div_pos ha Real.pi_pos)
  convert h using 2 with k
  rw [jacobiTheta₂_term]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma summable_norm_gauss {a : ℂ} (ha : 0 < a.re) :
    Summable fun k : ℤ ↦ ‖cexp (-a * (k : ℂ) ^ 2)‖ :=
  summable_norm_iff.2 (summable_gauss ha)

/-- Poisson: `Σ_k e^{−ak²} = (a/π)^{−1/2}·Σ_n e^{−π²n²/a}` for `Re a > 0`. -/
lemma gauss_poisson {a : ℂ} (ha : 0 < a.re) :
    ∑' k : ℤ, cexp (-a * (k : ℂ) ^ 2) =
      1 / (a / π) ^ (1 / 2 : ℂ) * ∑' n : ℤ, cexp (-(π ^ 2 / a) * (n : ℂ) ^ 2) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha' : 0 < (a / π).re := by rw [div_ofReal_re]; exact div_pos ha Real.pi_pos
  have h := Complex.tsum_exp_neg_quadratic ha' 0
  simp only [mul_zero, zero_mul, add_zero] at h
  convert h using 3 with k k
  · field_simp
  · field_simp

/-- `Σ_{k : 3 ∣ k} f(k) = Σ_m f(3m)`. -/
lemma tsum_three_dvd (f : ℤ → ℂ) :
    ∑' k : ℤ, (if (3 : ℤ) ∣ k then f k else 0) = ∑' m : ℤ, f (3 * m) := by
  have hg : Function.Injective fun m : ℤ ↦ 3 * m := fun a b h ↦ by simpa using h
  rw [← hg.tsum_eq]
  · exact tsum_congr fun m ↦ by simp
  · intro k hk
    by_cases h3 : (3 : ℤ) ∣ k
    · obtain ⟨m, rfl⟩ := h3; exact ⟨m, rfl⟩
    · simp [Function.mem_support, h3] at hk

/-! ### The coefficients -/

lemma neg_one_mul_zeta (n : ℕ) :
    (-1 : ℂ) ^ n * (-om ^ 2) ^ (n ^ 2) = if 3 ∣ n then 1 else om ^ 2 := by
  rw [neg_pow (om ^ 2), ← mul_assoc, ← pow_add, Even.neg_one_pow (by
    rw [show n + n ^ 2 = n * (n + 1) by ring]; exact Nat.even_mul_succ_self n), one_mul, ← pow_mul]
  have h3 := om_cube
  have hr : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hm : 2 * n ^ 2 % 3 = 2 * (n % 3) ^ 2 % 3 := by
    rw [Nat.mul_mod, Nat.pow_mod]; conv_rhs => rw [Nat.mul_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  interval_cases h : n % 3
  · rw [ite_eq_left rfl]
    exact (pow_congr_mod h3 (b := 0) (by rw [hm]; norm_num)).trans (pow_zero _)
  · rw [ite_eq_right (by norm_num)]
    exact pow_congr_mod h3 (by rw [hm]; norm_num)
  · rw [ite_eq_right (by norm_num)]
    exact pow_congr_mod h3 (by rw [hm]; norm_num)

lemma th4_term (τ : ℂ) (k : ℤ) :
    (-1) ^ k.natAbs * (cexp (π * I / 3) * cexp (-τ)) ^ (k.natAbs ^ 2) =
      (if (3 : ℤ) ∣ k then 1 else om ^ 2) * cexp (-τ * (k : ℂ) ^ 2) := by
  have hk : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hd : (3 ∣ k.natAbs) ↔ (3 : ℤ) ∣ k := Int.natCast_dvd.symm
  rw [mul_pow, ← mul_assoc, zeta6_eq, neg_one_mul_zeta, ← Complex.exp_nat_mul, hk]
  simp only [hd]
  ring_nf

/-- `e^{2πiz/3} = ω^{z mod 3}`. -/
lemma cexp_third (z : ℤ) : cexp (2 * π * I * z / 3) = om ^ (z % 3).toNat := by
  have hs0 : 0 ≤ z % 3 := Int.emod_nonneg _ (by norm_num)
  have hz : (z : ℂ) = 3 * ((z / 3 : ℤ) : ℂ) + (((z % 3).toNat : ℕ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hs0]
    exact_mod_cast (Int.mul_ediv_add_emod z 3).symm
  rw [hz, om, ← Complex.exp_nat_mul, show 2 * π * I * (3 * ((z / 3 : ℤ) : ℂ) +
      (((z % 3).toNat : ℕ) : ℂ)) / 3 = ((z / 3 : ℤ) : ℂ) * (2 * π * I) +
      (((z % 3).toNat : ℕ) : ℂ) * (2 * π * I / 3) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The closed form `â_j = ω²·[3 ∣ j] + (1 − ω²)/3`. -/
lemma ahat_eq (j : ℤ) : ahat j = (if (3 : ℤ) ∣ j then om ^ 2 else 0) + (1 - om ^ 2) / 3 := by
  have h3 := om_cube
  have e1 : cexp (2 * π * I * j * ((1 : Fin 3) : ℕ) / 3) = om ^ (j % 3).toNat := by
    rw [← cexp_third]; congr 1; simp
  have e2 : cexp (2 * π * I * j * ((2 : Fin 3) : ℕ) / 3) = om ^ ((2 * j) % 3).toNat := by
    rw [← cexp_third]; congr 1; push_cast; simp; ring
  rw [ahat, Fin.sum_univ_three, e1, e2]
  simp only [aR, Matrix.cons_val, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one]
  have hr0 : 0 ≤ j % 3 := Int.emod_nonneg _ (by norm_num)
  have hr1 : j % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have h2j : (2 * j) % 3 = (2 * (j % 3)) % 3 := by omega
  simp only [Int.dvd_iff_emod_eq_zero]
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with h | h | h
  · rw [h2j, h]; simp; ring
  · rw [h2j, h, ite_eq_right (by norm_num), show (1 : ℤ).toNat = 1 by rfl,
      show (2 * 1 % 3 : ℤ).toNat = 2 by rfl]
    linear_combination (om ^ 2 / 3) * om_sq_add
  · rw [h2j, h, ite_eq_right (by norm_num), show (2 : ℤ).toNat = 2 by rfl,
      show (2 * 2 % 3 : ℤ).toNat = 1 by rfl]
    linear_combination (om ^ 2 / 3) * om_sq_add

/-! ### The lemma -/

lemma re_inv_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < (τ⁻¹).re := by
  rw [inv_re]; exact div_pos hτ (normSq_pos.2 fun h ↦ by simp [h] at hτ)

lemma one_div_cpow_half {a : ℂ} (ha : 0 < a.re) : 1 / a ^ (1 / 2 : ℂ) = a⁻¹ ^ (1 / 2 : ℂ) := by
  rw [inv_cpow _ _ (fun h ↦ by
    have := (Complex.arg_eq_pi_iff.1 h).1; linarith), one_div]

lemma cpow_half_nine {a : ℂ} (ha : 0 < a.re) :
    1 / (9 * a) ^ (1 / 2 : ℂ) = 1 / 3 * (1 / a ^ (1 / 2 : ℂ)) := by
  have h9 : (9 : ℂ) = ((9 : ℝ) : ℂ) := by norm_num
  have harg : (9 : ℂ).arg + a.arg ∈ Set.Ioc (-π) π := by
    rw [h9, arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact ⟨neg_pi_lt_arg a, arg_le_pi a⟩
  have h3 : (9 : ℂ) ^ (1 / 2 : ℂ) = 3 := by
    rw [h9, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by norm_num),
      ← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [mul_cpow harg, h3]
  have : a ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ by simp [h.1] at ha
  field_simp

lemma tsum_three_dvd_gauss (a : ℂ) :
    ∑' k : ℤ, (if (3 : ℤ) ∣ k then cexp (-a * (k : ℂ) ^ 2) else 0) =
      ∑' m : ℤ, cexp (-(9 * a) * (m : ℂ) ^ 2) := by
  rw [tsum_three_dvd (fun k : ℤ ↦ cexp (-a * (k : ℂ) ^ 2))]
  refine tsum_congr fun m ↦ ?_
  push_cast; ring_nf

lemma summable_three_dvd {a : ℂ} (ha : 0 < a.re) :
    Summable fun k : ℤ ↦ if (3 : ℤ) ∣ k then cexp (-a * (k : ℂ) ^ 2) else 0 :=
  Summable.of_norm_bounded (summable_norm_gauss ha) fun k ↦ by split_ifs <;> simp

lemma re_coef_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < (π ^ 2 / (9 * τ) : ℂ).re := by
  rw [show (π ^ 2 / (9 * τ) : ℂ) = ((π ^ 2 / 9 : ℝ) : ℂ) * τ⁻¹ by push_cast; field_simp,
    re_ofReal_mul]
  exact mul_pos (by positivity) (re_inv_pos hτ)

/-- The formula of Lemma P280. -/
theorem th4_zeta6 {τ : ℂ} (hτ : 0 < τ.re) :
    th4 (cexp (π * I / 3) * cexp (-τ)) =
      (π / τ) ^ (1 / 2 : ℂ) * ∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) := by
  have h9 : 0 < (9 * τ).re := by
    rw [show (9 : ℂ) * τ = ((9 : ℝ) : ℂ) * τ by norm_num, re_ofReal_mul]; linarith
  have hτπ : 0 < (τ / π).re := by rw [div_ofReal_re]; exact div_pos hτ Real.pi_pos
  have hb := re_coef_pos hτ
  have hs1 := summable_gauss hτ
  have hs3 := summable_three_dvd hτ
  have e1 : th4 (cexp (π * I / 3) * cexp (-τ)) = om ^ 2 * ∑' k : ℤ, cexp (-τ * (k : ℂ) ^ 2) +
      (1 - om ^ 2) * ∑' k : ℤ, (if (3 : ℤ) ∣ k then cexp (-τ * (k : ℂ) ^ 2) else 0) := by
    rw [th4, ← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs3.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    rw [th4_term]; split_ifs <;> ring
  have e4 : ∑' n : ℤ, cexp (-(π ^ 2 / τ) * (n : ℂ) ^ 2) =
      ∑' j : ℤ, (if (3 : ℤ) ∣ j then cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) else 0) := by
    rw [tsum_three_dvd_gauss]
    refine tsum_congr fun m ↦ ?_
    have : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
    congr 1; field_simp
  have e5 : ∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) =
      om ^ 2 * ∑' j : ℤ, (if (3 : ℤ) ∣ j then cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) else 0) +
        (1 - om ^ 2) / 3 * ∑' j : ℤ, cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_three_dvd hb).mul_left _).tsum_add ((summable_gauss hb).mul_left _)]
    refine tsum_congr fun j ↦ ?_
    rw [ahat_eq]; split_ifs <;> ring
  rw [e1, tsum_three_dvd_gauss, gauss_poisson hτ, gauss_poisson h9, e4, e5,
    show 9 * τ / π = 9 * (τ / π) by ring, cpow_half_nine hτπ, one_div_cpow_half hτπ, inv_div,
    show (π : ℂ) ^ 2 / (9 * τ) = π ^ 2 / (9 * τ) from rfl]
  ring

lemma ahat_zero : ahat 0 = -I / √3 := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have key : om ^ 2 + (1 - om ^ 2) / 3 = -((√3 : ℝ) : ℂ) * I / 3 := by
    rw [om_eq]; push_cast
    linear_combination (√3 : ℂ) ^ 2 / 6 * I_sq - 1 / 6 * hs
  rw [ahat_eq, ite_eq_left (dvd_zero _), key, div_eq_div_iff (by norm_num) h3]
  linear_combination (-I) * hs

lemma norm_ahat_le (j : ℤ) : ‖ahat j‖ ≤ 1 := by
  have h1 : ∀ r : Fin 3, ‖aR r * cexp (2 * π * I * j * (r : ℕ) / 3)‖ = 1 := fun r ↦ by
    rw [norm_mul, Complex.norm_exp]
    have : (2 * π * I * j * (r : ℕ) / 3 : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
    fin_cases r <;> simp [aR, norm_pow, norm_om]
  rw [ahat, norm_mul]
  calc ‖(1 / 3 : ℂ)‖ * ‖∑ r : Fin 3, aR r * cexp (2 * π * I * j * (r : ℕ) / 3)‖
      ≤ ‖(1 / 3 : ℂ)‖ * ∑ r : Fin 3, ‖aR r * cexp (2 * π * I * j * (r : ℕ) / 3)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = 1 := by simp only [h1, sum_const, card_univ, Fintype.card_fin]; norm_num

lemma inv_re_tau {t σ : ℝ} (ht : 0 < t) :
    ((t * (1 + σ * I) : ℂ)⁻¹).re = 1 / (t * (1 + σ ^ 2)) := by
  rw [inv_re, normSq_apply]
  simp
  field_simp

lemma norm_E_le {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ √15) (j : ℤ) :
    ‖cexp (-(π ^ 2 / (9 * (t * (1 + σ * I)))) * (j : ℂ) ^ 2)‖ ≤
      Real.exp (-π ^ 2 / (144 * t)) ^ j.natAbs := by
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := sq_le_sq' (abs_le.1 hσ).1 (abs_le.1 hσ).2
    rwa [Real.sq_sqrt (by norm_num)] at this
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [show -(π ^ 2 / (9 * (t * (1 + σ * I)))) * (j : ℂ) ^ 2 =
      ((-(π ^ 2 / 9) * (j : ℝ) ^ 2 : ℝ) : ℂ) * (t * (1 + σ * I) : ℂ)⁻¹ by push_cast; field_simp,
    re_ofReal_mul, inv_re_tau ht]
  have hj : (j.natAbs : ℝ) ≤ (j : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← sq_abs]
    rcases eq_or_ne j 0 with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      nlinarith
  have hR : 1 / (16 * t) ≤ 1 / (t * (1 + σ ^ 2)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hpi : 0 < π ^ 2 := by positivity
  have hn : (0 : ℝ) ≤ j.natAbs := Nat.cast_nonneg _
  calc -(π ^ 2 / 9) * (j : ℝ) ^ 2 * (1 / (t * (1 + σ ^ 2)))
      ≤ -(π ^ 2 / 9) * j.natAbs * (1 / (16 * t)) := by
        have h1 : 0 ≤ 1 / (16 * t) := by positivity
        have : (j.natAbs : ℝ) * (1 / (16 * t)) ≤ (j : ℝ) ^ 2 * (1 / (t * (1 + σ ^ 2))) :=
          mul_le_mul hj hR h1 (by positivity)
        nlinarith
    _ = j.natAbs * (-π ^ 2 / (144 * t)) := by field_simp; ring

lemma eta_bound {t σ : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 30) (hσ : |σ| ≤ √15) :
    ‖∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * (t * (1 + σ * I)))) * (j : ℂ) ^ 2) - ahat 0‖ ≤
      3 * Real.exp (-π ^ 2 / (144 * t)) := by
  set x := Real.exp (-π ^ 2 / (144 * t))
  set f : ℤ → ℂ := fun j ↦ ahat j * cexp (-(π ^ 2 / (9 * (t * (1 + σ * I)))) * (j : ℂ) ^ 2)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx3 : x ≤ 1 / 3 := by
    have hpi : 3.1 < π := by have := Real.pi_gt_d2; norm_num at this ⊢; linarith
    have hy : 2 ≤ π ^ 2 / (144 * t) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have := Real.add_one_le_exp (π ^ 2 / (144 * t))
    have hx : x * Real.exp (π ^ 2 / (144 * t)) = 1 := by
      rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (π ^ 2 / (144 * t))]
  have hf : ∀ j : ℤ, ‖f j‖ ≤ x ^ j.natAbs := fun j ↦ by
    simp only [f]; rw [norm_mul]
    calc ‖ahat j‖ * _ ≤ 1 * x ^ j.natAbs :=
          mul_le_mul (norm_ahat_le j) (norm_E_le ht hσ j) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hg : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
    have := (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left x
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using this
  have hb1 : ∀ n : ℕ, ‖f (n + 1)‖ ≤ x ^ (n + 1) := fun n ↦ by
    have := hf (n + 1); rwa [show ((n : ℤ) + 1).natAbs = n + 1 by omega] at this
  have hb2 : ∀ n : ℕ, ‖f (-(n + 1))‖ ≤ x ^ (n + 1) := fun n ↦ by
    have := hf (-(n + 1)); rwa [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega] at this
  have hs1 : Summable fun n : ℕ ↦ f (n + 1) := Summable.of_norm_bounded hg.summable hb1
  have hs2 : Summable fun n : ℕ ↦ f (-(n + 1)) := Summable.of_norm_bounded hg.summable hb2
  have e : ∑' j : ℤ, f j - ahat 0 = (∑' n : ℕ, f (n + 1)) + ∑' n : ℕ, f (-(n + 1)) := by
    rw [tsum_of_add_one_of_neg_add_one hs1 hs2]
    simp [f]; ring
  change ‖∑' j : ℤ, f j - ahat 0‖ ≤ 3 * x
  rw [e]
  calc ‖(∑' n : ℕ, f (n + 1)) + ∑' n : ℕ, f (-(n + 1))‖
      ≤ x / (1 - x) + x / (1 - x) :=
        (norm_add_le _ _).trans (add_le_add (tsum_of_norm_bounded hg hb1)
          (tsum_of_norm_bounded hg hb2))
    _ ≤ 3 * x := by
        rw [← add_div, div_le_iff₀ (by linarith)]; nlinarith

lemma mean_zero : ∑ k ∈ range 6, (-1 : ℂ) ^ k * om ^ (k ^ 2) = 0 := by
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  linear_combination (-om ^ 22 - om ^ 19 - om ^ 16 - om ^ 6 - om ^ 3 + om - 1) * om_cube

/-- **Lemma P280**: for `Re τ > 0`, with `ζ = e^{iπ/3}`,
`θ₄(ζ·e^{−τ}) = (π/τ)^{1/2}·Σ_{j∈ℤ} â_j·e^{−π²j²/(9τ)}`, `â_j = ⅓Σ_{r=0}^{2} a_r e^{2πijr/3}`,
`a₀ = 1`, `a₁ = a₂ = e^{4πi/3}`; `â₀ = −i/√3` and `|â_j| ≤ 1`; for `|σ| ≤ √15` and
`0 < t ≤ t₀ = 1/30`: `θ₄(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3 + η)`, `|η| ≤ 3·e^{−π²/(144t)}`; and at the
third roots of unity the mean value is `0`: `Σ_{k<6} (−1)^k ω^{k²} = 0`.

[formalises: v221 Lemma P280]

Scope: `θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²}` as a `tsum` over `ℤ` (`th4`), `(π/τ)^{1/2}` the principal
power; `a₁ = a₂ = ω²` with `ω² = e^{4πi/3}` (`om_sq_eq`); `η` is
`Σ_j â_j e^{−π²j²/(9τ)} − â₀`, `τ = t(1 + iσ)`. The statement that `θ₄` is exponentially small at
the third roots is the mean value only. -/
theorem lemmaP280 :
    (∀ τ : ℂ, 0 < τ.re → th4 (cexp (π * I / 3) * cexp (-τ)) =
      (π / τ) ^ (1 / 2 : ℂ) * ∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * τ)) * (j : ℂ) ^ 2)) ∧
    ahat 0 = -I / √3 ∧ (∀ j, ‖ahat j‖ ≤ 1) ∧
    (∀ t σ : ℝ, 0 < t → t ≤ 1 / 30 → |σ| ≤ √15 →
      ‖∑' j : ℤ, ahat j * cexp (-(π ^ 2 / (9 * (t * (1 + σ * I)))) * (j : ℂ) ^ 2) - ahat 0‖ ≤
        3 * Real.exp (-π ^ 2 / (144 * t))) ∧
    ∑ k ∈ range 6, (-1 : ℂ) ^ k * om ^ (k ^ 2) = 0 :=
  ⟨fun _ hτ ↦ th4_zeta6 hτ, ahat_zero, norm_ahat_le, fun _ _ ht ht' hσ ↦ eta_bound ht ht' hσ,
    mean_zero⟩

end MockTheta.V221
