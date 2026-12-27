module

public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# The transform `ĉ` is an involution on odd periodic functions

For `ĉ(m) = (−i/√M)·Σ_{a mod M} c(a)·e^{2πima/M}` (`QSeries.Modular.oddCharHat`) we prove

* `sum_range_cexp_int`: `Σ_{a<M} e^{2πina/M} = M` if `M ∣ n` and `0` otherwise;
* `oddCharHat_oddCharHat`: `(ĉ)^ = c` for every odd `M`-periodic `c`;
* `oddCharTheta_S_hat`: the `S`-law in the form `F_c(−1/z) = (−iz)^{3/2}·F_ĉ(z)` for `Im z > 0`,
  obtained from `oddCharTheta_S` at `−1/z` (without the involution).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- `Σ_{a<M} e^{2πina/M} = M` if `M ∣ n` and `0` otherwise. -/
theorem sum_range_cexp_int {M : ℕ} (hM : 0 < M) (n : ℤ) :
    ∑ a ∈ Finset.range M, cexp (2 * π * I * n * a / M) = if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set x : ℂ := cexp (2 * π * I * n / M) with hx
  have hpow : ∀ a : ℕ, cexp (2 * π * I * n * a / M) = x ^ a := fun a ↦ by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [hpow]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : x = 1 := by
      rw [hx, show 2 * π * I * (((M : ℤ) * t : ℤ) : ℂ) / M = t * (2 * π * I) by
        push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · have hx1 : x ≠ 1 := by
      intro h1
      rw [hx, Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      apply h
      refine ⟨t, ?_⟩
      have h2 : (n : ℂ) = M * t := by
        field_simp at ht
        linear_combination ht
      exact_mod_cast h2
    rw [geom_sum_eq hx1]
    have : x ^ M = 1 := by
      rw [hx, ← Complex.exp_nat_mul, show (M : ℂ) * (2 * π * I * n / M) = n * (2 * π * I) by
        field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I n
    simp [this]

/-- **`(ĉ)^ = c`** for every odd `M`-periodic `c`. -/
theorem oddCharHat_oddCharHat {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) (m : ℤ) :
    oddCharHat M (oddCharHat M c) m = c m := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hs : ((√M : ℝ) : ℂ) * (√M : ℝ) = M := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]; push_cast; rfl
  have hs0 : ((√M : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast hM
  -- swap the two finite sums
  have hII : (-I / ((√M : ℝ) : ℂ)) * (-I / ((√M : ℝ) : ℂ)) = -(1 / M) := by
    rw [div_mul_div_comm, ← hs]
    field_simp
    linear_combination I_sq
  have h1 : oddCharHat M (oddCharHat M c) m = -(1 / M) * ∑ b ∈ Finset.range M,
      c b * ∑ a ∈ Finset.range M, cexp (2 * π * I * ((b + m : ℤ) : ℂ) * a / M) := by
    simp only [oddCharHat, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show 2 * π * I * (((b : ℤ) + m : ℤ) : ℂ) * a / M =
      2 * π * I * ((a : ℤ) : ℂ) * b / M + 2 * π * I * m * a / M by push_cast; ring,
      Complex.exp_add]
    push_cast
    linear_combination (c b * cexp (2 * π * I * a * b / M) * cexp (2 * π * I * m * a / M)) * hII
  rw [h1]
  simp only [sum_range_cexp_int hM]
  -- only `b ≡ −m` survives
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  set b0 : ℕ := ((-m) % M).toNat with hb0
  have hb0v : (b0 : ℤ) = (-m) % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne')
  have hb0lt : b0 < M := by
    have := Int.emod_lt_of_pos (-m) hM'; omega
  rw [Finset.sum_eq_single b0]
  · rw [ite_eq_left ⟨-((-m) / M), by
      rw [hb0v]; have := Int.emod_add_mul_ediv (-m) M; linarith⟩]
    have hc : c b0 = c (-m) := by
      rw [show ((b0 : ℕ) : ℤ) = -m + (-((-m) / M)) * M by
        rw [hb0v]; have := Int.emod_add_mul_ediv (-m) M; linarith]
      exact hper.int_mul _ _
    rw [hc, hodd]
    field_simp
  · intro b hb hne
    rw [ite_eq_right, mul_zero]
    rintro ⟨t, ht⟩
    apply hne
    have hb' : (b : ℤ) < M := by exact_mod_cast Finset.mem_range.mp hb
    have : (b : ℤ) = (-m) % M := by
      rw [show (-m : ℤ) = b - M * t by linarith, Int.sub_mul_emod_self_left]
      exact (Int.emod_eq_of_lt (by positivity) hb').symm
    omega
  · intro h; exact absurd (Finset.mem_range.mpr hb0lt) h

/-- **The `S`-law with the hat on the right**: for odd `M`-periodic `c` and `Im z > 0`,
`F_c(−1/z) = (−iz)^{3/2}·F_ĉ(z)`. -/
theorem oddCharTheta_S_hat {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta M c (-1 / z) = (-I * z) ^ ((3 : ℂ) / 2) * oddCharTheta M (oddCharHat M c) z := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hw : 0 < (-1 / z).im := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr hz0)
  have h := oddCharTheta_S_inv hM hper hodd hw
  rw [show -1 / (-1 / z) = z by field_simp] at h
  rw [h]
  congr 1
  -- `(−i·(−1/z))^{−3/2} = (−iz)^{3/2}`
  have hu : -I * (-1 / z) = (-I * z)⁻¹ := by
    field_simp
    linear_combination I_sq
  have harg : (-I * z).arg ≠ π := by
    intro h
    have hre : 0 < (-I * z).re := by simp [hz]
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.1]
  rw [hu, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg, neg_div, neg_neg]

end QSeries.Modular
