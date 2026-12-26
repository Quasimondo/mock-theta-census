module

public import QSeries.Analytic.LatticeGaussBound
import Mathlib.Tactic

/-!
# Exponential sums over `ℤⁿ` with a linear exponent near `t = 0`

`Σ_{ν∈ℤⁿ} e^{−t·Σᵢ|νᵢ|} = ((1 + e^{−t})/(1 − e^{−t}))ⁿ ≤ C·t^{−n}` for `0 < t ≤ T`
(`lattice_exp_bound`). Used for theta-type series whose exponent grows only linearly on the
support, such as indefinite theta series over cones with null boundary vectors.
-/

@[expose] public section

open Real Finset

noncomputable section

namespace QSeries.Analytic

/-- `(1 + e^{−t})/(1 − e^{−t}) ≤ 2(1 + T)/t` for `0 < t ≤ T`. -/
lemma exp_ratio_le {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    (1 + Real.exp (-t)) / (1 - Real.exp (-t)) ≤ 2 * (1 + T) / t := by
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h0 : 0 < Real.exp (-t) := Real.exp_pos _
  have h2 : Real.exp (-t) * (1 + t) ≤ 1 := by
    have := Real.add_one_le_exp t
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ (Real.exp_pos t)]; linarith
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith

/-- **Exponential sums over `ℤⁿ`.** For `T > 0` there is `C ≥ 0` such that for `0 < t ≤ T` the
series `Σ_{ν∈ℤⁿ} e^{−t·Σᵢ|νᵢ|}` converges with sum at most `C·t^{−n}`. -/
theorem lattice_exp_bound (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      Summable (fun ν : Fin n → ℤ ↦ Real.exp (-(t * ∑ i, |(ν i : ℝ)|))) ∧
      ∑' ν : Fin n → ℤ, Real.exp (-(t * ∑ i, |(ν i : ℝ)|)) ≤ C * t ^ (-(n : ℝ)) := by
  refine ⟨(2 * (1 + T)) ^ n, by positivity, fun t ht htT ↦ ?_⟩
  set r := Real.exp (-t)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hs := hasSum_int_pow_natAbs hr0 hr1
  have hp := hasSum_pi_prod (g := fun m : ℤ ↦ r ^ m.natAbs) (fun _ ↦ by positivity)
    hs.summable n
  have he : ∀ ν : Fin n → ℤ, Real.exp (-(t * ∑ i, |(ν i : ℝ)|)) = ∏ i, r ^ (ν i).natAbs := by
    intro ν
    rw [show -(t * ∑ i, |(ν i : ℝ)|) = ∑ i, (-t) * ((ν i).natAbs : ℝ) by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_natAbs, Int.cast_abs]; ring, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Real.exp_nat_mul]
  have hp2 : HasSum (fun ν : Fin n → ℤ ↦ Real.exp (-(t * ∑ i, |(ν i : ℝ)|)))
      (((1 + r) / (1 - r)) ^ n) := by
    rw [hs.tsum_eq] at hp
    exact hp.congr_fun fun ν ↦ he ν
  refine ⟨hp2.summable, ?_⟩
  rw [hp2.tsum_eq]
  have hq : 0 ≤ (1 + r) / (1 - r) := div_nonneg (by linarith) (by linarith)
  have hb := exp_ratio_le ht htT
  calc ((1 + r) / (1 - r)) ^ n ≤ (2 * (1 + T) / t) ^ n := pow_le_pow_left₀ hq hb n
    _ = (2 * (1 + T)) ^ n * t ^ (-(n : ℝ)) := by
      rw [div_pow, Real.rpow_neg ht.le, Real.rpow_natCast, div_eq_mul_inv]

end QSeries.Analytic

end
