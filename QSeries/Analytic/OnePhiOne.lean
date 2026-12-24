module

public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Identities.QGauss
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The `q`-Gauss sum in the limit `b → ∞` (`₁φ₁`) over a complete normed field

For `0 < ‖q‖ < 1` and `A`, `B` with `ABqⁱ ≠ 1` for all `i ≥ 0`:

  `Σ_{i≥0} (A; q)_i (−1)ⁱ q^{i(i−1)/2} Bⁱ / ((q; q)_i (AB; q)_i) = (B; q)_∞ / (AB; q)_∞`

(`hasSum_onePhiOne`; the `₁φ₁` sum of Gasper–Rahman, Appendix II). The formal version in `K⸨X⸩` is
`QSeries.Identities.hasSum_qGauss_limit`; the proof is the same: multiply by `(AB; q)_∞`, expand
`(ABqⁱ; q)_∞` by Euler, and collect along `i + k = N` with
`Σ_{i≤N} [N; i]_q (A; q)_i A^{N−i} = 1`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset QSeries.Identities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

/-- The double family of the proof of `hasSum_onePhiOne`. -/
noncomputable def onePhiOneT (q A B : 𝕜) (x : ℕ × ℕ) : 𝕜 :=
  qPochhammer A q x.1 * (eulerCoeff q x.1 * B ^ x.1) *
    (eulerCoeff q x.2 * (A * B * q ^ x.1) ^ x.2)

omit [CompleteSpace 𝕜] in
/-- The double family is absolutely summable. -/
theorem summable_norm_onePhiOneT (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (A B : 𝕜) :
    Summable fun x ↦ ‖onePhiOneT q A B x‖ := by
  have hρ := norm_pos_iff.mpr hq0
  have hc := qPochhammerInf_norm_pos hq
  have h1 := ((summable_pow_choose_two_mul_pow hρ hq ‖B‖).div_const
    (qPochhammerInf ‖q‖ ‖q‖)).mul_left (Real.exp (‖A‖ / (1 - ‖q‖)))
  have h2 := (summable_pow_choose_two_mul_pow hρ hq ‖A * B‖).div_const (qPochhammerInf ‖q‖ ‖q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) fun _ ↦ by positivity)
  rw [onePhiOneT, norm_mul, norm_mul]
  have hx : ‖A * B * q ^ x.1‖ ≤ ‖A * B‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)
  exact mul_le_mul (mul_le_mul (norm_qPochhammer_le A hq x.1)
      (norm_eulerCoeff_mul_le hq le_rfl x.1) (norm_nonneg _) (by positivity))
    (norm_eulerCoeff_mul_le hq hx x.2) (norm_nonneg _) (by positivity)

omit [CompleteSpace 𝕜] in
/-- The sum of the double family over `i + k = N` is the Euler term `N` of `(B; q)_∞`. -/
theorem sum_onePhiOneT_antidiag (hq : ‖q‖ < 1) (A B : 𝕜) (N : ℕ) :
    ∑ x ∈ antidiagonal N, onePhiOneT q A B x = eulerCoeff q N * B ^ N := by
  have hP := qPochhammer_self_ne_zero hq
  have key : ∀ x ∈ antidiagonal N, onePhiOneT q A B x =
      eulerCoeff q N * B ^ N * (qChoose q N x.1 * qPochhammer A q x.1 * A ^ (N - x.1)) := by
    rintro ⟨i, k⟩ hx
    obtain rfl : i + k = N := mem_antidiagonal.mp hx
    have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (Nat.le_add_right i k)
    rw [Nat.add_sub_cancel_left] at h ⊢
    have := hP i
    have := hP k
    have hik := hP (i + k)
    have hc : qChoose q (i + k) i ≠ 0 := fun h0 ↦ hik (by rw [← h, h0, zero_mul, zero_mul])
    simp only [onePhiOneT, eulerCoeff]
    rw [add_choose_two', ← h]
    field_simp
    ring
  rw [sum_congr rfl key, ← mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i _ ↦ qChoose q N i * qPochhammer A q i * A ^ (N - i)) N,
    sum_qChoose_qPochhammer_mul_pow, mul_one]

/-- **The `q`-Gauss sum in the limit `b → ∞`** over a complete normed field:
`Σ_{i≥0} (A; q)_i (−1)ⁱ q^{i(i−1)/2} Bⁱ / ((q; q)_i (AB; q)_i) = (B; q)_∞ / (AB; q)_∞`. -/
theorem hasSum_onePhiOne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {A B : 𝕜}
    (hAB : ∀ i : ℕ, A * B * q ^ i ≠ 1) :
    HasSum (fun i : ℕ ↦ qPochhammer A q i * eulerCoeff q i * B ^ i / qPochhammer (A * B) q i)
      (qPochhammerInf B q / qPochhammerInf (A * B) q) := by
  have hne := qPochhammerInf_ne_zero (A * B) hq hAB
  have hS := (summable_norm_onePhiOneT hq0 hq A B).of_norm.hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have h1 : (∑' x, onePhiOneT q A B x) = qPochhammerInf B q := by
    refine hsig.unique ?_
    convert hasSum_qPochhammerInf_euler hq0 hq B using 1
    funext m
    rw [← sum_onePhiOneT_antidiag hq A B m]
    exact Finset.sum_coe_sort _ _
  have hr := hS.prod_fiberwise fun i ↦
    (hasSum_qPochhammerInf_euler hq0 hq (A * B * q ^ i)).mul_left
      (qPochhammer A q i * (eulerCoeff q i * B ^ i))
  rw [h1] at hr
  convert hr.div_const (qPochhammerInf (A * B) q) using 1
  funext i
  have e := qPochhammerInf_eq_qPochhammer_mul (A * B) hq i
  have hi : qPochhammer (A * B) q i ≠ 0 := fun h ↦ hne (by rw [e, h, zero_mul])
  have hi' : qPochhammerInf (A * B * q ^ i) q ≠ 0 := fun h ↦ hne (by rw [e, h, mul_zero])
  rw [e]
  field_simp

end QSeries.Analytic
