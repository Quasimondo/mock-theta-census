module

public import MockTheta.N19HeckeBailey
import RogersRamanujan.NumberTheory.QTheory.HypergeometricSeries
import Mathlib.Tactic

/-!
# A terminating `q`-Chu–Vandermonde sum over `ℂ`

`Σ_{j≤M} [M; j]_q (−1)ʲq^{j(j−1)/2} zʲ (b; q)_j (bzqʲ; q)_{M−j} = (z; q)_M` (`n77_g9_cv`): the limit
`a → ∞` of the polynomial `q`-Pfaff–Saalschütz identity
`sum_qChoose_mul_qPochhammer_eq_qPochhammer_mul` with `c = z/a`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N77

/-- **`q`-Chu–Vandermonde**: `Σ_{j≤M} [M; j]_q (−1)ʲq^{j(j−1)/2} zʲ (b)_j (bzqʲ)_{M−j} = (z)_M`. -/
theorem n77_g9_cv (q b z : ℂ) (M : ℕ) :
    ∑ j ∈ range (M + 1), qChoose q M j * ((-1) ^ j * q ^ j.choose 2) * z ^ j * (b; q)_j *
      (b * z * q ^ j; q)_(M - j) = (z; q)_M := by
  set F : ℂ → ℂ := fun s ↦ ∑ j ∈ range (M + 1), qChoose q M j * (∏ i ∈ range j, (s - q ^ i)) *
    z ^ j * (b; q)_j * (z * s; q)_(M - j) * (b * z * q ^ j; q)_(M - j) with hF
  set G : ℂ → ℂ := fun s ↦ (z; q)_M * (b * z * s; q)_M with hG
  have hFc : Continuous F := by simp only [hF, qPochhammer]; fun_prop
  have hGc : Continuous G := by simp only [hG, qPochhammer]; fun_prop
  have hFG : ∀ s : ℂ, s ≠ 0 → F s = G s := fun s hs ↦ by
    have h := sum_qChoose_mul_qPochhammer_eq_qPochhammer_mul s⁻¹ b (z * s) q M
    have e1 : s⁻¹ * (z * s) = z := by field_simp
    have e2 : ∀ j, s⁻¹ * b * (z * s) * q ^ j = b * z * q ^ j := fun j ↦ by field_simp
    have e3 : b * (z * s) = b * z * s := by ring
    simp only [e1, e2, e3] at h
    simp only [hF, hG]
    rw [← h]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← N19.n19_hk_inv_poch_mul_pow hs j, mul_pow]
    ring
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (G 0)) := by
    refine (hGc.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hFG s hs).symm
  have h0 : F 0 = G 0 := tendsto_nhds_unique (hFc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) hlim
  simp only [hF, hG, mul_zero, qPochhammer_zero_fst, mul_one, zero_sub] at h0
  rw [← h0]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [N19.n19_hk_prod_neg_pow]

end MockTheta.N77
