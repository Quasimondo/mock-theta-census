module

public import MockTheta.K156Cor30
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v151 Lemma P135 (iv), the rest: `𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}`, `𝒳_{0,ρ} = 0`, the orders of the
coefficients; Lemma P135 whole
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- `U_{r−1}(z) = Σ_{i<r} z^{r−1−2i} = (z^r − z^{−r})/(z − z⁻¹)`. -/
noncomputable def km_Ur (r : ℕ) : ZR K := ∑ i ∈ range r, z ((r : ℤ) - 1 - 2 * i)

lemma km_Ur_succ (r : ℕ) : (km_Ur (r + 1) : ZR K) = z 1 * km_Ur r + z (-(r : ℤ)) := by
  rw [km_Ur, km_Ur, sum_range_succ, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← z_add]; congr 1; push_cast; ring
  · congr 1; push_cast; ring

lemma km_Ur_mul (r : ℕ) : (km_Ur r : ZR K) * (z (-1) - z 1) = z (-(r : ℤ)) - z r := by
  induction r with
  | zero => simp [km_Ur, z_zero]
  | succ r ih =>
    rw [km_Ur_succ, add_mul, mul_assoc, ih, mul_sub, mul_sub, ← z_add, ← z_add, ← z_add,
      ← z_add]
    push_cast
    ring_nf

/-- `𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}` for `r ≥ 0` (`U_{−1} = 0`). -/
lemma km_Xk_U (h2 : (2 : K) ≠ 0) (k : ℕ) (r : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (km_Xk k r ρ : ZR K) = km_Ur r * km_Xk k 1 ρ := by
  refine mul_left_cancel₀ (km_Θ_ne_zero (K := K) h2) ?_
  rw [km_Θ_Xk h2 k r ρ hρ1 hρ, mul_left_comm, km_Θ_Xk h2 k 1 ρ hρ1 hρ, G, G, ← mul_assoc,
    km_Ur_mul]

/-- The coefficient of `z^d` in `𝒳_{r,ρ}` has `ord_s ≥ |d| − |r| − 5k − 2`. -/
lemma km_dvd_co_Xk (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) (d : ℤ) :
    (X : K⟦X⟧) ^ (|d| - |r| - 5 * k - 2).toNat ∣ km_co (km_Xk k r ρ : ZR K) d := by
  have h := hasSum_CT (((km_hasSum_Xk (K := K) k r ρ hρ)).mul_right (z (-d)))
  rw [← km_co] at h
  refine km_dvd_of_hasSum h fun κ ↦ ?_
  rw [mul_assoc, CT_ι_mul, CT_H_z]
  by_cases hd : (κ : ℤ) < |d|
  · rw [gb_out κ d hd, mul_zero]; exact dvd_zero _
  · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((pow_dvd_pow _ ?_).trans
      (lemmaP135_iv k κ r ρ hρ)) _) _
    omega

/-- **Lemma P135 (iv)** (v151), whole: `ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2`; `𝒳_{r,ρ}`
converges coefficient by coefficient, the coefficient of `z^d` has order
`≥ (|d| − |r| − 5k − 2)/2`; `Θ·𝒳_{r,ρ} = G_{r,ρ}`; `𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}` for `r ≥ 1`
and `𝒳_{0,ρ} = 0`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `1 ≤ ρ ≤ k`; orders
in `s` (twice those in `Q`), as divisibility by `s^{toNat …}`; the bound and the convergence for
every integer `r`, the relations with `U_{r−1} = Σ_{i<r} z^{r−1−2i}` (`km_Ur`) for `r ≥ 0`.

[formalises: v151 Lemma P135 (iv)] -/
theorem lemmaP135_iv_whole (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ (κ : ℕ) (r : ℤ), (X : K⟦X⟧) ^ ((κ : ℤ) - |r| - 5 * k - 2).toNat ∣ Y k κ r ρ) ∧
    (∀ r : ℤ, Summable (fun κ : ℕ ↦ ι (Y k κ r ρ * Pinv κ) * H κ : ℕ → ZR K)) ∧
    (∀ r d : ℤ, (X : K⟦X⟧) ^ (|d| - |r| - 5 * k - 2).toNat ∣ km_co (km_Xk k r ρ : ZR K) d) ∧
    (∀ r : ℤ, Θ * km_Xk (K := K) k r ρ = G k r ρ) ∧
    (∀ r : ℕ, 1 ≤ r → (km_Xk k r ρ : ZR K) = km_Ur r * km_Xk k 1 ρ) ∧
    (km_Xk k 0 ρ : ZR K) = 0 := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  refine ⟨fun κ r ↦ lemmaP135_iv k κ r ρ hρa, fun r ↦ km_summable_Xk k r ρ hρa,
    fun r d ↦ km_dvd_co_Xk k r ρ hρa d, fun r ↦ km_Θ_Xk h2 k r ρ hρ1 hρ,
    fun r _ ↦ km_Xk_U h2 k r ρ hρ1 hρ, ?_⟩
  have := km_Xk_U (K := K) h2 k 0 ρ hρ1 hρ
  simpa [km_Ur] using this

/-- **Lemma P135** (v151), all four parts: (i) the finitized character at `1/Q` times
`Q^{(κ²−(ρ−r)²)/4}` is the polynomial `Y_κ(r, ρ)`; (ii) the moments `μ_{N,κ}`; (iii) the
coefficients of `G_{r,ρ}` as sums of `Y_κ(r, ρ)μ_{N,κ}/(Q)_κ`; (iv) as in
`lemmaP135_iv_whole`.

Scope: as in `lemmaP135_i`, `lemmaP135_ii`, `lemmaP135_iii` and `lemmaP135_iv_whole`
(`K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `1 ≤ ρ ≤ k`).

[formalises: v151 Lemma P135] -/
theorem lemmaP135_whole (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ (κ : ℕ) (r : ℤ), ((((κ : ℤ) + ρ - r) % 2 = 0 →
      (Qt : K⸨X⸩) ^ (((κ : ℤ) ^ 2 - (ρ - r) ^ 2) / 4) * Xt k κ r ρ =
        HahnSeries.ofPowerSeries ℤ K (Y k κ r ρ)) ∧
      (((κ : ℤ) + ρ - r) % 2 ≠ 0 → (Xt k κ r ρ : K⸨X⸩) = 0 ∧ (Y k κ r ρ : K⟦X⟧) = 0)) ∧
      ∃ P : Polynomial ℤ, (Y k κ r ρ : K⟦X⟧) = P.eval₂ (Int.castRingHom K⟦X⟧) (X ^ 2)) ∧
    type_of% (lemmaP135_ii (K := K) h2) ∧
    (∀ (r N : ℤ), ∑ κ ∈ range (N.natAbs + 1), Y k κ r ρ * (μ N κ * Pinv κ : K⟦X⟧) =
      CT (G k r ρ * z (-N)) ∧ CT (G (K := K) k r ρ * z (-N)) = CT (G k r ρ * z N)) ∧
    type_of% (lemmaP135_iv_whole (K := K) h2 k ρ hρ1 hρ) :=
  ⟨fun κ r ↦ lemmaP135_i k κ r ρ hρ1 hρ, lemmaP135_ii h2,
    fun r N ↦ lemmaP135_iii h2 k r ρ hρ1 hρ N, lemmaP135_iv_whole h2 k ρ hρ1 hρ⟩

end MockTheta.KM
