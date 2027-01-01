module

public import MockTheta.K154Uniq
public import MockTheta.LemmaP135iv
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The kernel `𝒳_{r,ρ}` (v151 Lemma P135 (iv), used in v158 Theorem 152)

`𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)·H_κ(z)/(Q)_κ` (`km_Xk`) converges by the bound of Lemma P135 (iv),
`Θ·𝒳_{r,ρ} = G_{r,ρ}`, and for `r = 1`, with `Θ = (1 − z²)·Θ″` (`Θ₀`),
`Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ})`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_summable_Xk (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    Summable (fun κ : ℕ ↦ ι (Y k κ r ρ * Pinv κ) * H κ : ℕ → ZR K) := by
  refine km_summable (n := fun κ : ℕ ↦ ((κ : ℤ) - |r| - 5 * k - 2).toNat) ?_ fun κ ↦ ?_
  · rw [Nat.cofinite_eq_atTop]
    refine tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + r.natAbs + 5 * k + 2, fun κ hκ ↦ ?_⟩
    have : |r| = (r.natAbs : ℤ) := Int.abs_eq_natAbs r
    omega
  · obtain ⟨g, hg⟩ := lemmaP135_iv (K := K) k κ r ρ hρ
    exact ⟨ι (g * Pinv κ) * H κ, by rw [hg, map_mul, map_mul, map_mul, map_pow, ι_X]; ring⟩

/-- `𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)·H_κ(z)/(Q)_κ` (v151). -/
noncomputable def km_Xk (k : ℕ) (r ρ : ℤ) : ZR K := ∑' κ : ℕ, ι (Y k κ r ρ * Pinv κ) * H κ

lemma km_hasSum_Xk (k : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    HasSum (fun κ : ℕ ↦ ι (Y k κ r ρ * Pinv κ) * H κ) (km_Xk (K := K) k r ρ) :=
  (km_summable_Xk k r ρ hρ).hasSum

/-- **Lemma P135 (iv)** (v151), the identity: `𝒳_{r,ρ}` converges and `Θ·𝒳_{r,ρ} = G_{r,ρ}`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, every integer `r`,
`1 ≤ ρ ≤ k`; `𝒳_{r,ρ} = Σ_κ Y_κ(r, ρ)H_κ/(Q)_κ` is `km_Xk` (a sum by the bound, `km_hasSum_Xk`).
From (ii), (iii) by comparing constant terms. The relations `𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}`,
`𝒳_{0,ρ} = 0` are not formalised here.

[formalises: v151 Lemma P135 (iv, Θ·𝒳 = G)] -/
theorem km_Θ_Xk (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Θ * km_Xk (K := K) k r ρ = G k r ρ := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  refine ext_CT fun N ↦ ?_
  rw [← (lemmaP135_iii (K := K) h2 k r ρ hρ1 hρ N).1]
  have h := hasSum_CT (((km_hasSum_Xk (K := K) k r ρ hρa).mul_left Θ).mul_right (z (-N)))
  have e : ∀ κ : ℕ, CT (Θ * (ι (Y k κ r ρ * Pinv κ) * H κ) * z (-N) : ZR K) =
      Y k κ r ρ * (μ N κ * Pinv κ) := fun κ ↦ by
    rw [show Θ * (ι (Y k κ r ρ * Pinv κ) * H κ) * z (-N) =
      ι (Y k κ r ρ * Pinv κ) * (Θ * (H κ * z (-N))) by ring, CT_ι_mul, ← μ, μ_neg]
    ring
  simp_rw [e] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero (s := range (N.natAbs + 1)) fun κ hκ ↦ ?_)
  rw [μ_small N κ (by simp only [mem_range] at hκ; rw [Int.abs_eq_natAbs]; omega), zero_mul,
    mul_zero]

lemma km_one_sub_z2_ne : (1 - z 2 : ZR K) ≠ 0 := by
  intro h
  have := congrArg (fun f : ZR K ↦ (constantCoeff f).coeff 0) h
  simp [z] at this

lemma km_Θ₀_ne_zero (h2 : (2 : K) ≠ 0) : (Θ₀ : ZR K) ≠ 0 := by
  intro h
  exact km_Θ_ne_zero h2 (by rw [Θ_eq, h, mul_zero])

/-- `Θ″·𝒳_{1,ρ} = z⁻¹·(ϑ_ρ − ϑ_{−ρ})` (`Θ″ = Θ₀`, `Θ = (1 − z²)Θ″`). -/
theorem km_Θ₀_Xk (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    Θ₀ * km_Xk (K := K) k 1 ρ = z (-1) * (ϑ k ρ - ϑ k (-ρ)) := by
  have h := km_Θ_Xk (K := K) h2 k 1 ρ hρ1 hρ
  rw [Θ_eq, G] at h
  refine mul_left_cancel₀ (km_one_sub_z2_ne (K := K)) ?_
  rw [← mul_assoc, h, show (z (-1) - z 1 : ZR K) = z (-1) * (1 - z 2) by
    rw [mul_sub, mul_one, ← z_add]; norm_num]
  ring

end MockTheta.KM
