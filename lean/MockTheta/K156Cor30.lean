module

public import MockTheta.K156T150
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156 Corollary 30: the theta decomposition of the first row of the kernel
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- Corollary 30 (a): `ξ_{d₀+2(k−1)n} = Q^{(k−1)n²+d₀n}·ξ_{d₀}`. -/
lemma km_cor30_a (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d₀ n : ℤ) :
    km_Lp (km_ξ k ρ (d₀ + 2 * ((k : ℤ) - 1) * n)) =
      ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) * n ^ 2 + d₀ * n) * km_Lp (km_ξ k ρ d₀) := by
  have hrel := (theorem150 (K := K) h2 k ρ hρ1 hρ).1
  have hQ : ((sL : K⸨X⸩) ^ 2) ≠ 0 := pow_ne_zero 2 km_sL_ne
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := hrel (d₀ + 2 * ((k : ℤ) - 1) * n)
    rw [show d₀ + 2 * ((k : ℤ) - 1) * n + 2 * ((k : ℤ) - 1) =
      d₀ + 2 * ((k : ℤ) - 1) * (n + 1) by ring, ih, ← mul_assoc, ← zpow_add₀ hQ] at h
    rw [h]; congr 2; ring
  | pred n ih =>
    have h := hrel (d₀ + 2 * ((k : ℤ) - 1) * (-n - 1))
    rw [show d₀ + 2 * ((k : ℤ) - 1) * (-n - 1) + 2 * ((k : ℤ) - 1) =
      d₀ + 2 * ((k : ℤ) - 1) * (-n) by ring, ih] at h
    refine mul_left_cancel₀ (zpow_ne_zero (d₀ + 2 * ((k : ℤ) - 1) * (-n - 1) + k - 1) hQ) ?_
    rw [← h, ← mul_assoc, ← zpow_add₀ hQ]
    congr 2; ring

/-- Corollary 30 (b): `ξ_{2(k−1)−d₀} = Q^{k−1−d₀}·ξ_{d₀}`. -/
lemma km_cor30_b (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d₀ : ℤ) :
    km_Lp (km_ξ k ρ (2 * ((k : ℤ) - 1) - d₀)) =
      ((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) - 1 - d₀) * km_Lp (km_ξ k ρ d₀) := by
  have h := (theorem150 (K := K) h2 k ρ hρ1 hρ).1 (-d₀)
  rw [(theorem150 (K := K) h2 k ρ hρ1 hρ).2.1 d₀, show -d₀ + 2 * ((k : ℤ) - 1) =
    2 * ((k : ℤ) - 1) - d₀ by ring] at h
  rw [h]; congr 2; ring

/-- Corollary 30 (c), as valuations: `v(ξ_{d₀+2(k−1)n}) = v(ξ_{d₀})·s^{2((k−1)n²+d₀n)}`, i.e.
`ord ξ_{d₀+2(k−1)n} = ord ξ_{d₀} + ((d₀+2(k−1)n)² − d₀²)/(4(k−1))` (orders in `Q`). -/
lemma km_cor30_c (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d₀ n : ℤ) :
    Valued.v (km_Lp (km_ξ (K := K) k ρ (d₀ + 2 * ((k : ℤ) - 1) * n))) =
      WithZero.exp (-(2 * (((k : ℤ) - 1) * n ^ 2 + d₀ * n))) *
        Valued.v (km_Lp (km_ξ (K := K) k ρ d₀)) := by
  rw [km_cor30_a h2 hρ1 hρ, map_mul, ← zpow_natCast, ← zpow_mul, km_v_sL_zpow]
  push_cast; ring_nf

/-! ## `k = 1`: `N = Θ″` and `𝒳_{1,1} = 1` -/

lemma km_hasSum_even_odd {f : ℤ → ZR K} {a b : ZR K} (ha : HasSum (fun j ↦ f (-2 * j)) a)
    (hb : HasSum (fun j ↦ f (-2 * j - 1)) b) : HasSum f (a + b) := by
  classical
  have hi1 : Function.Injective (fun j : ℤ ↦ -2 * j) := fun x y h ↦ by simp only at h; omega
  have hi2 : Function.Injective (fun j : ℤ ↦ -2 * j - 1) := fun x y h ↦ by simp only at h; omega
  have h1 : HasSum (fun c ↦ if Even c then f c else 0) a := by
    rw [← hi1.hasSum_iff]
    · refine ha.congr_fun fun j ↦ ?_
      have he : Even (-2 * j) := ⟨-j, by ring⟩
      simp only [Function.comp, he, ↓reduceIte]
    · intro c hc
      have he : ¬ Even c := by rintro ⟨r, hr⟩; exact hc ⟨-r, by simp only; omega⟩
      simp only [he, ↓reduceIte]
  have h2 : HasSum (fun c ↦ if Even c then 0 else f c) b := by
    rw [← hi2.hasSum_iff]
    · refine hb.congr_fun fun j ↦ ?_
      have he : ¬ Even (-2 * j - 1) := by rintro ⟨r, hr⟩; omega
      simp only [Function.comp, he, ↓reduceIte]
    · intro c hc
      have he : Even c := by
        by_contra h
        obtain ⟨r, hr⟩ := Int.not_even_iff_odd.1 h
        exact hc ⟨-r - 1, by simp only; omega⟩
      simp only [he, ↓reduceIte]
  refine (h1.add h2).congr_fun fun c ↦ ?_
  split_ifs <;> simp

lemma km_N_one : (km_Nn 1 1 : ZR K) = Θ₀ := by
  have h1 := ((hasSum_ϑ (K := K) 1 1 (by simp)).mul_left (z (-1)))
  have h2 := ((hasSum_ϑ (K := K) 1 (-1) (by simp)).mul_left (z (-1))).neg
  have h := km_hasSum_even_odd (f := fun c ↦ ι (km_tΘ c) * z (2 * c)) (h1.congr_fun fun j ↦ ?_)
    (h2.congr_fun fun j ↦ ?_)
  · rw [km_Nn, mul_sub, sub_eq_add_neg]
    exact h.unique km_hasSum_Θ₀'
  · have e : km_tri (-2 * j) = (aE 1 1 j).toNat := by
      have h1 := km_tri_two (-2 * j)
      have h2 := km_aE_cast 1 1 j (by simp)
      have h3 : 2 * (km_tri (-2 * j) : ℤ) = 2 * ((aE 1 1 j).toNat : ℤ) := by
        rw [h1, h2, aE]; push_cast; ring
      omega
    simp only [km_tΘ, e, Int.negOnePow_even _ (⟨-j, by ring⟩ : Even (-2 * j)), Units.val_one,
      Int.cast_one, one_mul]
    rw [mul_left_comm (z (-1) : ZR K), ← z_add]
    congr 2; push_cast; ring
  · have e : km_tri (-2 * j - 1) = (aE 1 (-1) j).toNat := by
      have h1 := km_tri_two (-2 * j - 1)
      have h2 := km_aE_cast 1 (-1) j (by simp)
      have h3 : 2 * (km_tri (-2 * j - 1) : ℤ) = 2 * ((aE 1 (-1) j).toNat : ℤ) := by
        rw [h1, h2, aE]; push_cast; ring
      omega
    simp only [km_tΘ, e, Int.negOnePow_odd _ (⟨-j - 1, by ring⟩ : Odd (-2 * j - 1)),
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, map_neg]
    rw [mul_left_comm (z (-1) : ZR K), ← z_add]
    rw [neg_mul]
    congr 3; push_cast; ring

/-- For `k = 1`: `𝒳_{1,1} = 1`. -/
lemma km_X_one (h2 : (2 : K) ≠ 0) : (km_Xk 1 1 1 : ZR K) = 1 := by
  refine mul_left_cancel₀ (km_Θ₀_ne_zero h2) ?_
  rw [km_Θ₀_Xk h2 1 1 le_rfl le_rfl, ← km_Nn, km_N_one, mul_one]

/-- The theta decomposition coefficientwise: with `d₀ = d mod 2(k−1)` and `n = d div 2(k−1)`,
`ξ_d = Q^{(k−1)n²+d₀n}·ξ_{d₀}`. -/
lemma km_cor30_a' (h2 : (2 : K) ≠ 0) {k : ℕ} {ρ : ℤ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    km_Lp (km_ξ k ρ d) = ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) * (d / (2 * ((k : ℤ) - 1))) ^ 2 +
      d % (2 * ((k : ℤ) - 1)) * (d / (2 * ((k : ℤ) - 1)))) *
      km_Lp (km_ξ k ρ (d % (2 * ((k : ℤ) - 1)))) := by
  rw [← km_cor30_a h2 hρ1 hρ]
  congr 2
  rw [mul_comm (2 * ((k : ℤ) - 1)), mul_comm _ (2 * ((k : ℤ) - 1)), Int.emod_add_mul_ediv]

/-- **Corollary 30** (v156), parts (a)–(c) and the case `k = 1`. For `k ≥ 1`, `1 ≤ ρ ≤ k`:
(a) `ξ_{d₀+2(k−1)n} = Q^{(k−1)n²+d₀n}·ξ_{d₀}` for all integers `d₀`, `n`, and the expansion
`𝒳_{1,ρ} = Σ_{d₀=0}^{2k−3} ξ_{d₀}·Σ_n Q^{(k−1)n²+d₀n}z^{d₀+2(k−1)n}` in the form of its
coefficients: `ξ_d = Q^{(k−1)n²+d₀n}·ξ_{d₀}` with `d₀ = d mod 2(k−1)`, `n = d div 2(k−1)`;
(b) `ξ_{2(k−1)−d₀} = Q^{k−1−d₀}·ξ_{d₀}`; (c) the orders, as valuations in `K((s))`:
`v(ξ_{d₀+2(k−1)n}) = s^{2((k−1)n²+d₀n)}·v(ξ_{d₀})`, that is `ord_Q ξ_{d₀+2(k−1)n} =
ord_Q ξ_{d₀} + ((d₀ + 2(k−1)n)² − d₀²)/(4(k−1))` when `ξ_{d₀} ≠ 0`; and for `k = 1`,
`𝒳_{1,1} = 1` (from `N = Θ″`).

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`; `ξ_d = km_ξ k ρ d`, the
relations in `K((s))` (`km_Lp`). The statements hold for `k = 1` as well (with `k − 1 = 0`;
`d mod 0 = d`). The consequence "determined by the `ξ_{d₀}` with `0 ≤ d₀ ≤ k − 1`,
`d₀ ≡ ρ − 1`" in (b) is (b) with Theorem 150 and is not stated separately; part (d) is not
formalised (its second half needs `𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}`).

[formalises: v156 Corollary 30 (a)]
[formalises: v156 Corollary 30 (b)]
[formalises: v156 Corollary 30 (c)] -/
theorem corollary30 (h2 : (2 : K) ≠ 0) (k : ℕ) (ρ : ℤ) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) :
    (∀ d₀ n : ℤ, km_Lp (km_ξ k ρ (d₀ + 2 * ((k : ℤ) - 1) * n)) =
      ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) * n ^ 2 + d₀ * n) * km_Lp (km_ξ k ρ d₀)) ∧
    (∀ d : ℤ, km_Lp (km_ξ k ρ d) = ((sL : K⸨X⸩) ^ 2) ^ (((k : ℤ) - 1) *
      (d / (2 * ((k : ℤ) - 1))) ^ 2 + d % (2 * ((k : ℤ) - 1)) * (d / (2 * ((k : ℤ) - 1)))) *
      km_Lp (km_ξ k ρ (d % (2 * ((k : ℤ) - 1))))) ∧
    (∀ d₀ : ℤ, km_Lp (km_ξ k ρ (2 * ((k : ℤ) - 1) - d₀)) =
      ((sL : K⸨X⸩) ^ 2) ^ ((k : ℤ) - 1 - d₀) * km_Lp (km_ξ k ρ d₀)) ∧
    (∀ d₀ n : ℤ, Valued.v (km_Lp (km_ξ (K := K) k ρ (d₀ + 2 * ((k : ℤ) - 1) * n))) =
      WithZero.exp (-(2 * (((k : ℤ) - 1) * n ^ 2 + d₀ * n))) *
        Valued.v (km_Lp (km_ξ (K := K) k ρ d₀))) ∧
    (km_Xk 1 1 1 : ZR K) = 1 :=
  ⟨km_cor30_a h2 hρ1 hρ, km_cor30_a' h2 hρ1 hρ, km_cor30_b h2 hρ1 hρ, km_cor30_c h2 hρ1 hρ,
    km_X_one h2⟩

end MockTheta.KM
