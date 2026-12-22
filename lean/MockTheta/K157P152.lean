module

public import MockTheta.K156Cor30
public import MockTheta.K158P153
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v157 Lemma P152: the kernel coefficients as double sums over `(Q)∞³`

`(Q)∞³·ξ_d = Σ_i N_{d+2i}·r_{−i}`, from `Θ″·𝒳_{1,ρ} = N` and `Θ″·R = (Q)∞³` (Lemma P153 of
v158), by summing the double family `T_c·ξ_{d+2i−2c}·r_{−i}` in the two orders. The series
`R = Σ_m r_m z^{2m}` itself is not formed (it is not locally finite).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

lemma km_T_eq_tΘ (c : ℤ) : km_T (K := K) c = km_tΘ c := by
  have h1 := km_tri_two c
  have h2 := km_tri_nonneg c
  have e : (c * (c + 1)).toNat = 2 * km_tri c := by
    generalize c * (c + 1) = a at *; omega
  simp only [km_T, km_tΘ, e]

lemma km_two_abs_le_tri (c : ℤ) : 2 * |c| ≤ c * (c + 1) + 2 := by
  rcases le_or_gt 0 c with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (c - 1)]
  · rw [abs_of_neg h]
    rcases (show c = -1 ∨ c ≤ -2 by omega) with h' | h'
    · subst h'; norm_num
    · nlinarith

lemma km_rr_dvd (i : ℤ) : (X : K⟦X⟧) ^ (-2 * i).toNat ∣ km_rr (-i) := by
  rcases le_or_gt 0 i with h | h
  · rw [show (-2 * i).toNat = 0 by omega, pow_zero]; exact one_dvd _
  · obtain ⟨μ, rfl⟩ : ∃ μ : ℕ, i = -μ := ⟨(-i).toNat, by omega⟩
    rw [neg_neg, km_rr_nat, show (-2 * -(μ : ℤ)).toNat = 2 * μ by omega]
    exact dvd_mul_right _ _

variable {k : ℕ} {ρ : ℤ}

/-- The double family `T_c·ξ_{d+2i−2c}·r_{−i}`. -/
noncomputable def km_F152 (k : ℕ) (ρ d : ℤ) (p : ℤ × ℤ) : K⟦X⟧ :=
  km_T p.2 * km_ξ k ρ (d + 2 * p.1 - 2 * p.2) * km_rr (-p.1)

lemma km_summable_F152 (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    Summable (km_F152 (K := K) k ρ d) := by
  refine km_summable (n := fun p : ℤ × ℤ ↦ (p.2 * (p.2 + 1)).toNat +
    (2 * ((d + 2 * p.1 - 2 * p.2).natAbs : ℤ) - 2 * km_C k).toNat + (-2 * p.1).toNat) ?_
    fun p ↦ ?_
  · refine tendsto_atTop.2 fun B ↦ eventually_cofinite.2 ?_
    refine ((Set.finite_Icc (-((B : ℤ) + |d| + 2 * km_C k + 2))
      ((B : ℤ) + |d| + 2 * km_C k + 2)).prod
      (Set.finite_Icc (-((B : ℤ) + |d| + 2 * km_C k + 2))
        ((B : ℤ) + |d| + 2 * km_C k + 2))).subset fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, not_le] at hp
    obtain ⟨i, c⟩ := p
    have h1 := km_two_abs_le_tri c
    have h3 : 0 ≤ c * (c + 1) := km_tri_nonneg c
    have h4 : ((d + 2 * i - 2 * c).natAbs : ℤ) = |d + 2 * i - 2 * c| := Int.natCast_natAbs _
    simp only at hp ⊢
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
    generalize c * (c + 1) = a at *
    rcases abs_cases (d + 2 * i - 2 * c) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases c with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases d with ⟨e3, _⟩ | ⟨e3, _⟩ <;> omega
  · obtain ⟨i, c⟩ := p
    rw [km_F152, pow_add, pow_add]
    refine mul_dvd_mul (mul_dvd_mul ?_ (km_dvd_ξ' h2 hρ1 hρ _)) (km_rr_dvd i)
    exact Dvd.dvd.mul_left (dvd_refl _) _

/-- **Lemma P152** (v157), first form: `(Q)∞³·ξ_d = Σ_i N_{d+2i}·r_{−i}`. -/
lemma km_P152 (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (d : ℤ) :
    HasSum (fun i : ℤ ↦ km_co (km_Nn k ρ : ZR K) (d + 2 * i) * km_rr (-i))
      (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 * km_ξ k ρ d) := by
  have hs := (km_summable_F152 (K := K) h2 hρ1 hρ d).hasSum
  -- fibres over `i`
  have h1 := hs.prod_fiberwise fun i ↦ by
    have := (km_hasSum_N h2 hρ1 hρ (d + 2 * i)).mul_right (km_rr (-i))
    refine this.congr_fun fun c ↦ ?_
    simp only [km_F152, km_T_eq_tΘ]
  -- fibres over `m = i − c`
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun p ↦ (p.1 - p.2, p.2),
      left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp }
  have hs2 := (e.hasSum_iff.2 hs).prod_fiberwise fun m ↦ by
    have := (lemmaP153_ii (K := K) (-m)).mul_left (km_ξ k ρ (d + 2 * m))
    refine this.congr_fun fun c ↦ ?_
    simp only [Function.comp, e, Equiv.coe_fn_mk, km_F152]
    rw [show d + 2 * (m + c) - 2 * c = d + 2 * m by ring, show -(m + c) = -m - c by ring]
    ring
  have h3 : HasSum (fun m : ℤ ↦ km_ξ k ρ (d + 2 * m) *
      (if -m = 0 then ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 else 0))
      (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 * km_ξ k ρ d) := by
    convert hasSum_ite_eq (0 : ℤ) (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 * km_ξ k ρ d) using 1
    funext m
    by_cases hm : m = 0
    · subst hm; simp [mul_comm]
    · simp [hm]
  rw [hs2.unique h3] at h1
  exact h1

lemma km_summable_ϑr (k : ℕ) (σ : ℤ) (hσ : |σ| ≤ k) (u : ℤ) :
    Summable (fun j : ℤ ↦ (X : K⟦X⟧) ^ (2 * (aE k σ j).toNat) * km_rr (u + (k + 1) * j)) :=
  km_summable (n := fun j ↦ 2 * (aE k σ j).toNat) (by
    have := km_tendsto_quad ((k : ℤ) + 1) (-σ) 0 (by omega)
    refine tendsto_atTop.2 fun B ↦ (tendsto_atTop.1 this B).mono fun j hj ↦ ?_
    have h3 : ((aE k σ j).toNat : ℤ) = (k + 1) * j ^ 2 - σ * j := by
      rw [km_aE_cast k σ j hσ, aE]
    have hB : (B : ℤ) ≤ 2 * ((aE k σ j).toNat : ℤ) := by
      rw [h3]; have := Int.natCast_nonneg B; linarith
    exact_mod_cast hB) fun j ↦ dvd_mul_right _ _

/-- One family of `N` against `r`: `Σ_i [z^{d+2i+1}]ϑ_σ·r_{−i}` as a sum over `j`. -/
lemma km_hasSum_ϑr (k : ℕ) (σ : ℤ) (hσ : |σ| ≤ k) (u : ℤ) :
    HasSum (fun i : ℤ ↦ km_co (ϑ k σ : ZR K) (σ - 1 + 2 * u + 2 * i + 1) * km_rr (-i))
      (∑' j, X ^ (2 * (aE k σ j).toNat) * km_rr (u + (k + 1) * j)) := by
  have hinj : Function.Injective (fun j : ℤ ↦ -u - (k + 1) * j) := by
    intro a b h; simp only at h; nlinarith
  have hsum := km_summable_ϑr (K := K) k σ hσ u
  rw [← hinj.hasSum_iff]
  · refine hsum.hasSum.congr_fun fun j ↦ ?_
    simp only [Function.comp]
    rw [show σ - 1 + 2 * u + 2 * (-u - (k + 1) * j) + 1 = σ - 2 * (k + 1) * j by ring,
      km_co_ϑ_at k σ hσ, show -(-u - ((k : ℤ) + 1) * j) = u + (k + 1) * j by ring]
  · intro i hi
    rw [km_co_ϑ_off k σ hσ (e := σ - 1 + 2 * u + 2 * i + 1) fun j h ↦ hi ⟨j, by
      have : 2 * ((k : ℤ) + 1) * j = 2 * (((k : ℤ) + 1) * j) := by ring
      simp only; omega⟩, zero_mul]

/-- **Lemma P152** (v157): for `d = ρ − 1 + 2u` (every `d ≡ ρ − 1 mod 2`),
`(Q)∞³·ξ_d = Σ_i N_{d+2i}·r_{−i} = Σ_j (Q^{aE(ρ,j)}·r_{u+(k+1)j} − Q^{aE(−ρ,j)}·r_{u+ρ+(k+1)j})`
with `aE(ρ, j) = (k+1)j² − ρj`.

Scope: in `K⟦s⟧`, `K` a field with `2 ≠ 0`, `Q = s²`, `k ≥ 1`, `1 ≤ ρ ≤ k`; `ξ_d` is
`km_ξ k ρ d`, `N_e` the coefficient of `N = z⁻¹(ϑ_ρ − ϑ_{−ρ})`, `r_m` is `km_rr m` of v158
(`r_{−μ} = h(μ)` for `μ ≥ 0`, `r_m = Q^m h(m)` for `m ≥ 1`), so the addendum's `h(x)` is
`r_{−x}`; the second family is indexed by `−j` (the addendum's `j`), and
`aE(−ρ, j) = (k+1)j² + ρj`. The proof sums the family `T_c ξ_{d+2i−2c} r_{−i}` in two orders,
with `Θ″·𝒳 = N` and Lemma P153 (ii) of v158; the series `R` is not formed.

[formalises: v157 Lemma P152] -/
theorem lemmaP152 (h2 : (2 : K) ≠ 0) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ k) (u : ℤ) :
    HasSum (fun i : ℤ ↦ km_co (km_Nn k ρ : ZR K) (ρ - 1 + 2 * u + 2 * i) * km_rr (-i))
      (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 * km_ξ k ρ (ρ - 1 + 2 * u)) ∧
    HasSum (fun j : ℤ ↦ (X : K⟦X⟧) ^ (2 * (aE k ρ j).toNat) * km_rr (u + (k + 1) * j) -
        X ^ (2 * (aE k (-ρ) j).toNat) * km_rr (u + ρ + (k + 1) * j))
      (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ ^ 3 * km_ξ k ρ (ρ - 1 + 2 * u)) := by
  have hρa : |ρ| ≤ k := by rw [abs_of_pos (by omega)]; exact hρ
  have h2' : |-ρ| ≤ k := by rwa [abs_neg]
  have h := km_P152 (K := K) h2 hρ1 hρ (ρ - 1 + 2 * u)
  refine ⟨h, ?_⟩
  have hA := km_hasSum_ϑr (K := K) k ρ hρa u
  have hB := km_hasSum_ϑr (K := K) k (-ρ) h2' (u + ρ)
  have hAB := hA.sub hB
  have e : (fun i : ℤ ↦ km_co (ϑ k ρ : ZR K) (ρ - 1 + 2 * u + 2 * i + 1) * km_rr (-i) -
      km_co (ϑ k (-ρ) : ZR K) (-ρ - 1 + 2 * (u + ρ) + 2 * i + 1) * km_rr (-i)) =
      fun i ↦ km_co (km_Nn k ρ : ZR K) (ρ - 1 + 2 * u + 2 * i) * km_rr (-i) := by
    funext i
    rw [km_co_Nn, show -ρ - 1 + 2 * (u + ρ) + 2 * i + 1 = ρ - 1 + 2 * u + 2 * i + 1 by ring]
    ring
  rw [e] at hAB
  rw [h.unique hAB]
  exact (km_summable_ϑr (K := K) k ρ hρa u).hasSum.sub
    (km_summable_ϑr (K := K) k (-ρ) h2' (u + ρ)).hasSum

end MockTheta.KM
