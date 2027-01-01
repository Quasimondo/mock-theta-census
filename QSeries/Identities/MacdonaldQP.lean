module

public import QSeries.Identities.MacdonaldRing
import Mathlib.Tactic

/-!
# Quasi-periodicity, on the coefficients

For `F ∈ MS n K` and a variable `xᵢ`, the functional equation
`F(…, p xᵢ, …) = c · x^μ · xᵢ^{−N} · F(x)` (`c` a Laurent series in `p`, `μᵢ = 0`) is written on
the coefficients `a_l = ac l F` as `p^{lᵢ} a_l = c · a_{l + N eᵢ − μ}`, an identity in `K⸨p⸩`
(`IsQP i N μ c F`). It is preserved by sums, by products (`IsQP.mul`: the multipliers multiply),
and by power series in `p`; monomials are quasi-periodic.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology LaurentSeries

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Power series as Laurent series. -/
noncomputable abbrev ofP : K⟦X⟧ →+* K⸨X⸩ := HahnSeries.ofPowerSeries ℤ K

/-- `p^k`, `k ∈ ℤ`, in `K⸨p⸩`. -/
noncomputable def pz (k : ℤ) : K⸨X⸩ := HahnSeries.single k 1

lemma pz_add (a b : ℤ) : (pz (a + b) : K⸨X⸩) = pz a * pz b := by
  rw [pz, pz, pz, HahnSeries.single_mul_single, one_mul]

lemma pz_zero : (pz 0 : K⸨X⸩) = 1 := HahnSeries.single_zero_one

lemma ofP_X_pow (k : ℕ) : ofP (X ^ k : K⟦X⟧) = pz k := HahnSeries.ofPowerSeries_X_pow k

/-- The quasi-periodicity of `F` in the variable `xᵢ`. -/
def IsQP (i : Fin n) (N : ℤ) (μ : Fin n → ℤ) (c : K⸨X⸩) (F : MS n K) : Prop :=
  ∀ l, pz (l i) * ofP (ac l F) = c * ofP (ac (l + N • Pi.single i 1 - μ) F)

theorem IsQP.add {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩} {F G : MS n K}
    (hF : IsQP i N μ c F) (hG : IsQP i N μ c G) : IsQP i N μ c (F + G) := by
  intro l
  rw [map_add, map_add, map_add, map_add, mul_add, mul_add, hF l, hG l]

theorem IsQP.neg {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩} {F : MS n K}
    (hF : IsQP i N μ c F) : IsQP i N μ c (-F) := by
  intro l
  rw [map_neg, map_neg, map_neg, map_neg, mul_neg, mul_neg, hF l]

theorem IsQP.sc_mul {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩} {F : MS n K}
    (hF : IsQP i N μ c F) (u : K⟦X⟧) : IsQP i N μ c (sc u * F) := by
  intro l
  rw [ac_sc_mul, ac_sc_mul, map_mul, map_mul, mul_left_comm, hF l]
  ring

theorem isQP_xm (i : Fin n) (m : Fin n → ℤ) : IsQP i 0 0 (pz (m i)) (xm m : MS n K) := by
  intro l
  simp only [zero_smul, add_zero, sub_zero, ac_xm]
  split_ifs with h
  · rw [h]
  · rw [map_zero, mul_zero, mul_zero]

/-- A Laurent series is `p^e` times a power series. -/
lemma exists_pz_mul (c : K⸨X⸩) : ∃ e u, c = pz e * ofP u :=
  ⟨HahnSeries.order c, LaurentSeries.powerSeriesPart c, by
    rw [pz]; exact (LaurentSeries.single_order_mul_powerSeriesPart c).symm⟩

lemma ofP_X_pow_mul_eq {a b : K⟦X⟧} {s t : ℤ} {E : ℤ} (hs : 0 ≤ s + t) (hE : 0 ≤ s + E)
    (h : pz t * ofP a = pz E * ofP b) :
    X ^ (s + t).toNat * a = X ^ (s + E).toNat * b := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul, map_mul, ofP_X_pow, ofP_X_pow, Int.toNat_of_nonneg hs, Int.toNat_of_nonneg hE,
    pz_add, pz_add, mul_assoc, h, mul_assoc]

theorem IsQP.mul {i : Fin n} {N N' : ℤ} {μ μ' : Fin n → ℤ} {c c' : K⸨X⸩} {F G : MS n K}
    (hF : IsQP i N μ c F) (hG : IsQP i N' μ' c' G) :
    IsQP i (N + N') (μ + μ') (c * c') (F * G) := by
  intro l
  set δ : Fin n → ℤ := N • Pi.single i 1 - μ
  set δ' : Fin n → ℤ := N' • Pi.single i 1 - μ'
  have hl : l + (N + N') • Pi.single i 1 - (μ + μ') = l + δ + δ' := by
    simp only [δ, δ', add_smul]; abel
  rw [hl]
  obtain ⟨E, U, hEU⟩ := exists_pz_mul (c * c')
  rw [hEU]
  set s : ℤ := |l i| + |E|
  have hs : 0 ≤ s + l i := by have := neg_abs_le (l i); have := abs_nonneg E; linarith
  have hE : 0 ≤ s + E := by have := neg_abs_le E; have := abs_nonneg (l i); linarith
  -- termwise
  have ht : ∀ a, X ^ (s + l i).toNat * (ac a F * ac (l - a) G) =
      X ^ (s + E).toNat * (U * (ac (a + δ) F * ac (l + δ + δ' - (a + δ)) G)) := by
    intro a
    refine ofP_X_pow_mul_eq hs hE ?_
    have h1 : pz (a i) * ofP (ac a F) = c * ofP (ac (a + δ) F) := by
      rw [hF a]; simp only [δ, add_sub_assoc]
    have h2 := hG (l - a)
    have e1 : l - a + N' • Pi.single i 1 - μ' = l + δ + δ' - (a + δ) := by
      simp only [δ, δ']; abel
    rw [e1] at h2
    have e2 : l i = a i + (l - a) i := by simp
    rw [map_mul ofP, map_mul ofP, map_mul ofP, e2, pz_add]
    linear_combination (pz ((l - a) i) * ofP (ac (l - a) G)) * h1 +
      (c * ofP (ac (a + δ) F)) * h2 +
      (ofP (ac (a + δ) F) * ofP (ac (l + δ + δ' - (a + δ)) G)) * hEU
  have hL := (hasSum_ac_mul F G l).mul_left (X ^ (s + l i).toNat)
  have hR := ((Equiv.addRight δ).hasSum_iff.2 ((hasSum_ac_mul F G (l + δ + δ')).mul_left
    (X ^ (s + E).toNat * U)))
  have heq := hL.unique (by
    convert hR using 1
    funext a
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [ht a]; ring)
  have := congrArg ofP heq
  rw [map_mul ofP, map_mul ofP, map_mul ofP, ofP_X_pow, ofP_X_pow, Int.toNat_of_nonneg hs,
    Int.toNat_of_nonneg hE] at this
  have hinv : (pz (-s) : K⸨X⸩) * pz s = 1 := by rw [← pz_add, neg_add_cancel, pz_zero]
  clear_value s
  calc pz (l i) * ofP (ac l (F * G))
      = pz (-s) * (pz (s + l i) * ofP (ac l (F * G))) := by
        rw [pz_add s, ← mul_assoc, ← mul_assoc, hinv, one_mul]
    _ = pz (-s) * (pz (s + E) * ofP U * ofP (ac (l + δ + δ') (F * G))) := by rw [this]
    _ = _ := by
        rw [pz_add s E]
        linear_combination (pz E * ofP U * ofP (ac (l + δ + δ') (F * G))) * hinv

theorem IsQP.congr {i : Fin n} {N N' : ℤ} {μ μ' : Fin n → ℤ} {c c' : K⸨X⸩} {F : MS n K}
    (hF : IsQP i N μ c F) (hN : N = N') (hμ : μ = μ') (hc : c = c') : IsQP i N' μ' c' F := by
  subst hN hμ hc; exact hF

theorem isQP_zero (i : Fin n) (N : ℤ) (μ : Fin n → ℤ) (c : K⸨X⸩) : IsQP i N μ c (0 : MS n K) := by
  intro l; simp

theorem IsQP.sub {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩} {F G : MS n K}
    (hF : IsQP i N μ c F) (hG : IsQP i N μ c G) : IsQP i N μ c (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

theorem IsQP.zsmul {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩} {F : MS n K}
    (hF : IsQP i N μ c F) (z : ℤ) : IsQP i N μ c (z • F) := by
  intro l
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, mul_smul_comm, mul_smul_comm, hF l]

theorem IsQP.sum {ι : Type*} {s : Finset ι} {i : Fin n} {N : ℤ} {μ : Fin n → ℤ} {c : K⸨X⸩}
    {F : ι → MS n K} (hF : ∀ k ∈ s, IsQP i N μ c (F k)) : IsQP i N μ c (∑ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQP_zero i N μ c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

theorem IsQP.one (i : Fin n) : IsQP i 0 0 1 (1 : MS n K) := by
  have := isQP_xm (K := K) i 0
  rwa [xm_zero, Pi.zero_apply, pz_zero] at this

theorem IsQP.prod {ι : Type*} {s : Finset ι} {i : Fin n} {N : ι → ℤ} {μ : ι → Fin n → ℤ}
    {c : ι → K⸨X⸩} {F : ι → MS n K} (hF : ∀ k ∈ s, IsQP i (N k) (μ k) (c k) (F k)) :
    IsQP i (∑ k ∈ s, N k) (∑ k ∈ s, μ k) (∏ k ∈ s, c k) (∏ k ∈ s, F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsQP.one (K := K) i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

end QSeries.Macdonald
