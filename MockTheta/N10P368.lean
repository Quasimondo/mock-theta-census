module

public import MockTheta.N10Cor138
import Mathlib.Tactic

/-!
# v271 Lemma P368: the numerator of `T_ℓ[s, κ]` and the sums of Berkovich and Paule

For `ν ≥ 1` and `0 ≤ s, b ≤ ν` the summand of `n = (n₁, …, n_ν)` in `F_{s,b}(L, M; q)` of
Berkovich and Paule (arXiv:math/0102073, (3.14)) is

  `q^{N₁²+⋯+N_ν²+N_{s+1}+⋯+N_ν−M·N₁}·Π_{i=1}^{ν} [n_i + m_i; n_i]`, `N_i = n_i + ⋯ + n_ν`,
  `m_i = L − 2(N₁ + ⋯ + N_i) − χ(i > s)(i − s) − χ(i > b)(i − b)`

(`n10_bpTerm`, `n10_bpM`, with `x r = n_{r+1}`). Lemma P368: with `ν = k − 1`,
`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ]` is `Q^{s(s+1)/2−(s+κ−ℓ+1)/2}` times the sum of the summands of
`F_{ν,k−ℓ}(s + κ, κ; 1/Q)` with `m_ν = 0` (`n10_lemmaP368`). The tuple `n₁ ≤ ⋯ ≤ n_{k−1}` of
`T_ℓ` corresponds to `N_j = n_{k−j}`: the increments are read backwards (`n10_rev_term`).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.N10

open MockTheta.ZS MockTheta.RS MockTheta.Paths MockTheta.V152

/-- `m_{j+1} = L − 2(N₁ + ⋯ + N_{j+1}) − χ(j + 1 > s)(j + 1 − s) − χ(j + 1 > b)(j + 1 − b)`. -/
def n10_bpM (ν s b : ℕ) (L : ℤ) (x : ℕ → ℕ) (j : ℕ) : ℤ :=
  L - 2 * ∑ r ∈ range (j + 1), (n10_NN ν x r : ℤ) - max 0 ((j : ℤ) + 1 - s) -
    max 0 ((j : ℤ) + 1 - b)

/-- The summand of `n` (`x r = n_{r+1}`) in `F_{s,b}(L, M; q)` of Berkovich and Paule. -/
noncomputable def n10_bpTerm {F : Type*} [Field F] (q : F) (ν s b : ℕ) (L : ℤ) (M : ℕ)
    (x : ℕ → ℕ) : F :=
  q ^ (∑ j ∈ range ν, n10_NN ν x j ^ 2 + ∑ j ∈ Ico s ν, n10_NN ν x j) *
    q⁻¹ ^ (M * n10_NN ν x 0) *
    ∏ j ∈ range ν, n10_gauss q ((x j : ℤ) + n10_bpM ν s b L x j) (x j)

variable {K : Type*} [Field K]

/-! ## The tuples read backwards -/

lemma n10_rev_sum (ν : ℕ) (e : ℕ → ℕ) (f : ℕ → ℤ) (j : ℕ) (hj : j < ν) :
    ∑ t ∈ range (j + 1), f (nS e (ν - t)) = ∑ i ∈ Ico (ν - 1 - j) ν, f (nS e (i + 1)) := by
  refine sum_nbij' (fun t ↦ ν - 1 - t) (fun i ↦ ν - 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [mem_range] at ht; exact mem_Ico.2 (by omega)
  · intro i hi; rw [mem_Ico] at hi; exact mem_range.2 (by omega)
  · intro t ht; rw [mem_range] at ht; omega
  · intro i hi; rw [mem_Ico] at hi; omega
  · intro t ht
    rw [mem_range] at ht
    rw [show ν - 1 - t + 1 = ν - t by omega]

section rev

variable (ν : ℕ) (e y : ℕ → ℕ) (he : ∀ r < ν, e r = y (ν - 1 - r))

include he

/-- `N_{j+1} = n_{ν−j}`. -/
lemma n10_rev_NN (j : ℕ) (hj : j ≤ ν) : n10_NN ν y j = nS e (ν - j) := by
  rw [n10_NN, nS]
  refine sum_nbij' (fun r ↦ ν - 1 - r) (fun t ↦ ν - 1 - t) ?_ ?_ ?_ ?_ ?_
  · intro r hr; rw [mem_Ico] at hr; exact mem_range.2 (by omega)
  · intro t ht; rw [mem_range] at ht; exact mem_Ico.2 (by omega)
  · intro r hr; rw [mem_Ico] at hr; omega
  · intro t ht; rw [mem_range] at ht; omega
  · intro r hr
    rw [mem_Ico] at hr
    rw [he (ν - 1 - r) (by omega), show ν - 1 - (ν - 1 - r) = r by omega]

/-- `m_{j+1} = c − c_ν + c_{ν−1−j}` for the second index `ν + 1 − ℓ`. -/
lemma n10_rev_bpM (ℓ : ℕ) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ ν + 1) (c : ℤ) (j : ℕ) (hj : j < ν) :
    n10_bpM ν ν (ν + 1 - ℓ) c y j = c - cS ℓ 0 e ν + cS ℓ 0 e (ν - 1 - j) := by
  have h1 : ∑ r ∈ range (j + 1), (n10_NN ν y r : ℤ) =
      ∑ i ∈ Ico (ν - 1 - j) ν, (nS e (i + 1) : ℤ) := by
    rw [← n10_rev_sum ν e (fun n ↦ (n : ℤ)) j hj]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    rw [n10_rev_NN ν e y he r (by omega)]
  have h2 := sum_range_add_sum_Ico (fun i ↦ (nS e (i + 1) : ℤ)) (show ν - 1 - j ≤ ν by omega)
  rw [n10_bpM, n10_cS_eq, n10_cS_eq, h1, ← h2]
  have h3 : ((min ν (ℓ - 1) : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by omega
  have h4 : max (0 : ℤ) ((j : ℤ) + 1 - ν) = 0 := by omega
  have h5 : max (0 : ℤ) ((j : ℤ) + 1 - ((ν + 1 - ℓ : ℕ) : ℤ)) =
      (ℓ : ℤ) - 1 - ((min (ν - 1 - j) (ℓ - 1) : ℕ) : ℤ) := by omega
  rw [h3, h4, h5]
  push_cast
  ring

lemma n10_rev_sq : ∑ j ∈ range ν, n10_NN ν y j ^ 2 = ∑ r ∈ range ν, nS e (r + 1) ^ 2 := by
  rw [← sum_range_reflect (fun r ↦ nS e (r + 1) ^ 2)]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [n10_rev_NN ν e y he j (by omega), show ν - 1 - j + 1 = ν - j by omega]

lemma n10_rev_lin : ∑ j ∈ range ν, n10_NN ν y j = ∑ r ∈ range ν, nS e (r + 1) := by
  rw [← sum_range_reflect (fun r ↦ nS e (r + 1))]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [n10_rev_NN ν e y he j (by omega), show ν - 1 - j + 1 = ν - j by omega]

end rev

/-- **The term of a tuple of `T_ℓ` and the summand of Berkovich and Paule**, for
`e r = y (ν − 1 − r)`: the condition `c_ν = c` is `m_ν = 0`, and then
`Q^{κ·n_ν}·(factors of the tuple) = Q^{−(c−ℓ+1)/2}·(summand of F_{ν,ν+1−ℓ}(c, κ; 1/Q))`. -/
lemma n10_rev_term (ν : ℕ) (e y : ℕ → ℕ) (he : ∀ r < ν + 1, e r = y (ν + 1 - 1 - r))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ ∧ ℓ ≤ ν + 2) (c κ : ℕ) :
    (if cS ℓ 0 e (ν + 1) = c then
      ((sL : K⸨X⸩) ^ 2) ^ (nS e (ν + 1) * κ) * wt (K := K) ℓ 0 e (ν + 1) else 0) =
      sL ^ (-((c : ℤ) - ℓ + 1)) *
        (if n10_bpM (ν + 1) (ν + 1) (ν + 2 - ℓ) c y ν = 0 then
          n10_bpTerm (qi : K⸨X⸩) (ν + 1) (ν + 1) (ν + 2 - ℓ) c κ y else 0) := by
  have hs := sL_ne_zero (K := K)
  have hm : n10_bpM (ν + 1) (ν + 1) (ν + 2 - ℓ) c y ν = c - cS ℓ 0 e (ν + 1) := by
    rw [show ν + 2 - ℓ = ν + 1 + 1 - ℓ by omega,
      n10_rev_bpM (ν + 1) e y he ℓ hℓ c ν (by omega), show ν + 1 - 1 - ν = 0 by omega]
    simp [cS]
  have hiff : n10_bpM (ν + 1) (ν + 1) (ν + 2 - ℓ) c y ν = 0 ↔ cS ℓ 0 e (ν + 1) = c := by
    rw [hm]; constructor <;> intro h <;> omega
  by_cases hc : cS ℓ 0 e (ν + 1) = c
  · rw [ite_eq_left hc, ite_eq_left (hiff.2 hc)]
    have hlin : 2 * ((∑ r ∈ range (ν + 1), nS e (r + 1) : ℕ) : ℤ) = (c : ℤ) - ℓ + 1 := by
      rw [n10_cS_eq, show min (ν + 1) (ℓ - 1) = ℓ - 1 by omega] at hc
      push_cast at hc ⊢
      omega
    have hprod : ∏ j ∈ range (ν + 1), n10_gauss (qi : K⸨X⸩)
        ((y j : ℤ) + n10_bpM (ν + 1) (ν + 1) (ν + 2 - ℓ) c y j) (y j) =
        ∏ r ∈ range (ν + 1), gaussQi (K := K) ((e r : ℤ) + cS ℓ 0 e r) (e r) := by
      rw [← prod_range_reflect (fun r ↦ gaussQi (K := K) ((e r : ℤ) + cS ℓ 0 e r) (e r))]
      refine prod_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [show ν + 2 - ℓ = ν + 1 + 1 - ℓ by omega,
        n10_rev_bpM (ν + 1) e y he ℓ hℓ c j (by omega), hc, sub_self, zero_add,
        he (ν + 1 - 1 - j) (by omega), show ν + 1 - 1 - (ν + 1 - 1 - j) = j by omega]
      rfl
    rw [n10_bpTerm, hprod, n10_rev_sq (ν + 1) e y he, Ico_self, sum_empty, add_zero,
      n10_rev_NN (ν + 1) e y he 0 (by omega), Nat.sub_zero, wt, prod_mul_distrib,
      prod_pow_eq_pow_sum, sum_add_distrib, pow_add, qi_eq, inv_inv]
    simp only [Nat.sub_zero, one_mul]
    have h1 : (((sL : K⸨X⸩) ^ 2)⁻¹) ^ (∑ r ∈ range (ν + 1), nS e (r + 1)) =
        sL ^ (-((c : ℤ) - ℓ + 1)) := by
      rw [← hlin, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
      push_cast
      rfl
    rw [h1, mul_comm (nS e (ν + 1)) κ]
    ring
  · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hiff.1 h)), mul_zero]

/-! ## Lemma P368 -/

/-- `Σ_m Q^{mκ}·Λ_{k−1}(m, c)` as a sum over the tuples with `c_{k−1} = c`. -/
lemma n10_sum_LamT (ℓ K' c κ B : ℕ) (hB : c < B) :
    ∑ m ∈ range B, ((sL : K⸨X⸩) ^ 2) ^ (m * κ) * LamT B ℓ 0 (K' + 1) m c =
      tupS B (K' + 1) (fun e ↦ if cS ℓ 0 e (K' + 1) = c then
        ((sL : K⸨X⸩) ^ 2) ^ (nS e (K' + 1) * κ) * wt (K := K) ℓ 0 e (K' + 1) else 0) := by
  simp only [LamT, ← tupS_mul_left]
  rw [← tupS_sum]
  refine tupS_congr B (K' + 1) fun e ↦ ?_
  by_cases hc : cS ℓ 0 e (K' + 1) = c
  · rw [ite_eq_left hc, sum_eq_single (nS e (K' + 1))]
    · rw [ite_eq_left ⟨rfl, hc⟩]
    · intro m _ hne
      rw [ite_eq_right (fun h ↦ hne h.1.symm), mul_zero]
    · intro hn
      have := n10_cS_ge ℓ e K'
      exact absurd (mem_range.2 (by omega)) hn
  · rw [ite_eq_right hc]
    refine sum_eq_zero fun m _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hc h.2), mul_zero]

/-- **Lemma P368** (v271): for `k ≥ 2`, `1 ≤ ℓ ≤ k`, `s, κ ≥ 0`, `c = s + κ`, `ν = k − 1`,

`(−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}·Σ′`,

where `Σ′` is the sum of the summands of `F_{ν,k−ℓ}(c, κ; q)` of Berkovich and Paule at
`q = 1/Q` with `n_ν ≥ 0` and `m_ν = 0`; both sides are `0` if `c − ℓ + 1` is odd.

Scope: in `K((s))`, `Q = s²`, over any field `K` (`Q^{s(s+1)/2−(c−ℓ+1)/2}` is
`s^{s(s+1)−(c−ℓ+1)}`); `k = K' + 2`, `1 ≤ ℓ ≤ k`, all `s, κ ≥ 0`. `T_ℓ[s, κ]` is
`Tgen ℓ 0 K' (s + κ) κ` as in Observation M29 (a); the summand of `F_{s,b}(L, M; q)` is
`n10_bpTerm` (from the formula of the text, `[n + m; n] = 0` for `m < 0`), and `Σ′` is the sum
over the `n` with all `n_i < B`, for any `B > c` (a summand with `m_ν = 0` has
`N₁ + ⋯ + N_ν = (c − ℓ + 1)/2`, so these are all of them).

[formalises: v271 Lemma P368] -/
theorem n10_lemmaP368 (K' ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ K' + 2) (s κ B : ℕ)
    (hB : s + κ < B) :
    ((-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
        HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
        Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
      sL ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1)) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
          if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) (extDn x) K' = 0 then
            n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) κ (extDn x)
          else 0) ∧
    (¬ (2 : ℤ) ∣ (s : ℤ) + κ - ℓ + 1 →
      (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
          HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
          Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ = 0 ∧
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
          (if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) (extDn x) K' = 0 then
            n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) κ (extDn x)
          else 0) = 0) := by
  have hs := sL_ne_zero (K := K)
  have hQ := sL2_ne_zero (K := K)
  set c := s + κ with hc
  have hcc : ((s : ℤ) + κ) = ((c : ℕ) : ℤ) := by rw [hc]; push_cast; rfl
  -- the left side as a sum over the tuples
  have hL : (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
      HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
      ((sL : K⸨X⸩) ^ 2) ^ (s + 1).choose 2 * ∑ m ∈ range B,
        ((sL : K⸨X⸩) ^ 2) ^ (m * κ) * LamT B ℓ 0 (K' + 1) m c := by
    rw [T_eq ℓ 0 K' (by norm_num) s κ]
    congr 1
    have h1 : ∀ B' : ℕ, c < B' → ∑ m ∈ range B',
        ((sL : K⸨X⸩) ^ 2) ^ (m * κ) * LamT B' ℓ 0 (K' + 1) m c =
        ∑ m ∈ range (c + 1), ((sL : K⸨X⸩) ^ 2) ^ (m * κ) * LamT (c + 1) ℓ 0 (K' + 1) m c := by
      intro B' hB'
      rw [← sum_subset (range_subset_range.2 (show c + 1 ≤ B' by omega)) (fun m _ hm ↦ by
        rw [mem_range] at hm
        rw [n10_LamT_zero _ _ _ _ _ (by omega), mul_zero])]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [mem_range] at hm
      rw [n10_LamT_indep B' (c + 1) ℓ 0 _ m _ (by norm_num) (by omega) hm]
    rw [h1 B hB, ← h1 (s + κ + K' + 2) (by omega)]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [LamT_eq _ ℓ 0 (by norm_num) _ m (mem_range.1 hm), ← mul_assoc]
    congr 1
    rw [← zpow_natCast ((sL : K⸨X⸩) ^ 2) (m * s), ← zpow_natCast ((sL : K⸨X⸩) ^ 2) (m * κ),
      ← zpow_neg, ← zpow_add₀ hQ]
    congr 1
    rw [hc]
    push_cast
    ring
  -- the sum over the tuples read backwards
  have hR : ∑ m ∈ range B, ((sL : K⸨X⸩) ^ 2) ^ (m * κ) * LamT B ℓ 0 (K' + 1) m c =
      sL ^ (-((c : ℤ) - ℓ + 1)) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
          if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) c (extDn x) K' = 0 then
            n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) c κ (extDn x)
          else 0 := by
    rw [n10_sum_LamT ℓ K' c κ B hB, ← sum_piFinset_tupS, mul_sum]
    refine sum_nbij' (fun d ↦ d ∘ Fin.rev) (fun x ↦ x ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Fintype.mem_piFinset] at hd ⊢
      exact fun j ↦ hd (Fin.rev j)
    · intro x hx
      rw [Fintype.mem_piFinset] at hx ⊢
      exact fun j ↦ hx (Fin.rev j)
    · intro d _; funext j; simp
    · intro x _; funext j; simp
    · intro d _
      refine n10_rev_term K' (extDn d) (extDn (d ∘ Fin.rev)) (fun r hr ↦ ?_) ℓ ⟨hℓ, hℓk⟩ c κ
      rw [extDn, extDn, dite_eq_left hr, dite_eq_left (by omega)]
      simp only [Function.comp_apply]
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
  have hmain : (-1 : K⸨X⸩) ^ s * HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_s) *
      HahnSeries.ofPowerSeries ℤ K (((X : K⟦X⟧) ^ 2; X ^ 2)_κ) *
      Tgen (K := K) ℓ 0 K' ((s : ℤ) + κ) κ =
      sL ^ ((s : ℤ) * (s + 1) - ((s : ℤ) + κ - ℓ + 1)) *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
          if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) (extDn x) K' = 0 then
            n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) κ (extDn x)
          else 0 := by
    rw [hL, hR, hcc, ← mul_assoc]
    congr 1
    rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    have := ch2 (s + 1)
    push_cast at this ⊢
    linarith
  have hzero : ¬ (2 : ℤ) ∣ (s : ℤ) + κ - ℓ + 1 →
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (K' + 1) ↦ range B),
        (if n10_bpM (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) (extDn x) K' = 0 then
          n10_bpTerm (qi : K⸨X⸩) (K' + 1) (K' + 1) (K' + 2 - ℓ) ((s : ℤ) + κ) κ (extDn x)
        else 0) = 0 := by
    intro hodd
    refine sum_eq_zero fun x _ ↦ ?_
    rw [ite_eq_right]
    intro h0
    apply hodd
    rw [n10_bpM] at h0
    have h4 : max (0 : ℤ) ((K' : ℤ) + 1 - ((K' + 1 : ℕ) : ℤ)) = 0 := by omega
    have h5 : max (0 : ℤ) ((K' : ℤ) + 1 - ((K' + 2 - ℓ : ℕ) : ℤ)) = (ℓ : ℤ) - 1 := by omega
    rw [h4, h5] at h0
    exact ⟨∑ r ∈ range (K' + 1), (n10_NN (K' + 1) (extDn x) r : ℤ), by linarith⟩
  exact ⟨hmain, fun hodd ↦ ⟨by rw [hmain, hzero hodd, mul_zero], hzero hodd⟩⟩

end MockTheta.N10
