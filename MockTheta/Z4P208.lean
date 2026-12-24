module

public import MockTheta.Corollary57
public import MockTheta.LemmaP137
public import QSeries.Identities.SeriesInT
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# v196 Lemma P208 (ii) for every admissible sequence

In `K((s))` (`Q = s²`): for `c₁, c₂, …` in `K((s))` such that the orders of `c_mQ^{mN}`, `m ≤ N`,
tend to infinity with `N` uniformly in `m` (v196's hypothesis),
`Σ_{N≥1} (Q^{N+1})∞Σ_{m=1}^{N} c_mQ^{mN} = Σ_{n≥0} Q^{n+1}(Q)_nΣ_{k=0}^{n} c_{k+1}Q^{k(k+1)}[n; k]`.

The proof: both sides are sums of summable double families over `k ≤ N − 1`, resp. `k ≤ n`; summed
over `N`, resp. `n`, first they give the two sides, summed over `k` first they give
`Σ_k c_{k+1}·S_k` with `S_k` the common value of the two sides of (i) (`ZS.lemmaP208_i`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.Z4

open MockTheta.ZS MockTheta.RS QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {K : Type*} [Field K]

local notation "ι" => HahnSeries.ofPowerSeries ℤ K

lemma z4_v_coe_le_one (p : K⟦X⟧) : Valued.v (ι p) ≤ 1 := by
  rw [← LaurentSeries.coe_algebraMap, LaurentSeries.valuation_def,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact (PowerSeries.idealX K).intValuation_le_one p

lemma z4_v_X_pow (j : ℕ) : Valued.v (ι ((X : K⟦X⟧) ^ j)) = WithZero.exp (-(j : ℤ)) := by
  rw [map_pow]; exact LaurentSeries.valuation_X_pow K j

lemma z4_bound (f : ℕ → K⸨X⸩) (N₀ : ℕ) :
    ∃ B : ℕ, ∀ k < N₀, Valued.v (f k) ≤ WithZero.exp (B : ℤ) := by
  induction N₀ with
  | zero => exact ⟨0, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨B', hB'⟩ := exists_valuation_le_exp (f n)
    refine ⟨max B B', fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (hB k hk).trans (WithZero.exp_le_exp.2 (by push_cast; omega))
    · exact hB'.trans (WithZero.exp_le_exp.2 (by push_cast; omega))

/-- **Lemma P208 (ii)** (v196): for `c₁, c₂, …` in `K((s))` with `v(c_mQ^{mN}) → 0` as `N → ∞`
uniformly in `1 ≤ m ≤ N`, `Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} c_mQ^{mN}`
`= Σ_{n≥0} Q^{n+1}(Q)_n·Σ_{k=0}^{n} c_{k+1}Q^{k(k+1)}[n; k]`
(the left side over `N + 1`, with `m = k + 1`).

Scope: in `K((s))` (`K` any field), `Q = s²` (`X ^ (2 * j)` is `Q^j`), `(Q^{N+1})∞ = (Q)∞/(Q)_N`
(`PQ * Pinv N`); the `c_m` any Laurent series satisfying v196's hypothesis (orders of `c_mQ^{mN}`,
`m ≤ N`, tending to infinity with `N`, uniformly in `m`; this covers the numbers and the Laurent
monomials of v196); both sides as `HasSum` with one value.
[formalises: v196 Lemma P208 (ii)] -/
theorem lemmaP208_ii (c : ℕ → K⸨X⸩)
    (hc : ∀ D : ℤ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ m, 1 ≤ m → m ≤ N →
      Valued.v (c m * ι ((X : K⟦X⟧) ^ (2 * (m * N)))) ≤ WithZero.exp (-D)) :
    ∃ S : K⸨X⸩,
      HasSum (fun N : ℕ ↦ ι (PQ * Pinv (N + 1)) *
        ∑ k ∈ range (N + 1), c (k + 1) * ι ((X : K⟦X⟧) ^ (2 * ((k + 1) * (N + 1))))) S ∧
      HasSum (fun n : ℕ ↦ ι ((X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n) *
        ∑ k ∈ range (n + 1), c (k + 1) *
          ι ((X : K⟦X⟧) ^ (2 * (k * (k + 1))) * qChoose (X ^ 2 : K⟦X⟧) n k)) S := by
  choose S h1 h2 using fun k ↦ lemmaP208_i (K := K) k
  set F : ℕ × ℕ → K⸨X⸩ := fun p ↦ if p.2 ≤ p.1 then
    c (p.2 + 1) * ι ((X : K⟦X⟧) ^ (2 * ((p.2 + 1) * (p.1 + 1))) * (PQ * Pinv (p.1 + 1)))
    else 0 with hF
  set G : ℕ × ℕ → K⸨X⸩ := fun p ↦ if p.2 ≤ p.1 then
    ι ((X : K⟦X⟧) ^ (2 * (p.1 + 1)) * (X ^ 2; X ^ 2)_p.1) * (c (p.2 + 1) *
      ι ((X : K⟦X⟧) ^ (2 * (p.2 * (p.2 + 1))) * qChoose (X ^ 2 : K⟦X⟧) p.1 p.2)) else 0 with hG
  -- summability
  have hsF : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine tendsto_zero_of_valuation_le fun D ↦ ?_
    obtain ⟨N₀, hN₀⟩ := hc D
    have hfin : (Set.Iic N₀ ×ˢ Set.Iic N₀ : Set (ℕ × ℕ)).Finite :=
      (Set.finite_Iic _).prod (Set.finite_Iic _)
    filter_upwards [hfin.eventually_cofinite_notMem] with p hp
    simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hp
    simp only [hF]
    split_ifs with h
    · rw [map_mul (HahnSeries.ofPowerSeries ℤ K), ← mul_assoc, Valuation.map_mul]
      refine (mul_le_of_le_one_right' (z4_v_coe_le_one (K := K) _)).trans ?_
      exact hN₀ (p.1 + 1) (by omega) (p.2 + 1) (by omega) (by omega)
    · simp
  have hsG : Summable G := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine tendsto_zero_of_valuation_le fun D ↦ ?_
    obtain ⟨N₀, hN₀⟩ := hc D
    obtain ⟨B, hB⟩ := z4_bound (fun k ↦ c (k + 1) * ι ((X : K⟦X⟧) ^ (2 * ((k + 1) * (k + 1)))))
      N₀
    have hfin : (Set.Iic (N₀ + (D + B).toNat) ×ˢ Set.Iic N₀ : Set (ℕ × ℕ)).Finite :=
      (Set.finite_Iic _).prod (Set.finite_Iic _)
    filter_upwards [hfin.eventually_cofinite_notMem] with p hp
    simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hp
    simp only [hG]
    split_ifs with h
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      have e : ι ((X : K⟦X⟧) ^ (2 * (p.1 + 1)) * (X ^ 2; X ^ 2)_p.1) * (c (p.2 + 1) *
          ι ((X : K⟦X⟧) ^ (2 * (p.2 * (p.2 + 1))) * qChoose (X ^ 2 : K⟦X⟧) p.1 p.2)) =
          (c (p.2 + 1) * ι ((X : K⟦X⟧) ^ (2 * ((p.2 + 1) * (p.2 + 1))))) *
            ι ((X : K⟦X⟧) ^ (2 * j)) *
            ι ((X ^ 2; X ^ 2)_p.1 * qChoose (X ^ 2 : K⟦X⟧) p.1 p.2) := by
        simp only [map_mul, map_pow]
        rw [hj]
        ring
      rw [e, Valuation.map_mul, Valuation.map_mul]
      refine (mul_le_of_le_one_right' (z4_v_coe_le_one (K := K) _)).trans ?_
      rw [z4_v_X_pow]
      by_cases hk : N₀ ≤ p.2 + 1
      · exact (mul_le_of_le_one_right' (WithZero.exp_le_exp.2 (by omega) |>.trans_eq
          WithZero.exp_zero)).trans (hN₀ (p.2 + 1) hk (p.2 + 1) (by omega) le_rfl)
      · refine (mul_le_mul_left (hB p.2 (by omega)) _).trans ?_
        rw [← WithZero.exp_add, WithZero.exp_le_exp]
        have := Int.self_le_toNat (D + B)
        rcases hp with hp | hp
        · push_cast; omega
        · omega
    · simp
  -- the sums over `k` first
  have hFk : ∀ k, HasSum (fun N ↦ F (N, k)) (c (k + 1) * ι (S k)) := fun k ↦ by
    refine (hasSum_nat_add_iff' k).1 ?_
    rw [sum_eq_zero fun i hi ↦ by
      simp only [hF, show ¬ k ≤ i by simpa using hi, ite_false], sub_zero]
    convert (hasSum_coe (h1 k)).mul_left (c (k + 1)) using 2 with M
    simp only [hF, show k ≤ M + k by omega, ite_true, map_mul, map_pow]
    rw [show M + k + 1 = M + k + 1 from rfl, show 2 * ((k + 1) * (M + k + 1)) =
      2 * (k + 1) * (M + k + 1) by ring]
  have hGk : ∀ k, HasSum (fun n ↦ G (n, k)) (c (k + 1) * ι (S k)) := fun k ↦ by
    refine (hasSum_nat_add_iff' k).1 ?_
    rw [sum_eq_zero fun i hi ↦ by
      simp only [hG, show ¬ k ≤ i by simpa using hi, ite_false], sub_zero]
    convert (hasSum_coe (h2 k)).mul_left (c (k + 1)) using 2 with i
    simp only [hG, show k ≤ i + k by omega, ite_true, map_mul, map_pow]
    rw [show i + k = k + i by ring, show 2 * (k + i + 1) = 2 * (k + i + 1) from rfl]
    ring
  have eF := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsF.hasSum).prod_fiberwise fun k ↦ hFk k
  have eG := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsG.hasSum).prod_fiberwise fun k ↦ hGk k
  have he : ∑' p, F p = ∑' p, G p := eF.unique eG
  refine ⟨∑' p, F p, hsF.hasSum.prod_fiberwise fun N ↦ ?_, he ▸ hsG.hasSum.prod_fiberwise
    fun n ↦ ?_⟩
  · have h : HasSum (fun k ↦ F (N, k)) (∑ k ∈ range (N + 1), F (N, k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [hF, show ¬ k ≤ N by simpa using hk, ite_false]
    convert h using 1
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [hF, show k ≤ N by simpa [Nat.lt_succ_iff] using hk, ite_true, map_mul]
    ring
  · have h : HasSum (fun k ↦ G (n, k)) (∑ k ∈ range (n + 1), G (n, k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [hG, show ¬ k ≤ n by simpa using hk, ite_false]
    convert h using 1
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [hG, show k ≤ n by simpa [Nat.lt_succ_iff] using hk, ite_true]

/-- **Lemma P208** (v196). (i) For every `k ≥ 0`,
`Σ_{N>k} Q^{(k+1)N}(Q^{N+1})∞ = Q^{k(k+1)}Σ_{n≥k} Q^{n+1}(Q)_n[n; k]`; (ii) for `c₁, c₂, …` with
the orders of `c_mQ^{mN}`, `m ≤ N`, tending to infinity with `N` uniformly in `m`,
`Σ_{N≥1} (Q^{N+1})∞Σ_{m=1}^{N} c_mQ^{mN} = Σ_{n≥0} Q^{n+1}(Q)_nΣ_{k=0}^{n} c_{k+1}Q^{k(k+1)}[n; k]`.

Scope: (i) is `ZS.lemmaP208_i` (in `K[[s]]`, `Q = s²`, over `N = M + k + 1` and `n = k + i`);
(ii) is `lemmaP208_ii` (in `K((s))`, `Q = s²`, the `c_m` Laurent series with v196's
hypothesis); `K` any field; both sides of each identity as `HasSum` with one value.
[formalises: v196 Lemma P208] -/
theorem lemmaP208 :
    (∀ k : ℕ, ∃ S : K⟦X⟧,
      HasSum (fun M : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k + 1) * (M + k + 1)) * (PQ * Pinv (M + k + 1))) S ∧
      HasSum (fun i : ℕ ↦ (X : K⟦X⟧) ^ (2 * (k * (k + 1))) * (X ^ (2 * (k + i + 1)) *
        ((X ^ 2; X ^ 2)_(k + i) * qChoose (X ^ 2 : K⟦X⟧) (k + i) k))) S) ∧
    ∀ c : ℕ → K⸨X⸩, (∀ D : ℤ, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ m, 1 ≤ m → m ≤ N →
      Valued.v (c m * ι ((X : K⟦X⟧) ^ (2 * (m * N)))) ≤ WithZero.exp (-D)) →
    ∃ S : K⸨X⸩,
      HasSum (fun N : ℕ ↦ ι (PQ * Pinv (N + 1)) *
        ∑ k ∈ range (N + 1), c (k + 1) * ι ((X : K⟦X⟧) ^ (2 * ((k + 1) * (N + 1))))) S ∧
      HasSum (fun n : ℕ ↦ ι ((X : K⟦X⟧) ^ (2 * (n + 1)) * (X ^ 2; X ^ 2)_n) *
        ∑ k ∈ range (n + 1), c (k + 1) *
          ι ((X : K⟦X⟧) ^ (2 * (k * (k + 1))) * qChoose (X ^ 2 : K⟦X⟧) n k)) S :=
  ⟨lemmaP208_i, fun c hc ↦ lemmaP208_ii c hc⟩

end MockTheta.Z4
