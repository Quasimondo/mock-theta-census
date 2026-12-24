module

public import MockTheta.EulerDeriv
public import MockTheta.LemmaP143
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The size of the double sums `A′_{−κ}` (Lemma P207 (iii) of v195)

`A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1})` for `κ ≥ 1`. As in Lemma P204 of v195: the sum is split
at `N = κ`; the part `N < κ` gives `2·Σ_{N<κ} (Q^{N+1})∞ − (Q^κ)∞` and a sum `Σ_M Ω′(M)`, the
part `N ≥ κ` the same sum `Σ_M Ω′(M)`, which cancels. The classical
`Σ_{N<κ} [1 − (Q^{N+1})∞] = 𝔇 + O(Q^κ)` is proved from `Σ_n n·Qⁿ/(Q)_n = 𝔇/(Q)∞`
(`hasSum_euler_inv_deriv`) by summation by parts.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- An ideal `(X^m)` is closed. -/
lemma X_pow_dvd_of_hasSum {ι : Type*} {f : ι → K⟦X⟧} {s : K⟦X⟧} {m : ℕ} (hf : HasSum f s)
    (h : ∀ i, (X : K⟦X⟧) ^ m ∣ f i) : (X : K⟦X⟧) ^ m ∣ s := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  obtain ⟨t, ht⟩ :=
    ((PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ s).mp hf d).exists
  rw [← ht, map_sum]
  exact sum_eq_zero fun i _ ↦ (X_pow_dvd_iff.mp (h i)) d hd

lemma Pinv_zero : (Pinv 0 : K⟦X⟧) = 1 := by simp [Pinv]

/-- `(1 − Q^{n+1})/(Q)_{n+1} = 1/(Q)_n` in `K[[s]]`. -/
lemma Pinv_succ_ps (n : ℕ) : (Pinv (n + 1) : K⟦X⟧) * (1 - X ^ (2 * (n + 1))) = Pinv n := by
  have h1 := poch_mul_Pinv (K := K) (n + 1)
  have h2 := poch_mul_Pinv (K := K) n
  rw [qPochhammer_succ'] at h1
  have e : (X : K⟦X⟧) ^ (2 * (n + 1)) = X ^ 2 * (X ^ 2) ^ n := by ring
  rw [e]
  linear_combination Pinv n * h1 - (Pinv (n + 1) * (1 - X ^ 2 * (X ^ 2) ^ n)) * h2

lemma sum_Pinv_pow (j : ℕ) : ∑ N ∈ range (j + 1), (Pinv N * X ^ (2 * N) : K⟦X⟧) = Pinv j := by
  induction j with
  | zero => simp [Pinv_zero]
  | succ j ih =>
    rw [sum_range_succ, ih]
    linear_combination -(Pinv_succ_ps (K := K) j)

lemma X_pow_dvd_bInv_sub_Pinv (j : ℕ) :
    (X : K⟦X⟧) ^ (2 * (j + 1)) ∣ bInv PQ - Pinv j := by
  have h := (hasSum_nat_add_iff' (j + 1)).mpr (hasSum_Pinv_pow (K := K))
  rw [sum_Pinv_pow] at h
  exact X_pow_dvd_of_hasSum h fun N ↦ dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

/-- `(Q^{j+1})∞ = 1 + O(Q^{j+1})`. -/
lemma X_pow_dvd_one_sub_PQ_Pinv (j : ℕ) :
    (X : K⟦X⟧) ^ (2 * (j + 1)) ∣ 1 - PQ * Pinv j := by
  obtain ⟨c, hc⟩ := X_pow_dvd_bInv_sub_Pinv (K := K) j
  exact ⟨PQ * c, by linear_combination PQ * hc - PQ_mul_bInv (K := K)⟩

lemma X_pow_dvd_euler_inv_deriv (κ : ℕ) : (X : K⟦X⟧) ^ (2 * κ) ∣
    frakD * bInv PQ - ∑ m ∈ range κ, (m : K⟦X⟧) * X ^ (2 * m) * Pinv m := by
  have h := (hasSum_nat_add_iff' κ).mpr (hasSum_euler_inv_deriv (K := K))
  exact X_pow_dvd_of_hasSum h fun N ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _

/-- Summation by parts. -/
lemma sum_Pinv_abel (k : ℕ) :
    ∑ N ∈ range (k + 1), ((Pinv N : K⟦X⟧) + (N : K⟦X⟧) * X ^ (2 * N) * Pinv N) =
      ((k : K⟦X⟧) + 1) * Pinv k := by
  induction k with
  | zero => simp [Pinv_zero]
  | succ k ih =>
    rw [sum_range_succ, ih]; push_cast
    linear_combination (-((k : K⟦X⟧) + 1)) * Pinv_succ_ps (K := K) k

/-- The classical `Σ_{i=1}^{κ} [1 − (Qⁱ)∞] = 𝔇 + O(Q^κ)`, in the form
`Σ_{N<κ} (Q^{N+1})∞ = κ − 𝔇 + O(Q^κ)`. -/
lemma sum_PQ_Pinv (κ : ℕ) : ∃ c : K⟦X⟧,
    ∑ N ∈ range κ, PQ * Pinv N = (κ : K⟦X⟧) - frakD + X ^ (2 * κ) * c := by
  cases κ with
  | zero => exact ⟨frakD, by simp⟩
  | succ k =>
    obtain ⟨a, ha⟩ := X_pow_dvd_bInv_sub_Pinv (K := K) k
    obtain ⟨b, hb⟩ := X_pow_dvd_euler_inv_deriv (K := K) (k + 1)
    have hab := sum_Pinv_abel (K := K) k
    rw [sum_add_distrib] at hab
    refine ⟨PQ * (b - ((k : K⟦X⟧) + 1) * a), ?_⟩
    rw [← mul_sum]; push_cast
    linear_combination PQ * hab - ((k : K⟦X⟧) + 1) * PQ * ha + PQ * hb +
      ((k : K⟦X⟧) + 1 - frakD) * PQ_mul_bInv (K := K)

/-- **Lemma P207 (iii)** of v195: `A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1})` for `κ ≥ 1`, here at
`κ = k + 1`. As in Lemma P204 of v195, with the classical `Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇` in the finite
form `sum_PQ_Pinv`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `𝔇 = frakD = Σ_{b,c≥1} Q^{bc}`, `A′` as `Ap`; the
whole of (iii), with `O(Q^{κ−1})` as an explicit multiple of `Q^{κ−1}`.

[formalises: v195 Lemma P207 (iii)] -/
theorem lemmaP207_iii (k : ℕ) : ∃ c : K⟦X⟧,
    -(Ap (-((k + 1 : ℕ) : ℤ)) : K⟦X⟧) =
      2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * k) * c := by
  set κ := k + 1 with hκ
  set f : ℕ → K⟦X⟧ := fun N ↦ Pinv N * Ωp ((N : ℤ) + -(κ : ℤ)) with hf
  have hs : Summable f := summable_Ap _
  have hsplit := hs.sum_add_tsum_nat_add κ
  -- the part `N < κ`, with `r = κ − 1 − N`
  have hhead : ∑ N ∈ range κ, f N = -∑ r ∈ range κ, Pinv (k - r) * γ (r + 1) := by
    rw [← sum_range_reflect f κ, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [mem_range] at hr
    simp only [hf]
    rw [show ((κ - 1 - r : ℕ) : ℤ) + -(κ : ℤ) = -((r + 1 : ℕ) : ℤ) by omega,
      Ωp_neg _ (by omega), show κ - 1 - r = k - r by omega]
    ring
  have hH : ∑ r ∈ range κ, (Pinv (k - r) * γ (r + 1) : K⟦X⟧) = Pinv k +
      ∑ s ∈ range k, Pinv (k - (s + 1)) * (X ^ (2 * s) * γ s) +
      2 * ∑ s ∈ range k, Pinv (k - (s + 1)) := by
    rw [hκ, sum_range_succ', mul_sum]
    simp only [V152.γ_rec, V152.γ_one, Nat.sub_zero, zero_add, mul_one]
    have e : ∀ s, (Pinv (k - (s + 1)) * (X ^ (2 * s) * γ s + 2) : K⟦X⟧) =
        Pinv (k - (s + 1)) * (X ^ (2 * s) * γ s) + 2 * Pinv (k - (s + 1)) := fun s ↦ by ring
    simp_rw [e, sum_add_distrib]
    ring
  -- the part `N ≥ κ`, with `M = N − κ`
  have htail : ∀ M, f (M + κ) = Pinv (M + κ) * (X ^ (2 * M) * γ M) := fun M ↦ by
    simp only [hf]
    rw [show ((M + κ : ℕ) : ℤ) + -(κ : ℤ) = (M : ℤ) by push_cast; ring, Ωp_nat]
  -- the four sizes
  obtain ⟨u, hu⟩ := X_pow_dvd_one_sub_PQ_Pinv (K := K) k
  obtain ⟨c₁, hc₁⟩ := sum_PQ_Pinv (K := K) k
  have h₁ : PQ * ∑ s ∈ range k, (Pinv (k - (s + 1)) : K⟦X⟧) =
      (k : K⟦X⟧) - frakD + X ^ (2 * k) * c₁ := by
    rw [mul_sum, ← hc₁, ← sum_range_reflect]
    exact sum_congr rfl fun s hs ↦ by
      rw [mem_range] at hs; rw [show k - (k - 1 - s + 1) = s by omega]
  set G := ∑ s ∈ range k, (X : K⟦X⟧) ^ (2 * s) * γ s with hG
  obtain ⟨c₂, hc₂⟩ : (X : K⟦X⟧) ^ (2 * k) ∣
      PQ * ∑ s ∈ range k, Pinv (k - (s + 1)) * (X ^ (2 * s) * γ s) - G := by
    rw [mul_sum, hG, ← sum_sub_distrib]
    refine dvd_sum fun s hs ↦ ?_
    rw [mem_range] at hs
    obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ_Pinv (K := K) (k - (s + 1))
    refine ⟨-(v * γ s), ?_⟩
    rw [show 2 * k = 2 * (k - (s + 1) + 1) + 2 * s by omega, pow_add]
    linear_combination (-(X ^ (2 * s) * γ s)) * hv
  set T := ∑' M, f (M + κ) with hT
  obtain ⟨c₃, hc₃⟩ : (X : K⟦X⟧) ^ (2 * k) ∣ PQ * T - G := by
    have h1 : HasSum (fun M ↦ PQ * f (M + κ)) (PQ * T) :=
      (((summable_nat_add_iff κ).mpr hs).hasSum).mul_left PQ
    have h2 : HasSum (fun M ↦ if M < k then (X : K⟦X⟧) ^ (2 * M) * γ M else 0) G := by
      have h : HasSum (fun M ↦ if M < k then (X : K⟦X⟧) ^ (2 * M) * γ M else 0)
          (∑ M ∈ range k, if M < k then (X : K⟦X⟧) ^ (2 * M) * γ M else 0) :=
        hasSum_sum_of_ne_finset_zero fun M hM ↦ by rw [mem_range] at hM; simp [hM]
      have e : ∑ M ∈ range k, (if M < k then (X : K⟦X⟧) ^ (2 * M) * γ M else 0) = G := by
        rw [hG]; exact sum_congr rfl fun M hM ↦ by rw [mem_range] at hM; simp [hM]
      rwa [e] at h
    refine X_pow_dvd_of_hasSum (h1.sub h2) fun M ↦ ?_
    simp only [htail]
    split_ifs with hM
    · obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ_Pinv (K := K) (M + κ)
      refine ⟨-(X ^ (2 * (M + κ + 1) - 2 * k) * v * X ^ (2 * M) * γ M), ?_⟩
      have e : (X : K⟦X⟧) ^ (2 * (M + κ + 1)) =
          X ^ (2 * k) * X ^ (2 * (M + κ + 1) - 2 * k) := by
        rw [← pow_add]; congr 1; omega
      rw [e] at hv
      linear_combination (-(X ^ (2 * M) * γ M)) * hv
    · refine ⟨PQ * Pinv (M + κ) * X ^ (2 * M - 2 * k) * γ M, ?_⟩
      have e : (X : K⟦X⟧) ^ (2 * M) = X ^ (2 * k) * X ^ (2 * M - 2 * k) := by
        rw [← pow_add]; congr 1; omega
      rw [e]; ring
  refine ⟨-(X ^ 2 * u) + 2 * c₁ + c₂ - c₃, ?_⟩
  have hA : (Ap (-((k + 1 : ℕ) : ℤ)) : K⟦X⟧) = PQ * (∑ N ∈ range κ, f N + T) := by
    rw [Ap, hsplit]
  rw [hA, hhead, hH, hκ]
  push_cast
  have e : (X : K⟦X⟧) ^ (2 * (k + 1)) = X ^ 2 * X ^ (2 * k) := by ring
  rw [e] at hu
  linear_combination -hu + 2 * h₁ + hc₂ - hc₃

/-- Lemma P207 (iii) in the form of the hypothesis of `theorem213_of`. -/
lemma lemmaP207_iii' (κ : ℕ) (hκ : 1 ≤ κ) : ∃ c : K⟦X⟧,
    -(Ap (-(κ : ℤ)) : K⟦X⟧) = 2 * (κ : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * (κ - 1)) * c := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  exact lemmaP207_iii k

end MockTheta.ZS
