module

public import MockTheta.K148C24
public import MockTheta.Kronecker
public import MockTheta.LemmaP143
import Mathlib.Tactic

/-!
# v149 Corollary 25: Lemma P80 of v102 for every `κ`, with the diagonals summed

`Q^κ·(Q)∞·Σ_{n≥1} γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ`. The left side is `Q^κ·A′_{−κ}`
(the double sum of v195, `Ap`), written by the diagonals `N − κ = ±n`; then Theorem 213 of v201.
-/

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-- The summand `γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n})` of Corollary 25 (`1/(Q)_N = 0` for `N < 0`). -/
noncomputable def kf_c25 (κ n : ℕ) : K⟦X⟧ :=
  γ n * (X ^ (2 * n) * Pinv (κ + n) - if n ≤ κ then Pinv (κ - n) else 0)

lemma kf_hasSum_c25 (κ : ℕ) :
    HasSum (kf_c25 (K := K) κ) (∑' N : ℕ, Pinv N * Ωp ((N : ℤ) + -(κ : ℤ))) := by
  have H := (hasSum_nat_add_iff' κ).mpr (summable_Ap (K := K) (-(κ : ℤ))).hasSum
  have hB : HasSum (fun n : ℕ ↦ γ n * (if n ≤ κ then Pinv (κ - n) else 0) : ℕ → K⟦X⟧)
      (∑ n ∈ range (κ + 1), γ n * Pinv (κ - n)) := by
    convert hasSum_sum_of_ne_finset_zero (s := range (κ + 1)) (f := fun n : ℕ ↦
      γ n * (if n ≤ κ then Pinv (κ - n) else 0 : K⟦X⟧)) (fun n hn ↦ by
        simp [show ¬ n ≤ κ by simpa [Nat.lt_succ_iff] using hn]) using 1
    · refine sum_congr rfl fun n hn ↦ ?_
      simp [show n ≤ κ by simpa [Nat.lt_succ_iff] using hn]
    · infer_instance
  have e0 : ∑ i ∈ range κ, (Pinv i * Ωp ((i : ℤ) + -(κ : ℤ)) : K⟦X⟧) +
      ∑ n ∈ range (κ + 1), γ n * Pinv (κ - n) = 0 := by
    rw [sum_range_succ', V152.γ_zero, zero_mul, add_zero, ← sum_range_reflect, ← sum_add_distrib]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [show ((κ - 1 - i : ℕ) : ℤ) + -(κ : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; omega,
      Ωp_neg _ (by omega), show κ - 1 - i = κ - (i + 1) by omega]
    ring
  convert H.sub hB using 1
  · funext n
    rw [kf_c25, mul_sub, show ((n + κ : ℕ) : ℤ) + -(κ : ℤ) = n by push_cast; ring, Ωp_nat,
      add_comm κ n]
    ring
  · linear_combination e0

/-- **Corollary 25** (v149): for every `κ ≥ 0`,
`Q^κ·(Q)∞·Σ_{n≥1} γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ
= −Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{n≥1} γ_n·Q^{n/2}·θ_{n+κ−2m}`; for `κ = 0`,
`(Q)∞·Σ_{n≥1} γ_nQⁿ/(Q)_n = −Σ_{n≥1} γ_nQ^{n/2}θ_n = −2P₁`.

Scope: in `K[[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; the sum over `n` is the `HasSum` of
`kf_c25 κ` (from `n = 0`, `γ₀ = 0`, with `1/(Q)_N = 0` for `N < 0`), the inner sums over `n`
are `HasSum`s whose values are named `CT[ΘE·z^{κ−2m}·L(sz)]`; `ỹ_κ` is `yt κ`, `θ_N` is `θN`
(Lemma P123), `P₁ = 𝒩⁻_{(3,1)}` (`Nminus 3 1`). The proof goes through Theorem 213 of v201
(`ỹ_κ = −Q^κA′_{−κ}`) instead of Lemma P80 of v102: the left side is `Q^κA′_{−κ}`, summed by
the diagonals `N − κ = ±n`.

[formalises: v149 Corollary 25] -/
theorem corollary25 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, Summable (kf_c25 (K := K) κ) ∧
      (X : K⟦X⟧) ^ (2 * κ) * (PQ * ∑' n, kf_c25 κ n) = -yt κ ∧
      (∀ m : ℕ, HasSum (fun n : ℕ ↦ (γ n * X ^ n * θN ((n : ℤ) + ((κ : ℤ) - 2 * m)) : K⟦X⟧))
        (CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))) : K⟦X⟧)) ∧
      yt κ = X ^ κ * ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
        CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz)))) ∧
    HasSum (fun n : ℕ ↦ (γ n * X ^ (2 * n) * Pinv n : K⟦X⟧)) (∑' n, kf_c25 (K := K) 0 n) ∧
    HasSum (fun n : ℕ ↦ (γ n * X ^ n * θN (n : ℤ) : K⟦X⟧)) (yt (K := K) 0) ∧
    PQ * ∑' n, kf_c25 (K := K) 0 n = -yt 0 ∧ PQ * ∑' n, kf_c25 (K := K) 0 n = -2 * Nminus 3 1 := by
  have hz : ∀ (m : ℤ), HasSum (fun n : ℕ ↦ γ n * X ^ n * θN ((n : ℤ) + m))
      (CT (Θ * (E * (z m * Lsz))) : K⟦X⟧) := fun m ↦ by
    have h := hasSum_CT ((hasSum_Lsz (K := K)).mul_left (Θ * E * z m : ZR K))
    convert h using 1
    · funext n
      rw [θN, show Θ * E * z m * (ι (γ n) * z n * X ^ n) =
        ι (γ n * X ^ n) * (Θ * E * z ((n : ℤ) + m)) by
          rw [map_mul, map_pow, ι_X, add_comm, z_add]; ring, CT_ι_mul]
    · congr 1; ring
  have hmain : ∀ κ : ℕ, X ^ (2 * κ) * (PQ * ∑' n, kf_c25 (K := K) κ n) = -yt κ := fun κ ↦ by
    rw [theorem213 h2 κ, (kf_hasSum_c25 κ).tsum_eq, Ap]
    ring
  have hyt : ∀ κ : ℕ, yt κ = X ^ κ * ∑ m ∈ range (κ + 1), qChoose (X ^ 2 : K⟦X⟧) κ m *
      CT (Θ * (E * (z ((κ : ℤ) - 2 * m) * Lsz))) := fun κ ↦ by rw [yt, kf_CT_H_Lsz]
  have h0 := hmain 0
  rw [mul_zero, pow_zero, one_mul] at h0
  refine ⟨fun κ ↦ ⟨(kf_hasSum_c25 κ).summable, hmain κ, fun m ↦ hz _, hyt κ⟩, ?_, ?_, h0, ?_⟩
  · refine (kf_hasSum_c25 (K := K) 0).summable.hasSum.congr_fun fun n ↦ ?_
    rcases n with _ | n
    · simp [kf_c25, V152.γ_zero]
    · simp [kf_c25]; ring
  · have h := hz 0
    rw [hyt 0]
    simpa using h
  · rw [h0, (lemmaP130 h2).1.2]; ring

end MockTheta.ZS
