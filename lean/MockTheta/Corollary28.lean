module

public import MockTheta.M29
public import MockTheta.Theorem148
import Mathlib.Tactic

/-!
# Corollary 28 of v153: Observation M15 for every `k`

By Corollary 21 (a) of v144 (`corollary21_a`, from Theorem 143 of v146) the rules of `B_α` and
`A_α` are the collapsed sums `Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r]` and `−Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]`;
Theorems 147 (v152) and 148 (v153) evaluate these. Together: Observation M15 of v105 for every
`k ≥ 2` (`observationM15`), and with Theorem 146 (v151) Corollary 28 (`corollary28`).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- A sum over `1 ≤ ρ ≤ k` in `ℤ` is the sum over the natural numbers `1 ≤ ρ ≤ k`. -/
lemma sum_Icc_int {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℤ → M) :
    ∑ ρ ∈ Icc (1 : ℤ) k, f ρ = ∑ ρ ∈ Icc 1 k, f (ρ : ℤ) := by
  refine sum_nbij' (fun ρ : ℤ ↦ ρ.toNat) (fun ρ : ℕ ↦ (ρ : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ; simp only [mem_Icc] at hρ ⊢; omega
  · intro ρ hρ; simp only [mem_Icc] at hρ ⊢; omega
  · intro ρ hρ; simp only [mem_Icc] at hρ; omega
  · intro ρ _; simp
  · intro ρ hρ; simp only [mem_Icc] at hρ; congr 1; omega

/-- **Observation M15** (v105), for every `k ≥ 2`: for `1 ≤ ℓ ≤ k` and every odd
`1 ≤ α ≤ 2k + 1` (`β = 2k + 1 − 2ℓ`),
`rule(B_α) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}` (`α = 2k + 3 − 2r`, `e = r − ℓ − 1`) and
`rule(A_α) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}` (`α = 2n + 1`, `d = ℓ + n − k`).

Scope: in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`; `k = K' + 2`. The rule is that of v101
as formalised in `Rule.lean` (`ruleB`, `ruleA`: tuple sums with the lattice values of `k = 1`,
`u_j` from the three-term relation, `uZ`), with the weights `ψ_r`, `φ_α` of Lemma P104 at
`q = 1/Q` (`psiV`, `phiV`). `𝒩⁻` is `NminusG` (v151); `Σ_{i=0}^{e} Q^{i(e−i)}` is `γ (r − ℓ)`
(empty for `e < 0`), and `d` is the natural number `ℓ + n − k` (the sum is empty for `d ≤ 1`).

[formalises: v105 Observation M15] -/
theorem observationM15 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    (∀ r : ℕ, 1 ≤ r → r ≤ K' + 2 + 1 →
      ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 3 - 2 * r)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) + 𝓛 (γ (r - ℓ))) ∧
    ∀ n : ℕ, n ≤ K' + 2 →
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
        𝓛 (NminusG (K' + 2) (2 * n + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) -
          ∑ i ∈ Ico 1 (ℓ + n - (K' + 2)), (sL : K⸨X⸩) ^ (2 * (i * (ℓ + n - (K' + 2) - i))) := by
  have hI : Icc (1 : ℤ) ((K' : ℤ) + 2) = Icc (1 : ℤ) ((K' + 2 : ℕ) : ℤ) := by push_cast; rfl
  refine ⟨fun r hr1 hr ↦ ?_, fun n hn ↦ ?_⟩
  · rw [corollary21_a_B K' ℓ hℓ1 hℓ r, hI, sum_Icc_int]
    exact theorem147 h2 (K' + 2) ℓ r hℓ1 hℓ hr1 hr
  · rw [(corollary21_a h2 K' ℓ hℓ1 hℓ).2 n, hI, sum_Icc_int]
    exact theorem148 h2 (K' + 2) ℓ n hℓ1 hℓ hn

/-- **Corollary 28** (v153). For every `k ≥ 2`, Observation M15 of v105 holds for all `2k(k+1)`
series `A_α(k, ℓ)`, `B_α(k, ℓ)`, and Observation M30 (a), (b) of v144 holds for every component:
(a) `Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, β)}` for `1 ≤ r ≤ k + 1`;
(b) the collapsed forms `Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r]` and `−Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]` are the right
sides of Observation M15.

Scope: as `observationM15` (`K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`, `k = K' + 2`,
`1 ≤ ℓ ≤ k`); `𝔑_{r,ρ}` is `frakN` (v144), `𝔐_ρ[ψ_r]` is `frakM`, `𝔐³_ρ[φ_α]` is `frakM3` in the
form of Theorem 148. The last sentence of the corollary's summary in v153 (with Theorem 113 and
Corollary 9 of v105, the pairs `(series, rule)`) is not part of the statement here.

[formalises: v153 Corollary 28]
[formalises: v144 Observation M30 (a, b)] -/
theorem corollary28 (h2 : (2 : K) ≠ 0) (K' ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ K' + 2) :
    ((∀ r : ℕ, 1 ≤ r → r ≤ K' + 2 + 1 →
      ruleB K' ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) r) =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 3 - 2 * r)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) + 𝓛 (γ (r - ℓ))) ∧
    ∀ n : ℕ, n ≤ K' + 2 →
      ruleA K' ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) n) =
        𝓛 (NminusG (K' + 2) (2 * n + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) -
          ∑ i ∈ Ico 1 (ℓ + n - (K' + 2)), (sL : K⸨X⸩) ^ (2 * (i * (ℓ + n - (K' + 2) - i)))) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ K' + 2 + 1 →
      ∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakN (K' + 2) r ρ =
        -𝓛 (X ^ (r - 1) * NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 3 - 2 * r)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ K' + 2 + 1 →
      ∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM (K' + 2) r ρ =
        -𝓛 (NminusG (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ) + 3 - 2 * r)
          (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) + 𝓛 (γ (r - ℓ))) ∧
    ∀ n : ℕ, n ≤ K' + 2 →
      -sL * ∑ ρ ∈ Icc 1 (K' + 2), 𝓛 (Cm (K' + 2) ℓ ρ) * frakM3 (K' + 2) n ρ =
        𝓛 (NminusG (K' + 2) (2 * n + 1) (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) -
          ∑ i ∈ Ico 1 (ℓ + n - (K' + 2)), (sL : K⸨X⸩) ^ (2 * (i * (ℓ + n - (K' + 2) - i))) :=
  ⟨observationM15 h2 K' ℓ hℓ1 hℓ,
    fun r hr1 hr ↦ theorem146 h2 (K' + 2) ℓ r hℓ1 hℓ hr1 hr,
    fun r hr1 hr ↦ theorem147 h2 (K' + 2) ℓ r hℓ1 hℓ hr1 hr,
    fun n hn ↦ theorem148 h2 (K' + 2) ℓ n hℓ1 hℓ hn⟩

end MockTheta.V152
