module

public import MockTheta.K151C27
public import MockTheta.K154Thm
import Mathlib.Tactic

/-!
# v145–v150: Lemma P119 (a), Observations M33, M34 (a), Theorem 145, Corollary 26 (a), (c)

Consequences of results already formalised: the lattice values `uK`, `uZ` (Theorems 144, 147),
Theorem 149 of v154, Theorem 146 and Corollary 27 of v151.
-/

open Finset PowerSeries
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.KM

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- The values `uN n = u_{n−1}` are power series in `s`, and `uN 0 = u₋₁` is `Q` times one. -/
lemma kf_uN_coe (n : ℕ) : ∃ f : K⟦X⟧, uN n = 𝓛 f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨_, rfl⟩
    | 1 => exact ⟨_, rfl⟩
    | 2 =>
      refine ⟨1 - X ^ 2 * 0 - uK 0 - Nminus 1 1, ?_⟩
      have hs : (sL : K⸨X⸩) ≠ 0 := sL_ne_zero
      simp only [uN, uK, pow_zero, one_mul, Nat.cast_zero, zero_sub]
      rw [show ((sL : K⸨X⸩) ^ 2) ^ (-1 : ℤ) = (sL ^ 2)⁻¹ by rw [zpow_neg_one],
        show (𝓛 (-(X ^ 2 * Nminus 1 1)) : K⸨X⸩) = -(sL ^ 2 * 𝓛 (Nminus 1 1)) by
          rw [map_neg, map_mul, map_pow]; rfl]
      simp only [map_sub, map_one, mul_zero, sub_zero]
      field_simp
      ring
    | m + 3 =>
      obtain ⟨f, hf⟩ := ih (m + 2) (by omega)
      obtain ⟨g, hg⟩ := ih (m + 1) (by omega)
      refine ⟨1 - X ^ (2 * (m + 1)) * f + X ^ (2 * m) * g, ?_⟩
      rw [uN, hf, hg, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring, zpow_natCast]
      simp only [map_add, map_sub, map_one, map_mul, map_pow]
      rw [show (𝓛 X : K⸨X⸩) = sL from rfl]
      ring

/-- **Lemma P119 (a)** (v145): `ord u_{−κ} ≥ κ` for every `κ ≥ 0`, and `u_j ∈ K[[Q]]` for every
`j`.

Scope: in `K((s))`, `Q = s²`, `K` any field; `u_{−κ}` is `uK κ` (from the cone sums `P₁`, `P₃` and
the three-term relation), `u_j` for `j ∈ ℤ` is `uZ j`; "`ord ≥ κ` in `Q`" is divisibility by
`s^{2κ}`, and "a power series in `Q`" is stated here as a power series in `s`. The tagged
form, with only even powers of `s`, is `kf_lemmaP119_a` in `K145P119.lean`. -/
theorem lemmaP119_a :
    (∀ κ : ℕ, (X : K⟦X⟧) ^ (2 * κ) ∣ uK κ) ∧ ∀ j : ℤ, ∃ f : K⟦X⟧, uZ j = 𝓛 f := by
  refine ⟨dvd_uK, fun j ↦ ?_⟩
  by_cases hj : j ≤ 0
  · exact ⟨uK (-j).toNat, by simp only [uZ, hj, ↓reduceIte]⟩
  · simp only [uZ, hj, ↓reduceIte]; exact kf_uN_coe _

/-- **Theorem 145** (v150): for `k = 2`, `ℓ = 1, 2` and `β = 5 − 2ℓ`,
`rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)}`, `rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)}`, `rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}`.

Scope: as `corollary27` at `k = 2` (`K' = 0`): in `K((s))`, `Q = s²`, `K` a field with `2 ≠ 0`;
the rules of `Rule.lean` with the weights `ψ₁ = 1`, `φ₃ = 1`, `φ₁ = x` at `q = 1/Q`; `𝒩⁻` is
`NminusG`. Proved as the case `k = 2` of Corollary 27 of v151, not by the route of v150.

[formalises: v150 Theorem 145] -/
theorem theorem145 (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) :
    ruleB 0 ℓ (psiV (((sU ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧
      ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 1) =
        𝓛 (NminusG 2 3 (5 - 2 * ℓ)) ∧
      ruleA 0 ℓ (phiV ((((sU : (K⸨X⸩)ˣ) ^ 2)⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) 0) =
        𝓛 (NminusG 2 1 (5 - 2 * ℓ)) := by
  have h := (corollary27 (K := K) h2 0 ℓ hℓ1 hℓ).1
  simpa using h

/-- **Corollary 26 (a)** (v150): Observation M11 for `k = 2`: `R_{2,ℓ} = T_{2,ℓ} = −𝒩⁻_{(5,β)}`
and `R^{(3)}_{2,ℓ} = T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}`, `β = 5 − 2ℓ`.

Scope: as `corollary27` (b) at `k = 2`: `R_{2,ℓ}` is `ruleB 0 ℓ 1`, `R^{(3)}_{2,ℓ}` is `R3 0 ℓ`;
`T_{2,ℓ}`, `T^{(3)}_{2,ℓ}` are written as the cone sums they are by §0.8 of the theorems document.

[formalises: v150 Corollary 26 (a)] -/
theorem corollary26_a (h2 : (2 : K) ≠ 0) (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) :
    ruleB 0 ℓ 1 = -𝓛 (NminusG 2 5 (5 - 2 * ℓ)) ∧ R3 0 ℓ = 𝓛 (NminusG 2 1 (5 - 2 * ℓ)) := by
  have h := (corollary27 (K := K) h2 0 ℓ hℓ1 hℓ).2.1
  simpa using h

/-- **Corollary 26 (c)** (v150): Observation M30 (a) of v144 for `k = 2`:
`Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(7−2r,β)}` for `r = 1, 2, 3`, `β = 5 − 2ℓ`.

Scope: as `theorem146` at `k = 2`: in `K((s))`, `K` a field with `2 ≠ 0`, `C_{ℓ,ρ}` as `Cm`,
`𝔑_{r,ρ}` as `frakN`, `𝒩⁻` as `NminusG`; `Q^{(r−1)/2} = s^{r−1}`. Proved as the case `k = 2` of
Theorem 146, not through Corollary 22 of v145.

[formalises: v150 Corollary 26 (c)] -/
theorem corollary26_c (h2 : (2 : K) ≠ 0) (ℓ r : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 2) (hr1 : 1 ≤ r)
    (hr : r ≤ 3) :
    ∑ ρ ∈ Icc (1 : ℕ) 2, 𝓛 (Cm 2 ℓ ρ) * frakN 2 r ρ =
      -𝓛 (X ^ (r - 1) * NminusG 2 (7 - 2 * r) (5 - 2 * ℓ)) := by
  have h := theorem146 (K := K) h2 2 ℓ r hℓ1 hℓ hr1 hr
  simpa using h

/-- **Observation M34 (a)** (v148): for every `κ ≥ 0`,
`u_{−κ} = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)]`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `u_{−κ}` is `uK κ`, `L(sz)` is
`Lsz`. This is Theorem 144 of v149 (`theorem144`), the first of the two forms; (a) with both
forms is `kf_M34_a` in `K148M34.lean`, which carries the tag. -/
theorem observationM34_a (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    (uK κ : K⟦X⟧) = -(C (2⁻¹ : K) * (X ^ κ * CT (Θ * (E * (H κ * Lsz))))) := by
  rw [(theorem144 h2 κ).1, (theorem144 h2 κ).2]

/-- **Observation M33** (v147): `u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)] = 2u_{−κ} + π_κ`
for every `κ`, with `π₂ = 3Q²`, `π₃ = 5Q³ + 2Q⁴`, `π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶`; in particular
`CT[½ΘES] = −2P₁`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `S` is `km_S`, `π_κ` is `km_π κ`
(defined by the recurrence of the text), `P₁ = 𝒩⁻_{(3,1)}` (`Nminus 3 1`). From Theorem 149 of
v154 (`theorem149`). The whole observation (integer coefficients, `π_κ(1) = 2^κ − 1` and the
case `κ = 1` added) is `kf_observationM33` in `K147M33.lean`, which carries the tag. -/
theorem observationM33 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, C (2⁻¹ : K) * (X ^ κ * CT (Θ * (H κ * (E * km_S)))) =
      2 * uK κ + (km_π κ : K⟦X⟧)) ∧
    (km_π 2 : K⟦X⟧) = 3 * X ^ 4 ∧ (km_π 3 : K⟦X⟧) = 5 * X ^ 6 + 2 * X ^ 8 ∧
    (km_π 4 : K⟦X⟧) = 7 * X ^ 8 + 3 * X ^ 10 + 5 * X ^ 12 ∧
    C (2⁻¹ : K) * CT (Θ * (H 0 * (E * km_S))) = -2 * Nminus 3 1 := by
  refine ⟨theorem149 h2, ?_, ?_, ?_, ?_⟩
  · simp [km_π, km_h]; ring
  · simp [km_π, km_h, sum_range_succ]; ring
  · simp [km_π, km_h, sum_range_succ]; ring
  · have h := theorem149 (K := K) h2 0
    rw [pow_zero, one_mul] at h
    rw [h]; simp [uK, km_π]

end MockTheta.V152
