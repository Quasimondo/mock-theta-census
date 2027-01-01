module

public import MockTheta.Corollary63
public import MockTheta.Theorem209
public import MockTheta.Corollary57
import Mathlib.Tactic

/-!
# v198 Corollary 59, v199 Corollaries 60 and 61

In `K[[s]]` and `K((s))`, `Q = s²`:

* Corollary 59 (v198): Observation M79 (`ỹ_κ = −Q^κ𝒜_{−κ}`, that is `V_{−κ} = −½ỹ_κ`) holds if and
  only if (R) `ỹ_{κ+2} = (Q² + Q^{κ+2})ỹ_κ + 2Q^{κ+2}` for every `κ` and (H)
  `𝒩⁻_{(2,1)} = σ*(Q²)`, `𝒩⁻_{(0,1)} = σ(−Q)` for `(p, P) = (4, 3)`. The proof of v198: Lemma
  P209 (i) of v196 (`lemmaP209_i`), the values `𝒜₀`, `𝒜₋₁` (Corollary 57 (a) of v196), and
  `ỹ₀ = 𝒩⁻_{(2,1)}`, `ỹ₁ = Q·𝒩⁻_{(0,1)}` (`ytG_cone`, Lemma P211). No `2 ≠ 0` is needed.
* Corollary 60 (v199): the sequence `W` built from the two cone sums of `(4, 3)` and the
  recurrence gives the row sums and the rules of `F₂`, `F₄` for every `k`. Here `W = V`
  (`rk_W60_eq`, by Corollary 62 of v200 and Lemma P209 (i)), and the statement is that of
  Corollary 63 of v200 (`corollary63_whole`).
* Corollary 61 (v199): (i) (H), (ii) Observation M78 at `k = 1`, (iii) Observation M79 are
  equivalent, and each implies Observation M78 for every `k`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.Paths

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

lemma rk_Acal_rec (κ : ℕ) : (Acal (-((κ + 2 : ℕ) : ℤ)) : K⟦X⟧) =
    (1 + X ^ (2 * κ)) * Acal (-(κ : ℤ)) - 2 := by
  rw [show -((κ + 2 : ℕ) : ℤ) = -(κ : ℤ) - 2 by push_cast; ring, lemmaP209_i]

/-- Observation M79 of v198 in the form `ỹ_κ = −Q^κ𝒜_{−κ}`. -/
def rk_M79 (K : Type*) [Field K] : Prop :=
  ∀ κ : ℕ, (ytG γt κ : K⟦X⟧) = -(X ^ (2 * κ) * Acal (-(κ : ℤ)))

/-- (R) of v198: `ỹ_{κ+2} = (Q² + Q^{κ+2})ỹ_κ + 2Q^{κ+2}`. -/
def rk_R59 (K : Type*) [Field K] : Prop :=
  ∀ κ : ℕ, (ytG γt (κ + 2) : K⟦X⟧) = (X ^ 4 + X ^ (2 * (κ + 2))) * ytG γt κ + 2 * X ^ (2 * (κ + 2))

/-- (H) of v198: `𝒩⁻_{(2,1)} = σ*(Q²)` and `𝒩⁻_{(0,1)} = σ(−Q)` for `(p, P) = (4, 3)`. -/
def rk_H59 (K : Type*) [Field K] : Prop :=
  (Nminus2 2 : K⟦X⟧) = sigmaStar (X ^ 4) ∧ (Nminus2 0 : K⟦X⟧) = sigmaQ (-X ^ 2)

/-- **Corollary 59** (v198): Observation M79 holds if and only if (R) and (H) hold.

[formalises: v198 Corollary 59]

Scope: in `K[[s]]` (`K` any field), `Q = s²`; Observation M79 as `ỹ_κ = −Q^κ𝒜_{−κ}` (`rk_M79`,
equivalent to `V_{−κ} = −½ỹ_κ` with `V_{−κ} = ½Q^κ𝒜_{−κ}`), `ỹ_κ = ytG γt κ`, (R) `rk_R59`,
(H) `rk_H59` (`σ*(q) = sigmaStar q`, `σ(q) = sigmaQ q`, the cone sums `Nminus2`). (R) is
Theorem 209 of v199 and (H) Corollary 62 of v200, so all three hold (`theorem211`). -/
theorem corollary59 : rk_M79 K ↔ rk_R59 K ∧ rk_H59 K := by
  have hc := ytG_cone (K := K)
  constructor
  · intro M
    refine ⟨fun κ ↦ ?_, ?_, ?_⟩
    · rw [M (κ + 2), M κ, rk_Acal_rec]; ring
    · have := M 0
      simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, neg_zero, Acal_zero, neg_neg] at this
      rw [← hc.1, this]
    · have := M 1
      simp only [mul_one, Nat.cast_one, Acal_neg_one, mul_neg, neg_neg] at this
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
      rw [← hc.2, this]
  · rintro ⟨R, H0, H1⟩
    have key : ∀ κ : ℕ, (ytG γt κ : K⟦X⟧) = -(X ^ (2 * κ) * Acal (-(κ : ℤ))) ∧
        (ytG γt (κ + 1) : K⟦X⟧) = -(X ^ (2 * (κ + 1)) * Acal (-((κ + 1 : ℕ) : ℤ))) := by
      intro κ
      induction κ with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, neg_zero, Acal_zero, neg_neg]
          rw [hc.1, H0]
        · simp only [zero_add, mul_one, Nat.cast_one, Acal_neg_one, mul_neg, neg_neg]
          rw [hc.2, H1]
      | succ κ ih =>
        refine ⟨ih.2, ?_⟩
        rw [show κ + 1 + 1 = κ + 2 by ring, R κ, ih.1, rk_Acal_rec]
        ring
    exact fun κ ↦ (key κ).1

/-- **Observation M79** (v198; proved in v200, Theorem 211 there): `V_{−κ} = −½·ỹ_κ`,
`ỹ_κ = Q^{κ/2}·CT[Θ·E·H_κ·L̃(sz)]`, for every `κ ≥ 0`.

[formalises: v198 Observation M79]

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, in `K[[s]]`; `V_{−κ} = ½Q^κ𝒜_{−κ}` (`uV`), `ỹ_κ =
ytG γt κ`; both forms (`rk_M79`, `ỹ_κ = −Q^κ𝒜_{−κ}`). The proof is Theorem 211 of v200
(`theorem211`). -/
theorem observationM79 (h2 : (2 : K) ≠ 0) :
    rk_M79 K ∧ ∀ κ : ℕ, (uV κ : K⟦X⟧) = -(C (2⁻¹ : K) * ytG γt κ) :=
  ⟨theorem211 h2, uV_eq_ytG h2⟩

/-! ## Corollary 60 -/

/-- `W₀ = −½𝒩⁻_{(2,1)}`, `W₋₁ = −½Q·𝒩⁻_{(0,1)}` (the cone sums of `(4, 3)`) and
`W_{−κ−2} = (Q² + Q^{κ+2})·W_{−κ} − Q^{κ+2}`; `rk_W60 κ = W_{−κ}`. -/
noncomputable def rk_W60 : ℕ → K⟦X⟧
  | 0 => -(C (2⁻¹ : K) * Nminus2 2)
  | 1 => -(C (2⁻¹ : K) * (X ^ 2 * Nminus2 0))
  | κ + 2 => (X ^ 4 + X ^ (2 * (κ + 2))) * rk_W60 κ - X ^ (2 * (κ + 2))

/-- `W = V`: both satisfy the recurrence, with the same two first terms (Corollary 62 of v200). -/
lemma rk_W60_eq (h2 : (2 : K) ≠ 0) (κ : ℕ) : rk_W60 (K := K) κ = uV κ := by
  have hC := two_mul_C_inv (K := K) h2
  obtain ⟨H0, H1⟩ := corollary62 (K := K) h2
  have key : ∀ κ : ℕ, rk_W60 (K := K) κ = uV κ ∧ rk_W60 (K := K) (κ + 1) = uV (κ + 1) := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [rk_W60, uV, mul_zero, pow_zero, one_mul, Nat.cast_zero, neg_zero, Acal_zero,
          H0]
        ring
      · simp only [rk_W60, uV, zero_add, mul_one, Nat.cast_one, Acal_neg_one, H1]
        ring
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      rw [show κ + 1 + 1 = κ + 2 by ring, rk_W60, ih.1, uV, uV, rk_Acal_rec]
      linear_combination (X : K⟦X⟧) ^ (2 * (κ + 2)) * hC
  exact (key κ).1

/-- The terms of `𝔑_{r,ρ}[W]`. -/
noncomputable def rk_frakTW (k : ℕ) (r ρ : ℤ) (κ : ℕ) : K⸨X⸩ :=
  sL ^ ((((κ : ℤ) ^ 2 - 2 * κ - (ρ - r) ^ 2) / 2)) * Xt k κ r ρ * 𝓛 (rk_W60 κ) * 𝓛 (Pinv κ)

/-- `𝔑_{r,ρ}[W] = Σ_κ Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·W_{−κ}/(Q)_κ`. -/
noncomputable def rk_frakNW (k : ℕ) (r ρ : ℤ) : K⸨X⸩ := ∑' κ : ℕ, rk_frakTW k r ρ κ

/-- The lattice values `W` on `ℤ` (`0` at `j > 0`, which the rules do not read). -/
noncomputable def rk_uWZ (j : ℤ) : K⸨X⸩ := if j ≤ 0 then 𝓛 (rk_W60 (-j).toNat) else 0

lemma rk_frakNW_eq (h2 : (2 : K) ≠ 0) (k : ℕ) (r ρ : ℤ) :
    rk_frakNW (K := K) k r ρ = frakNV k r ρ := by
  simp only [rk_frakNW, rk_frakTW, frakNV, frakTV, rk_W60_eq h2]

lemma rk_uWZ_eq (h2 : (2 : K) ≠ 0) : rk_uWZ (K := K) = uVZ := by
  funext j; simp only [rk_uWZ, uVZ, rk_W60_eq h2]

/-- **Corollary 60** (v199): with `W₀ = −½𝒩⁻_{(2,1)}`, `W₋₁ = −½Q·𝒩⁻_{(0,1)}` (cone sums of
`(4, 3)`) and `W_{−κ−2} = (Q² + Q^{κ+2})·W_{−κ} − Q^{κ+2}`: for every `k ≥ 1`, `1 ≤ ℓ ≤ k`,
`1 ≤ r ≤ k + 1`, `Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[W] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r, β)}`, the cone sums of
`(2k + 2, 2k + 1)`; and the rows `r = 1`, `r = k + 1` are the rules of `F₂`, `F₄` with `W` in
place of the lattice values.

[formalises: v199 Corollary 60]

Scope: `K` a field with `2 ≠ 0`, `Q = s²`, in `K((s))`; `W_{−κ} = rk_W60 κ`, `𝔑_{r,ρ}[W] =
rk_frakNW`, the rules `ruleBg`, `ruleAg` of `Corollary63.lean` with the values `rk_uWZ`, for
`k = K' + 2 ≥ 2` (at `k = 1` the rules are `W₀` and `−2Q⁻¹W₋₁`). The proof is not v199's: it
shows `W = V` (`rk_W60_eq`, from Corollary 62 of v200) and uses `corollary63_whole`. -/
theorem corollary60 (h2 : (2 : K) ≠ 0) :
    (𝓛 (rk_W60 0) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) ∧
      -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (rk_W60 1) = 𝓛 (NminusS 1 0 1)) ∧
    (∀ K' ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      ruleBg rk_uWZ K' ℓ 1 = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ))
        (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      2 * ruleAg rk_uWZ K' ℓ (LaurentPolynomial.T 1) =
        𝓛 (NminusS (K' + 2) 0 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    ∀ k ℓ r : ℕ, 1 ≤ ℓ → ℓ ≤ k → 1 ≤ r → r ≤ k + 1 →
      ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * rk_frakNW k r ρ =
        -𝓛 (C (2⁻¹ : K) * (X ^ (r - 1) * NminusS k (2 * k + 2 - 2 * r) (2 * k + 1 - 2 * ℓ))) := by
  simp only [rk_W60_eq h2, rk_uWZ_eq h2, rk_frakNW_eq h2]
  exact corollary63_whole h2

/-! ## Corollary 61 -/

/-- Observation M78 of v196 at `k = 1`: the rules of `F₂(1, 1)` and `F₄(1, 1)`, `V₀` and
`−2Q⁻¹V₋₁`, are `−½𝒩⁻_{(2,1)}` and `𝒩⁻_{(0,1)}`. -/
def rk_M78one : Prop :=
  𝓛 (uV 0) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) ∧
    -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = 𝓛 (NminusS 1 0 1)

/-- Observation M78 of v196 for every `k` (with the row sums of Theorem 208 of v198), the statement
of `corollary63_whole`. -/
def rk_M78all : Prop :=
    (𝓛 (uV 0) = -𝓛 (C (2⁻¹ : K) * NminusS 1 2 1) ∧
      -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = 𝓛 (NminusS 1 0 1)) ∧
    (∀ K' ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ K' + 2 →
      ruleF2 K' ℓ = -𝓛 (C (2⁻¹ : K) * NminusS (K' + 2) (2 * ((K' + 2 : ℕ) : ℤ))
        (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ)) ∧
      ruleF4 K' ℓ = 𝓛 (NminusS (K' + 2) 0 (2 * ((K' + 2 : ℕ) : ℤ) + 1 - 2 * ℓ))) ∧
    ∀ k ℓ r : ℕ, 1 ≤ ℓ → ℓ ≤ k → 1 ≤ r → r ≤ k + 1 →
      ∑ ρ ∈ Icc 1 k, 𝓛 (Cm k ℓ ρ) * frakNV k r ρ =
        -𝓛 (C (2⁻¹ : K) * (X ^ (r - 1) * NminusS k (2 * k + 2 - 2 * r) (2 * k + 1 - 2 * ℓ)))

lemma rk_H_iff_M78one (h2 : (2 : K) ≠ 0) : rk_H59 K ↔ rk_M78one (K := K) := by
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have hC0 : (C (2⁻¹ : K) : K⟦X⟧) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (C_injective)]; exact inv_ne_zero h2
  have hC := two_mul_C_inv (K := K) h2
  have hs : (sL : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero 2 sL_ne_zero
  have u0 : (uV 0 : K⟦X⟧) = -(C (2⁻¹ : K) * sigmaStar (X ^ 4)) := by
    simp only [uV, mul_zero, pow_zero, one_mul, Nat.cast_zero, neg_zero, Acal_zero]; ring
  have u1 : -2 * ((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1) = 𝓛 (sigmaQ (-X ^ 2)) := by
    have e : (-2 * uV 1 : K⟦X⟧) = X ^ 2 * sigmaQ (-X ^ 2) := by
      simp only [uV, mul_one, Nat.cast_one, Acal_neg_one]
      linear_combination (X ^ 2 * sigmaQ (-X ^ 2)) * hC
    have e' := congrArg 𝓛 e
    rw [map_mul, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_neg,
      map_ofNat] at e'
    rw [mul_assoc, show -2 * (((sL : K⸨X⸩) ^ 2)⁻¹ * 𝓛 (uV 1)) =
      ((sL : K⸨X⸩) ^ 2)⁻¹ * (-2 * 𝓛 (uV 1)) by ring, e', ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  rw [rk_M78one, rk_H59, u0, u1, NminusS_one, NminusS_one, map_neg, neg_inj]
  constructor
  · rintro ⟨a, b⟩; rw [a, b]; exact ⟨rfl, rfl⟩
  · rintro ⟨a, b⟩
    refine ⟨(mul_left_cancel₀ hC0 (hinj a)).symm, (hinj b).symm⟩

/-- **Corollary 61** (v199): (i) (H), (ii) Observation M78 of v196 at `k = 1` and (iii)
Observation M79 of v198 are equivalent; each implies Observation M78 for every `k`.

[formalises: v199 Corollary 61]

Scope: `K` a field with `2 ≠ 0`, `Q = s²`; (i) `rk_H59`, (ii) `rk_M78one` (the rules at `k = 1`,
`V₀` and `−2Q⁻¹V₋₁`, in `K((s))`), (iii) `rk_M79`; (i) ⟺ (iii) by Corollary 59 and Theorem 209
of v199 (`corollary59`, `theorem209`), (i) ⟺ (ii) by `V₀ = −½σ*(Q²)`, `V₋₁ = −½Q·σ(−Q)`.
Observation M78 for every `k` is `rk_M78all`, which is Corollary 63 of v200 (`corollary63_whole`,
proved without (i)), so the last implication is that theorem. -/
theorem corollary61 (h2 : (2 : K) ≠ 0) :
    (rk_H59 K ↔ rk_M78one (K := K)) ∧ (rk_H59 K ↔ rk_M79 K) ∧
    (rk_H59 K → rk_M78all (K := K)) ∧ (rk_M78one (K := K) → rk_M78all (K := K)) ∧
    (rk_M79 K → rk_M78all (K := K)) := by
  have hall : rk_M78all (K := K) := corollary63_whole h2
  refine ⟨rk_H_iff_M78one h2, ?_, fun _ ↦ hall, fun _ ↦ hall, fun _ ↦ hall⟩
  rw [corollary59]
  exact ⟨fun h ↦ ⟨fun κ ↦ theorem209 κ, h⟩, fun h ↦ h.2⟩

end MockTheta.V152
