module

public import MockTheta.K145Misc
public import MockTheta.BlrRadialCone
import Mathlib.Tactic

/-!
# v147 Observation M33 as a whole

The clauses of Observation M33 that `observationM33` (`K145Misc.lean`) leaves out: `u′_{−κ}` has
integer coefficients, `π_κ(1) = 2^κ − 1`, and the case `κ = 1`,
`s·CT[½ΘES(z + z⁻¹)] = 2u₋₁ + Q = −2QP₃ + Q`.
-/

open Finset PowerSeries
open scoped QTheory PowerSeries.DiscreteTopology

@[expose] public section

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS MockTheta.KM MockTheta.BlrRoots MockTheta.BlrRadial

variable {K : Type*} [Field K]

/-- `f ∈ K[[s]]` has integer coefficients: it is the image of a series in `ℤ[[s]]`. -/
def kf_IsZ (f : K⟦X⟧) : Prop := ∃ g : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom K) g = f

lemma kf_IsZ_add {f g : K⟦X⟧} (hf : kf_IsZ f) (hg : kf_IsZ g) : kf_IsZ (f + g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a + b, map_add _ _ _⟩

lemma kf_IsZ_mul {f g : K⟦X⟧} (hf : kf_IsZ f) (hg : kf_IsZ g) : kf_IsZ (f * g) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a * b, map_mul _ _ _⟩

lemma kf_IsZ_neg {f : K⟦X⟧} (hf : kf_IsZ f) : kf_IsZ (-f) := by
  obtain ⟨a, rfl⟩ := hf; exact ⟨-a, map_neg _ _⟩

lemma kf_IsZ_X_pow (n : ℕ) : kf_IsZ (X ^ n : K⟦X⟧) := ⟨X ^ n, by simp⟩

lemma kf_IsZ_int (m : ℤ) : kf_IsZ (m : K⟦X⟧) := ⟨m, by simp⟩

/-- The ring map `ℤ[s] → K[[s]]`. -/
noncomputable def kf_φ : Polynomial ℤ →+* K⟦X⟧ :=
  (PowerSeries.map (Int.castRingHom K)).comp (Polynomial.coeToPowerSeries.ringHom)

lemma kf_φ_X : kf_φ (K := K) Polynomial.X = X := by simp [kf_φ]

lemma kf_IsZ_φ (p : Polynomial ℤ) : kf_IsZ (kf_φ (K := K) p) := ⟨p, rfl⟩

/-- `𝔖_c` (`bld_Sf`) has integer coefficients. -/
lemma kf_IsZ_Sf (c : ℕ) : kf_IsZ (bld_Sf K c) := by
  set t : ℕ → ℤ⟦X⟧ := fun n ↦
    (X : ℤ⟦X⟧) ^ (2 * (n + 1)) * ((X ^ 2 : ℤ⟦X⟧); X ^ 2)_n * blc_h (X ^ 2) (n + c) with ht
  have hs : Summable t := by
    have := PowerSeries.DiscreteTopology.summable_mul_pow (R := ℤ)
      (f := fun n : ℕ ↦ (X : ℤ⟦X⟧) ^ (n + 2) * ((X ^ 2 : ℤ⟦X⟧); X ^ 2)_n *
        blc_h (X ^ 2) (n + c)) (q := X)
    refine this.congr fun n ↦ ?_
    simp only [ht]
    rw [show 2 * (n + 1) = (n + 2) + n by ring, pow_add]
    ring
  refine ⟨∑' n, t n, ?_⟩
  rw [hs.map_tsum _ PowerSeries.DiscreteTopology.continuous_map, bld_Sf]
  congr 1
  funext n
  simp only [ht, map_mul, map_pow, map_X, map_qPochhammer, blc_h, blc_H, map_sum, map_qChoose,
    map_one]

/-- `2u_{−κ}` has integer coefficients. -/
lemma kf_IsZ_two_uK (h2 : (2 : K) ≠ 0) (κ : ℕ) : kf_IsZ (2 * uK κ : K⟦X⟧) := by
  obtain ⟨b0, b1⟩ := corollary58_b (K := K) h2
  induction κ using Nat.twoStepInduction with
  | zero =>
    rw [show (2 * uK 0 : K⟦X⟧) = bld_Sf K 0 by rw [uK]; linear_combination -b0]
    exact kf_IsZ_Sf 0
  | one =>
    rw [show (2 * uK 1 : K⟦X⟧) = X ^ 2 * bld_Sf K 1 + X ^ 2 * ((-1 : ℤ) : K⟦X⟧) by
      rw [uK]; push_cast; linear_combination -X ^ 2 * b1]
    exact kf_IsZ_add (kf_IsZ_mul (kf_IsZ_X_pow 2) (kf_IsZ_Sf 1))
      (kf_IsZ_mul (kf_IsZ_X_pow 2) (kf_IsZ_int _))
  | more κ ih1 ih2 =>
    rw [show (2 * uK (κ + 2) : K⟦X⟧) = X ^ (2 * (κ + 2)) * (2 * uK κ + ((-2 : ℤ) : K⟦X⟧)) +
        X ^ 2 * (2 * uK (κ + 1)) by
      rw [show (uK (κ + 2) : K⟦X⟧) = X ^ (2 * (κ + 2)) * (uK κ - 1) + X ^ 2 * uK (κ + 1)
        from rfl]
      push_cast; ring]
    exact kf_IsZ_add (kf_IsZ_mul (kf_IsZ_X_pow _) (kf_IsZ_add ih1 (kf_IsZ_int _)))
      (kf_IsZ_mul (kf_IsZ_X_pow _) ih2)

/-! ## `π_κ` as a polynomial over `ℤ` -/

/-- `Σ_m [κ; m]Qᵐ` over `ℤ[s]`. -/
noncomputable def kf_hP (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ range (m + 1), qChoose (Polynomial.X ^ 2 : Polynomial ℤ) m j * Polynomial.X ^ (2 * j)

/-- `π_κ` over `ℤ[s]`: `π₀ = 0`, `π₁ = Q`,
`π_{κ+2} = Q^{κ+2}π_κ + Qπ_{κ+1} + Q^{κ+2}(1 + Σ_m [κ; m]Qᵐ)`. -/
noncomputable def kf_πP : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => Polynomial.X ^ 2
  | κ + 2 => Polynomial.X ^ (2 * (κ + 2)) * kf_πP κ + Polynomial.X ^ 2 * kf_πP (κ + 1) +
      Polynomial.X ^ (2 * (κ + 2)) * (1 + kf_hP κ)

lemma kf_φ_hP (m : ℕ) : kf_φ (K := K) (kf_hP m) = km_h m := by
  simp only [kf_hP, km_h, map_sum, map_mul, map_pow, map_qChoose, kf_φ_X]

lemma kf_φ_πP (κ : ℕ) : kf_φ (K := K) (kf_πP κ) = km_π κ := by
  induction κ using Nat.twoStepInduction with
  | zero => simp [kf_πP, km_π]
  | one => simp [kf_πP, km_π, kf_φ_X]
  | more κ ih1 ih2 =>
    rw [kf_πP, km_π]
    simp only [map_add, map_mul, map_pow, map_one, kf_φ_X, kf_φ_hP, ih1, ih2]

lemma kf_qChoose_one (m j : ℕ) : qChoose (1 : ℤ) m j = (m.choose j : ℤ) := by
  induction m generalizing j with
  | zero => cases j <;> simp [qChoose]
  | succ m ih => cases j <;> simp [qChoose, ih, Nat.choose_succ_succ]

lemma kf_hP_one (m : ℕ) : (kf_hP m).eval 1 = 2 ^ m := by
  have : ∀ j, (qChoose (Polynomial.X ^ 2 : Polynomial ℤ) m j).eval 1 = (m.choose j : ℤ) :=
    fun j ↦ by
      rw [← Polynomial.coe_evalRingHom, map_qChoose]
      simp [kf_qChoose_one]
  rw [kf_hP, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, mul_one,
    this]
  exact_mod_cast Nat.sum_range_choose m

/-- `π_κ(1) = 2^κ − 1`. -/
lemma kf_πP_one (κ : ℕ) : (kf_πP κ).eval 1 = 2 ^ κ - 1 := by
  induction κ using Nat.twoStepInduction with
  | zero => simp [kf_πP]
  | one => simp [kf_πP]
  | more κ ih1 ih2 =>
    simp only [kf_πP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_one, kf_hP_one, ih1, ih2]
    ring

/-- `H₁(z) = z + z⁻¹`. -/
lemma kf_H_one : (H 1 : ZR K) = z 1 + z (-1) := by
  simp [H, sum_range_succ, qChoose]

/-- **Observation M33** (v147), all of it: `u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)]` is a power
series with integer coefficients and `u′_{−κ} = 2u_{−κ} + π_κ` for every `κ`, with `π_κ` given by
the recurrence; `π₂ = 3Q²`, `π₃ = 5Q³ + 2Q⁴`, `π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶`; `π_κ(1) = 2^κ − 1`; in
particular `CT[½ΘES] = 2u₀ = −2P₁` and `s·CT[½ΘES·(z + z⁻¹)] = 2u₋₁ + Q = −2Q·P₃ + Q`.

Scope: in `K[z, z⁻¹][[s]]`, `Q = s²`, `K` a field with `2 ≠ 0`; `S` is `km_S`, `π_κ` is `km_π κ`,
which is the image of the polynomial `kf_πP κ ∈ ℤ[s]` (so `π_κ(1)` is the value of that polynomial
at `s = 1`); "integer coefficients" is: the image of a series in `ℤ[[s]]` (`kf_IsZ`), as a power
series in `s` (that only even powers occur is not stated); `P₁ = 𝒩⁻_{(3,1)}` (`Nminus 3 1`),
`P₃ = 𝒩⁻_{(1,1)}` (`Nminus 1 1`). From Theorem 149 of v154 (`theorem149`) and Corollary 58 (b)
of v197 (`corollary58_b`, for the integer coefficients of `2u_{−κ}`).

[formalises: v147 Observation M33 (integer coefficients in s; only powers of Q = s² not stated)] -/
theorem kf_observationM33 (h2 : (2 : K) ≠ 0) :
    (∀ κ : ℕ, kf_IsZ (C (2⁻¹ : K) * (X ^ κ * CT (Θ * (H κ * (E * km_S))))) ∧
      C (2⁻¹ : K) * (X ^ κ * CT (Θ * (H κ * (E * km_S)))) = 2 * uK κ + (km_π κ : K⟦X⟧)) ∧
    (km_π 2 : K⟦X⟧) = 3 * X ^ 4 ∧ (km_π 3 : K⟦X⟧) = 5 * X ^ 6 + 2 * X ^ 8 ∧
    (km_π 4 : K⟦X⟧) = 7 * X ^ 8 + 3 * X ^ 10 + 5 * X ^ 12 ∧
    (∀ κ : ℕ, kf_φ (kf_πP κ) = (km_π κ : K⟦X⟧) ∧ (kf_πP κ).eval 1 = 2 ^ κ - 1) ∧
    C (2⁻¹ : K) * CT (Θ * (H 0 * (E * km_S))) = 2 * uK 0 ∧
    C (2⁻¹ : K) * CT (Θ * (H 0 * (E * km_S))) = -2 * Nminus 3 1 ∧
    (H 1 : ZR K) = z 1 + z (-1) ∧
    C (2⁻¹ : K) * (X * CT (Θ * (H 1 * (E * km_S)))) = 2 * uK 1 + X ^ 2 ∧
    C (2⁻¹ : K) * (X * CT (Θ * (H 1 * (E * km_S)))) = -2 * X ^ 2 * Nminus 1 1 + X ^ 2 := by
  obtain ⟨h, h₂, h₃, h₄, h₀⟩ := observationM33 (K := K) h2
  have e1 := theorem149 (K := K) h2 1
  rw [pow_one] at e1
  have e0 := theorem149 (K := K) h2 0
  rw [pow_zero, one_mul] at e0
  refine ⟨fun κ ↦ ⟨?_, h κ⟩, h₂, h₃, h₄, fun κ ↦ ⟨kf_φ_πP κ, kf_πP_one κ⟩, ?_, h₀, kf_H_one,
    ?_, ?_⟩
  · rw [h κ, ← kf_φ_πP]
    exact kf_IsZ_add (kf_IsZ_two_uK h2 κ) (kf_IsZ_φ _)
  · rw [e0]; simp [km_π]
  · rw [e1]; simp [km_π]
  · rw [e1]; simp [km_π, uK]; ring

end MockTheta.V152
