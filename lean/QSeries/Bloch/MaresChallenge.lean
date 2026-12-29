module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# The statements of Mares' degree-three Ramakrishnan theorem, as hypotheses

The definitions of this file are copied from `Challenge.lean` of B. Mares,
*degree-three-ramakrishnan* (https://github.com/maresb/degree-three-ramakrishnan, commit
`d623bac`), the Lean companion of hexagon:2612.03158, *A Lean-verified proof of Ramakrishnan's
conjecture in degree 3*. That file is licensed under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0); this file, as a derivative of it, is distributed
under the same licence. Changes: the namespace `Ramakrishnan` is `QSeries.Bloch`; one line is
broken at 100 characters; the four placeholder proofs of the original theorems are replaced by the
`Prop`s `MaresTheorem1` (`regulator_injective_transcendental`), `MaresCorollary2`
(`algebraic_combination_iff`), `MaresBorel` (`borel_volume_detection`) and `MaresVolumeEq`
(`volume_eq`), whose bodies are the statements of the original theorems, unchanged. Their proofs
(`Solution.lean` of that repository, checked there and by the Palomar registry) are **not**
imported or reproduced here: results that use them take the `Prop` as an explicit hypothesis.

Original module docstring (abridged): let `K` be an algebraic extension of `ℚ` and
`s : K →+* ℂ` an embedding. The dilogarithm gives a regulator `reg : B(K)_ℚ → ℂ / ℚ` on the
rational Bloch group of `K`; `regulator_injective_transcendental` says that `reg` is injective,
and every complex number that represents `reg β` is transcendental when `β ≠ 0`. Conventions:
all logarithms are principal.

Consequences (one-point cycles, injectivity of `oneWedgeNegTwo`, transcendence of the
representatives given `MaresTheorem1`) are in `QSeries.Bloch.MaresCycle`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace QSeries.Bloch

/-! ## The dilogarithm, the Rogers dilogarithm and the Bloch–Wigner function -/

/-- The dilogarithm `Li₂(z) = -∫₀¹ log(1 - tz) / t dt`, with the integral along the straight
path from `0` to `z` and the principal logarithm. It is `∑ zⁿ / n²` for `|z| ≤ 1`. -/
def complexLi2 (z : ℂ) : ℂ :=
  -(∫ t : ℝ in (0 : ℝ)..1, Complex.log (1 - (t : ℂ) * z) / (t : ℂ))

/-- The Rogers dilogarithm `Li₂(z) + log(z) log(1 - z) / 2`. -/
def complexRogers (z : ℂ) : ℂ :=
  complexLi2 z + Complex.log z * Complex.log (1 - z) / 2

/-- The Bloch–Wigner function `D(z) = Im Li₂(z) + log|z| arg(1 - z)`. For `z` in the upper half
plane it is the volume of the ideal hyperbolic tetrahedron with cross-ratio `z`. -/
def blochWigner (z : ℂ) : ℝ :=
  (complexLi2 z).im + Real.log ‖z‖ * Complex.arg (1 - z)

/-! ## The rational Bloch group -/

/-- The set `K \ {0, 1}`. -/
abbrev Punc (K : Type*) [Field K] := {z : K // z ≠ 0 ∧ z ≠ 1}

/-- Formal `ℚ`-linear combinations of points `[z]` with `z ∈ K \ {0, 1}`. -/
abbrev PreBloch (K : Type*) [Field K] := Punc K →₀ ℚ

/-- The class `1 ⊗ u` of a unit `u` in `ℚ ⊗_ℤ Kˣ`. The group `Kˣ` is written additively. -/
def unitTensor {K : Type*} [Field K] (u : Kˣ) : TensorProduct ℤ ℚ (Additive Kˣ) :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul u

/-- The element `z ∧ (1 - z)`, written as the antisymmetric tensor `z ⊗ (1 - z) - (1 - z) ⊗ z`.
Over `ℚ` the map `a ∧ b ↦ a ⊗ b - b ⊗ a` embeds the exterior square in the tensor square. -/
def wedgeTerm {K : Type*} [Field K] (z : Punc K) :
    TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ)) :=
  let u := unitTensor (Units.mk0 z.1 z.2.1)
  let v := unitTensor (Units.mk0 (1 - z.1) (sub_ne_zero.mpr z.2.2.symm))
  u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u

/-- The linear map with `[z] ↦ z ∧ (1 - z)`. -/
def wedgeMap (K : Type*) [Field K] :
    PreBloch K →ₗ[ℚ]
      TensorProduct ℚ (TensorProduct ℤ ℚ (Additive Kˣ)) (TensorProduct ℤ ℚ (Additive Kˣ)) :=
  Finsupp.linearCombination ℚ (wedgeTerm (K := K))

/-- The combinations `∑ nᵢ [zᵢ]` with `∑ nᵢ zᵢ ∧ (1 - zᵢ) = 0`. -/
def BlochCycle (K : Type*) [Field K] : Submodule ℚ (PreBloch K) :=
  LinearMap.ker (wedgeMap K)

/-- The point `y / x` of `K \ {0, 1}`, for `x ≠ y`. -/
def puncDiv {K : Type*} [Field K] {x y : Punc K} (hxy : x.1 ≠ y.1) : Punc K :=
  ⟨y.1 / x.1, div_ne_zero y.2.1 x.2.1, fun h => hxy ((div_eq_one_iff_eq x.2.1).mp h).symm⟩

/-- The point `(1 - x) / (1 - y)` of `K \ {0, 1}`, for `x ≠ y`. -/
def puncOneSubDiv {K : Type*} [Field K] {x y : Punc K} (hxy : x.1 ≠ y.1) : Punc K :=
  ⟨(1 - x.1) / (1 - y.1),
    div_ne_zero (sub_ne_zero.mpr x.2.2.symm) (sub_ne_zero.mpr y.2.2.symm),
    fun h => hxy (by
      have h1 : 1 - x.1 = 1 - y.1 := (div_eq_one_iff_eq (sub_ne_zero.mpr y.2.2.symm)).mp h
      exact sub_right_injective h1)⟩

/-- The point `(1 - x⁻¹) / (1 - y⁻¹)` of `K \ {0, 1}`, for `x ≠ y`. -/
def puncInvSubDiv {K : Type*} [Field K] {x y : Punc K} (hxy : x.1 ≠ y.1) : Punc K :=
  ⟨(1 - x.1⁻¹) / (1 - y.1⁻¹),
    div_ne_zero
      (sub_ne_zero.mpr fun h => x.2.2 (inv_eq_one.mp h.symm))
      (sub_ne_zero.mpr fun h => y.2.2 (inv_eq_one.mp h.symm)),
    fun h => hxy (by
      have hy0 : 1 - y.1⁻¹ ≠ 0 := sub_ne_zero.mpr fun h1 => y.2.2 (inv_eq_one.mp h1.symm)
      have h1 : 1 - x.1⁻¹ = 1 - y.1⁻¹ := (div_eq_one_iff_eq hy0).mp h
      exact inv_injective (sub_right_injective h1))⟩

/-- The five-term relation
`[x] - [y] + [y/x] - [(1 - x⁻¹)/(1 - y⁻¹)] + [(1 - x)/(1 - y)]`, for `x ≠ y`. -/
def fiveTermElem {K : Type*} [Field K] (x y : Punc K) (hxy : x.1 ≠ y.1) : PreBloch K :=
  Finsupp.single x 1 - Finsupp.single y 1 + Finsupp.single (puncDiv hxy) 1 -
    Finsupp.single (puncInvSubDiv hxy) 1 + Finsupp.single (puncOneSubDiv hxy) 1

/-- The span of the five-term relations, as a subspace of `BlochCycle K`. Every five-term
relation lies in `BlochCycle K`, so no relation is lost. -/
def fiveTermSub (K : Type*) [Field K] : Submodule ℚ (BlochCycle K) :=
  (Submodule.span ℚ
      {β : PreBloch K | ∃ (x y : Punc K) (hxy : x.1 ≠ y.1), β = fiveTermElem x y hxy}).comap
    (BlochCycle K).subtype

/-- The rational Bloch group `B(K)_ℚ`: the combinations `∑ nᵢ [zᵢ]` with
`∑ nᵢ zᵢ ∧ (1 - zᵢ) = 0`, modulo the five-term relations. -/
abbrev BlochGroup (K : Type*) [Field K] := BlochCycle K ⧸ fiveTermSub K

/-! ## The regulator -/

/-- The `ℚ`-vector space `ℂ / ℚ`. -/
abbrev CQ := ℂ ⧸ LinearMap.range (Algebra.linearMap ℚ ℂ)

/-- The element `a ∧ b` of the exterior square of `ℂ` over `ℚ`, written as `a ⊗ b - b ⊗ a`. -/
def wedgeQ (a b : ℂ) : TensorProduct ℚ ℂ ℂ :=
  a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a

/-- The linear map `q ↦ 1 ∧ (-2q)` on `ℂ`. -/
def oneWedgeNegTwoRaw : ℂ →ₗ[ℚ] TensorProduct ℚ ℂ ℂ where
  toFun q := wedgeQ 1 (-2 * q)
  map_add' x y := by
    simp only [wedgeQ, mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
    exact add_sub_add_comm _ _ _ _
  map_smul' r x := by
    simp only [wedgeQ, RingHom.id_apply]
    have h1 : (-2 : ℂ) * (r • x) = r • (-2 * x) := by
      rw [mul_smul_comm]
    rw [h1, TensorProduct.tmul_smul, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul']

/-- The linear map `q ↦ 1 ∧ (-2q)` on `ℂ / ℚ`. It is injective, because `1 ∧ q = 0` only for
rational `q`. -/
def oneWedgeNegTwo : CQ →ₗ[ℚ] TensorProduct ℚ ℂ ℂ :=
  Submodule.liftQ (LinearMap.range (Algebra.linearMap ℚ ℂ)) oneWedgeNegTwoRaw <| by
    rintro x ⟨r, rfl⟩
    rw [LinearMap.mem_ker]
    change (1 : ℂ) ⊗ₜ[ℚ] (-2 * (r : ℂ)) - (-2 * (r : ℂ)) ⊗ₜ[ℚ] (1 : ℂ) = 0
    have hr : (-2 * (r : ℂ)) = ((-2 * r : ℚ) • (1 : ℂ)) := by
      rw [Rat.smul_def, mul_one]; push_cast; ring
    rw [hr, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]

/-- With `τ = 2πi` and the Rogers dilogarithm `R`, the element
`(log z / τ) ∧ (log(1 - z) / τ) + 1 ∧ (R(z) / (2π²))` of the exterior square of `ℂ`
(Neumann and Yang, *Bloch invariants of hyperbolic 3-manifolds*). -/
def nyWedgeGen (z : ℂ) : TensorProduct ℚ ℂ ℂ :=
  let τ : ℂ := 2 * Real.pi * Complex.I
  wedgeQ (Complex.log z / τ) (Complex.log (1 - z) / τ) +
    wedgeQ 1 (complexRogers z / (2 * (Real.pi : ℂ) ^ 2))

/-- The linear map with `[z] ↦ nyWedgeGen (s z)`, for an embedding `s` of `K` in `ℂ`. -/
def nyWedgePre {K : Type*} [Field K] (s : K →+* ℂ) :
    PreBloch K →ₗ[ℚ] TensorProduct ℚ ℂ ℂ :=
  Finsupp.linearCombination ℚ (fun z : Punc K => nyWedgeGen (s z.1))

/-- The Bloch–Wigner volume at an embedding `σ`: the linear map with `[z] ↦ D(σ z)`. -/
def bwPre {K : Type*} [Field K] (σ : K →+* ℂ) : PreBloch K →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (fun z : Punc K => blochWigner (σ z.1))

/-- The regulator `reg : B(K)_ℚ → ℂ / ℚ` at the embedding `s` and the volumes
`bwMap σ : B(K)_ℚ → ℝ` at all embeddings `σ`, given by their formulas on cycles.

The regulator of the class of `∑ nᵢ [zᵢ]` is the class of `q` with
`1 ∧ (-2q) = ∑ nᵢ ((log s(zᵢ) / τ) ∧ (log(1 - s(zᵢ)) / τ) + 1 ∧ (R(s(zᵢ)) / (2π²)))`.
When `∑ nᵢ (log s(zᵢ) / τ) ∧ (log(1 - s(zᵢ)) / τ)` is zero, this says
`(2πi)² q = ∑ nᵢ R(s(zᵢ))` modulo `(2πi)² ℚ`.

For algebraic extensions of `ℚ`, `regulator_injective_transcendental` proves that these maps
exist and are unique. -/
structure RegulatorData (K : Type) [Field K] (s : K →+* ℂ) where
  reg : BlochGroup K →ₗ[ℚ] CQ
  bwMap : (K →+* ℂ) → (BlochGroup K →ₗ[ℚ] ℝ)
  reg_spec : ∀ β : BlochCycle K,
    oneWedgeNegTwo (reg (Submodule.Quotient.mk β)) = nyWedgePre s β.1
  bwMap_spec : ∀ (σ : K →+* ℂ) (β : BlochCycle K),
    bwMap σ (Submodule.Quotient.mk β) = bwPre σ β.1

/-! ## The four statements of `Challenge.lean`, as propositions -/

/-- The statement of `regulator_injective_transcendental` (Mares, hexagon:2612.03158,
Theorem 1): for every algebraic extension `K` of `ℚ` and embedding `s : K →+* ℂ` the regulator
data exist and are unique, the regulator is injective, and every complex representative of the
regulator of a nonzero class is transcendental. -/
def MaresTheorem1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ),
    ∃ d : RegulatorData K s,
      (∀ d' : RegulatorData K s, d'.reg = d.reg ∧ d'.bwMap = d.bwMap) ∧
      Function.Injective d.reg ∧
      ∀ β : BlochGroup K, β ≠ 0 →
        ∀ q : ℂ, Submodule.Quotient.mk q = d.reg β → Transcendental ℚ q

/-- The statement of `algebraic_combination_iff` (Mares, Corollary 2). -/
def MaresCorollary2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (d : RegulatorData K s) (r : ℕ) (β : Fin r → BlochGroup K) (q : Fin r → ℂ)
    (_hq : ∀ j, Submodule.Quotient.mk (q j) = d.reg (β j)),
    (∀ c : Fin r → ℚ, IsAlgebraic ℚ (∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (∀ c : Fin r → ℚ, (∃ q0 : ℚ, (q0 : ℂ) = ∑ j, (c j : ℂ) * q j) ↔ ∑ j, c j • β j = 0) ∧
    (LinearIndependent ℚ β → LinearIndependent ℚ (Fin.cons (1 : ℂ) q))

/-- The statement of `borel_volume_detection` (Mares, Lemma 3; Borel). -/
def MaresBorel : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] (c : BlochCycle F),
    (∀ σ : F →+* ℂ, bwPre σ c.1 = 0) → (Submodule.Quotient.mk c : BlochGroup F) = 0

/-- The statement of `volume_eq` (Mares, (2)). -/
def MaresVolumeEq : Prop :=
  ∀ (K : Type) [Field K] (s : K →+* ℂ) (d : RegulatorData K s) (β : BlochGroup K) (q : ℂ),
    Submodule.Quotient.mk q = d.reg β → -(4 * Real.pi ^ 2) * q.im = d.bwMap s β

end QSeries.Bloch
