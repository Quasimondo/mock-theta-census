module

public import MockTheta.Theorem216
import Mathlib.Tactic

/-!
# v206: Theorem 216 for a formal `a`

`theorem216` and `theorem216_tails` hold over every field. Over the field `K⸨a⸩` of Laurent
series in a new variable `a`, at the element `a` itself (a constant for `Q = X`), they are the
identities of Theorem 216 for a formal `a`: in `K⸨a⸩[[Q]]`, which contains `K[[a]][[Q]] =
K[[Q]][[a]]`, with `(a; Q²)∞` invertible because `1 − a ≠ 0` in `K⸨a⸩`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V206

variable {K : Type*} [Field K]

/-- The variable `a` of `K⸨a⸩`, as a constant of `K⸨a⸩[[Q]]`. -/
noncomputable def zf_aVar : (LaurentSeries K)⟦X⟧ := PowerSeries.C (HahnSeries.single 1 (1 : K))

lemma zf_isUnit_one_sub_aVar : IsUnit (1 - (zf_aVar : (LaurentSeries K)⟦X⟧)) := by
  refine isUnit_of_cc ?_
  rw [map_sub, map_one, zf_aVar, constantCoeff_C]
  intro h
  have h1 : (HahnSeries.single 1 (1 : K) : LaurentSeries K) = 1 := (sub_eq_zero.1 h).symm
  have := congrArg (fun f : LaurentSeries K ↦ f.coeff 0) h1
  simp at this

/-- **Theorem 216** (v206) for a formal `a`: `Φ(a) = R(a) = Σ_l Φ_l aˡ` and
`R(a) = −σ*(Q)/(2(a; Q²)∞) − Σ_{i≥0} aQ^{2i+1}/((1 − aQ^{2i+1})(a; Q²)_{i+1})`.

Scope: `a` is the variable of the Laurent series field `K⸨a⸩` (`K` any field), and the identities
hold in `K⸨a⸩[[Q]]` (`Q = X`), which contains `K[[Q]][[a]]`; `theorem216` and `theorem216_tails`
over `K⸨a⸩`. -/
theorem zf_theorem216_formal :
    PhiA (zf_aVar : (LaurentSeries K)⟦X⟧) = Ra zf_aVar ∧
    HasSum (fun l ↦ Φl l * (zf_aVar : (LaurentSeries K)⟦X⟧) ^ l) (Ra zf_aVar) ∧
    Ra (zf_aVar : (LaurentSeries K)⟦X⟧) =
      sH * bInv (zf_aVar; (X : (LaurentSeries K)⟦X⟧) ^ 2)_∞ - ∑' i, cT zf_aVar i :=
  ⟨(theorem216 _).1, (theorem216 _).2, theorem216_tails _ zf_isUnit_one_sub_aVar⟩

/-- **Theorem 216** (v206): `Φ(a) = R(a) = Σ_l Φ_l aˡ` for every `a ∈ K[[Q]]` and for a formal
`a`; the sum-of-tails form of `R(a)` whenever `(a; Q²)∞` is invertible and for a formal `a`; and
the two sums of tails of §0 item 5.

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0`; the formal `a` as in
`zf_theorem216_formal` (the variable of `K⸨a⸩`, identities in `K⸨a⸩[[Q]]`); `−σ*(Q)/2` as `sH`;
quotients with `bInv`.

[formalises: v206 Theorem 216] -/
theorem theorem216_whole (h2 : (2 : K) ≠ 0) :
    (∀ a : K⟦X⟧, PhiA a = Ra a ∧ HasSum (fun l ↦ Φl l * a ^ l) (Ra a)) ∧
    (∀ a : K⟦X⟧, IsUnit (1 - a) →
      Ra a = sH * bInv (a; (X : K⟦X⟧) ^ 2)_∞ - ∑' i, cT a i) ∧
    (PhiA (zf_aVar : (LaurentSeries K)⟦X⟧) = Ra zf_aVar ∧
      HasSum (fun l ↦ Φl l * (zf_aVar : (LaurentSeries K)⟦X⟧) ^ l) (Ra zf_aVar) ∧
      Ra (zf_aVar : (LaurentSeries K)⟦X⟧) =
        sH * bInv (zf_aVar; (X : (LaurentSeries K)⟦X⟧) ^ 2)_∞ - ∑' i, cT zf_aVar i) ∧
    ((Lq : K⟦X⟧) * ((-X : K⟦X⟧); X ^ 2)_∞ = sH + ∑' i, tL i ∧
      (W2 : K⟦X⟧) * ((-(X ^ 2) : K⟦X⟧); X ^ 2)_∞ = -sH - ∑' i, tW i) :=
  ⟨theorem216, theorem216_tails, zf_theorem216_formal, theorem216_two_tails h2⟩

end MockTheta.V206
