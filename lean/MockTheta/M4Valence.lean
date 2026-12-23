module

public import QSeries.Modular.ValenceIndex

/-!
# v106 Lemma P86 in its exact form

`MockTheta.M3.lemmaP86` states the valence bound with `m = [SL(2, ℤ) : Γ(N)]`; here `m = 2μ` is
proved (`QSeries.Modular.index_Gamma_eq_two_mul`) and the bound is stated as in v106.
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

namespace MockTheta.M4

/-- **Lemma P86** (v106): let `N ≥ 3` and `f ≠ 0` a modular form of weight `k ≥ 0` on `Γ(N)`.
Then `[SL(2, ℤ) : Γ(N)] = 2μ` with `μ = [PSL(2, ℤ) : Γ̄(N)]` (as `−1 ∉ Γ(N)`), and the least
exponent of `Q = e^{2πiτ}` in `f` satisfies `ord_∞ f ≤ kμ/(12N)`.

Scope: `f : ModularForm Γ(N) k` (Mathlib): holomorphic on `ℍ`, `f ∣[k] γ = f` for `γ ∈ Γ(N)`,
and every `f ∣[k] δ`, `δ ∈ SL(2, ℤ)`, bounded at `i∞` (v106's hypothesis that `f ∣[k] δ` is a
series in non-negative powers of `e^{2πiτ/N}`). `μ` is the index in `SL(2, ℤ)` of
`±Γ(N) = Γ(N).adjoinNegOne`, which is the index of the image of `Γ(N)` in `PSL(2, ℤ)`;
`ord_∞ f` is `orderAtInfty f` (in `EReal`). Any `k ≥ 0` (v106 has `k ≥ 1`). Serre's formula is
replaced by Mathlib's level-one Sturm bound.

[formalises: v106 Lemma P86] -/
theorem lemmaP86_exact {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℤ} (hk : 0 ≤ k)
    (f : ModularForm (Gamma N) k) (hf : f ≠ 0) :
    (Gamma N).index = 2 * (Gamma N).adjoinNegOne.index ∧
      orderAtInfty f ≤
        (((k * (Gamma N).adjoinNegOne.index : ℤ) / (12 * N : ℝ) : ℝ) : EReal) :=
  ⟨QSeries.Modular.index_Gamma_eq_two_mul hN, QSeries.Modular.orderAtInfty_le_mu hN hk f hf⟩

end MockTheta.M4
