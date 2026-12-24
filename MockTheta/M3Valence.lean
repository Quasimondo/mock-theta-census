module

public import QSeries.Modular.Valence

/-!
# v106 Lemma P86: the valence bound on `Γ(N)`

The bound itself is `QSeries.Modular.two_mul_orderAtInfty_le` (norm to level one and Mathlib's
level-one Sturm bound); here it is stated in the form of v106.
-/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups

noncomputable section

namespace MockTheta.M3

/-- **Lemma P86** (v106): let `N ≥ 3` and `f ≠ 0` a modular form of weight `k` on `Γ(N)`. Then
the least exponent `ord_∞ f` of `Q = e^{2πiτ}` in `f` satisfies `2N · ord_∞ f ≤ ⌊km/12⌋`, where
`m = [SL(2, ℤ) : Γ(N)]`; since `−1 ∉ Γ(N)`, `m = 2μ`, `μ = [PSL(2, ℤ) : Γ(N)]`, so this is
`ord_∞ f ≤ kμ/(12N)` (with the floor, slightly stronger).

Scope: `f : ModularForm Γ(N) k` (Mathlib): holomorphic on `ℍ`, `f ∣[k] γ = f` for `γ ∈ Γ(N)`,
and every `f ∣[k] δ`, `δ ∈ SL(2, ℤ)`, bounded at `i∞`, which is v106's hypothesis that `f ∣[k] δ`
is a series in non-negative powers of `e^{2πiτ/N}`; any `k ∈ ℤ`. `ord_∞ f` is `orderAtInfty f`
(in `EReal`; it is `⊤` only for `f = 0`), and `m` is the index of `Γ(N)` in the image `𝒮ℒ` of
`SL(2, ℤ)`. The identity `m = 2μ` is stated, not formalised. Serre's formula is replaced by the
level-one Sturm bound of Mathlib (`ModularForm.sturm_bound_levelOne`), which is what the proof
uses of it.

[formalises: v106 Lemma P86 (with the SL₂(ℤ)-index m in place of 2μ)] -/
theorem lemmaP86 {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k : ℤ} (f : ModularForm (Gamma N) k)
    (hf : f ≠ 0) :
    ((2 * N : ℕ) : EReal) * orderAtInfty f ≤
      (((k * Nat.card (𝒮ℒ ⧸ (Gamma N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12 :
        ℕ) : EReal) :=
  QSeries.Modular.two_mul_orderAtInfty_le hN f hf

end MockTheta.M3
