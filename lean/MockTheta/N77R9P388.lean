module

public import QSeries.Identities.PentagonalQBinomial

/-!
# v281 Lemma P388: finite pentagonal q-binomial identities and Slater's Bailey pairs A, B

All of the content is in `QSeries/Identities/PentagonalQBinomial.lean` (`aSum_eq_one`,
`sSum_eq`, `baileyPairA`, `baileyPairB`); here the three parts are combined.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta.N77

open QSeries.Identities.PentagonalQBinomial

/-- **Lemma P388 (v281).** With `[N; m]_q` the Gaussian binomial (`0` for `m < 0` or `m > N`):
1. `A(N) = Σ_{j∈ℤ} (−1)ʲ q^{j(3j−1)/2} [N; ⌊(N + 1 − 3j)/2⌋]_q = 1` for every `N ≥ 0`;
2. `S(N) = Σ_{j∈ℤ} (−1)ʲ q^{j(3j−1)/2} [N; m(N, j)]_q = 1 − q^N` for every `N ≥ 1`, with
   `m(N, j) = (N − 3j − 1)/2` (`N − 3j` odd) and `(N − 3j)/2 + 1` (`N − 3j` even);
3. `βₙ = 1/(q; q)_{2n}` with `α_{3k} = q^{6k²−k}(1 − q^{6k+1})/(1 − q)`, `α_{3k+1} = 0`,
   `α_{3k+2} = −q^{6k²+7k+2}(1 − q^{6k+5})/(1 − q)` is a Bailey pair relative to `a = q`, and
   `βₙ = (1 − q)/(q; q)_{2n+1}` with `α_{3k} = q^{6k²+k}(1 − q^{6k+2})/(1 − q²)`,
   `α_{3k+1} = −q^{6k²+5k+1}(1 − q^{6k+4})/(1 − q²)`, `α_{3k+2} = 0` is one relative to `a = q²`.

Scope: (1) and (2) in any commutative ring, the sums over `j ∈ ℤ` written over `|j| ≤ L` for an
arbitrary `L ≥ N + 1` (the other terms vanish); (3) over a field with `(q; q)_k ≠ 0` for all `k`
(so that the Bailey relation `βₙ = Σ_{r≤n} α_r/((q; q)_{n−r}(aq; q)_{n+r})` makes sense), as
`Bailey.IsBaileyPair`, whose inverses `bInv` are the field inverses here.
[formalises: v281 Lemma P388] -/
theorem n77_r9_lemmaP388 {R : Type*} [CommRing R] (q : R) {F : Type*} [Field F] (q₁ : F)
    (hq : ∀ k, (q₁; q₁)_k ≠ 0) :
    (∀ N L : ℕ, N + 1 ≤ L → ∑ j ∈ Icc (-(L : ℤ)) L,
      sg j * q ^ (pe j).toNat * gz q N (((N : ℤ) + 1 - 3 * j) / 2) = 1) ∧
    (∀ N L : ℕ, 1 ≤ N → N + 1 ≤ L → ∑ j ∈ Icc (-(L : ℤ)) L,
      sg j * q ^ (pe j).toNat * gz q N (sIdx N j) = 1 - q ^ N) ∧
    Bailey.IsBaileyPair q₁ q₁ (alphaA q₁) (fun n ↦ 1 / (q₁; q₁)_(2 * n)) ∧
    Bailey.IsBaileyPair (q₁ ^ 2) q₁ (alphaB q₁) (fun n ↦ (1 - q₁) / (q₁; q₁)_(2 * n + 1)) :=
  ⟨fun N L hL ↦ aSum_eq_one q N L hL, fun N L hN hL ↦ sSum_eq q N L hN hL,
    baileyPairA q₁ hq, baileyPairB q₁ hq⟩

end MockTheta.N77
