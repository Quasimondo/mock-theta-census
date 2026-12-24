module

public import MockTheta.N75NPair1
import Mathlib.Tactic

/-!
# v204 Corollary 67 without hypotheses

`n75_n_lemma31one` (BLR Lemma 3.1 (3.1)–(3.2), the Bailey pair relative to `1`, proved in
`N75NPair1`) discharges the hypothesis of `n75_l_cor67_pos`: the positive halves of Corollary 67
hold outright, and with `N64.n64_corollary67` (the negative halves) the whole corollary.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N64

/-- **Corollary 67** (v204), the positive halves: for `1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`, `Im τ > 0`,
`q = e(τ)`, the positive half of `u_{(2k,β)}` is `2q^{Q(a)}F₂(k, ℓ; q²)` and that of `u_{(0,β)}` is
`−q^{Q(a)}F₄(k, ℓ; q²)`.

Scope: the positive halves are the series `n75_c1_posHalf` of the terms with `Q(r) > 0` of the
`K₀`-series of Lemma P225 (ii); `F₂` is the limit of the averaged partial sums `n75_c1_F2avg`,
`F₄` that of the partial sums `n75_c1_F4part`. Proposition 3.2 of the paper is proved
(`n75_l_F2`, `n75_l_F4`), with its Lemma 3.1 (`n75_l_pairQ`, `n75_n_pair1`). Not formalised: that
the Maass forms of the paper are `e(B(a, b))·u` (the proof of its Theorem 1.1, literature).
[formalises: v204 Corollary 67 (positive halves)] -/
theorem n75_n_cor67_pos (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun M ↦ 2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ) *
        n75_c1_F2avg k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k (2 * k) (n75_c1_beta k ℓ) τ)) ∧
    Tendsto (fun M ↦ -cexp (2 * π * I * n64_Qa k 0 (n75_c1_beta k ℓ) * τ) *
        n75_c1_F4part k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k 0 (n75_c1_beta k ℓ) τ)) :=
  n75_l_cor67_pos k ℓ hℓ1 hℓ (n75_n_lemma31one k ℓ hℓ1 hℓ) τ hτ

/-- **Corollary 67** (v204): the negative halves (`N64.n64_corollary67`: `Φ_{a,b} = e(B(a, b))·u`,
the negative halves of `u_{(2k,β)}`, `u_{(0,β)}`, `u_{(2k+2−2r,β)}` as rules) and the positive
halves (`n75_n_cor67_pos`), for every `k ≥ 1` and `1 ≤ ℓ ≤ k`.

Scope: as in `N64.n64_corollary67` (negative halves as formal series in `ℂ((s))`) and
`n75_n_cor67_pos` (positive halves as limits of partial sums, `0 < |q| < 1`); no hypotheses.
Not formalised: that the Maass forms of the paper are these `Φ_{a,b}` (the proof of its Theorem
1.1, literature).
[formalises: v204 Corollary 67] -/
theorem n75_n_cor67 :
    type_of% MockTheta.N64.n64_corollary67 ∧ type_of% (@n75_n_cor67_pos) :=
  ⟨MockTheta.N64.n64_corollary67, @n75_n_cor67_pos⟩

end MockTheta.N75
