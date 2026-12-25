module

public import MockTheta.N25JSeries
public import MockTheta.N25JMock
import Mathlib.Tactic

/-!
# v235 Lemma P311 (b): the mock halves of `ψ₀`, `ψ₁` as Hecke–Rogers double sums

`docs/addendum-v235.md` §1. With Ramanujan's fifth order mock theta functions
`F₀(q) = Σ_{n≥0} q^{2n²}/(q; q²)_n`, `F₁(q) = Σ_{n≥0} q^{2n(n+1)}/(q; q²)_{n+1}`,
`θ₄(0, q) = Σ_k (−1)^k q^{k²}` and `χ₂₀(b) = 1` for `b ≡ ±1, ±3 (mod 20)`, `−1` for
`b ≡ ±7, ±9 (mod 20)`:

  `c(ψ₀; 2m) = c(F₀ − 1; m)`,  `c(ψ₁; 2m + 1) = c(F₁; m)`,
  `θ₄(F₀ − 1) = Σ_{a,b>0 odd, 6b<5a, 3∤a, b≡±1 (5)} (−3/a)χ₂₀(b) q^{(5a²−6b²+1)/120}`,
  `θ₄F₁ = −Σ_{a,b>0 odd, 6b<5a, 3∤a, b≡±2 (5)} (−3/a)χ₂₀(b) q^{(5a²−6b²−71)/120}`

(`n25_j_hecke_F0`, `n25_j_hecke_F1`, `n25_j_lemmaP311_b`), and the whole Lemma P311
(`n25_j_lemmaP311`, with part (a) from `MockTheta/N25P311.lean`).

## Proof

The text gives no proof of the two double sums ("classical / verified to q⁵⁰⁰"). The proof here:
`MockTheta/N25JSeries.lean` (Bailey pairs `(α^{(±1)}, β^{(±1)})` relative to `a = q` with
`(1 − q)α^{(t)}_r = (−1)^j q^{−j²−tj}`, `r = 2j` or `r = −2j − 1`; the identities
`F₁ = Σ_n q^{n(n+3)/2}(−q; q)_n β^{(1)}_n`, `F₀ − 1 = −q Σ_n q^{n(n+3)/2}(−q; q)_n β^{(−1)}_n`; a
Bailey lattice step to `a = q²` and Bailey's lemma with `ρ₁ → ∞`, `ρ₂ = −q`) gives

  `θ₄F₁ = Σ_{m≥0} (1 − q^{m+1}) q^{m(3m+5)/2} Σ_{−m−1≤2j≤m} (−1)^j q^{−j(5j+3)}`,
  `θ₄(F₀ − 1) = −Σ_{m≥0} q(1 − q^{m+1}) q^{m(3m+5)/2} Σ_{−m−1≤2j≤m} (−1)^j q^{−j(5j+1)}`,

and `MockTheta/N25JCone.lean` rewrites these with `a = 6m + 5` or `6m + 7`, `b = |10j + 3|`,
resp. `|10j + 1|`. The mock halves are Ramanujan's dissections `ψ₀(q) + ψ₀(−q) = 2F₀(q²) − 2`,
`ψ₁(q) − ψ₁(−q) = 2qF₁(q²)` (`MockTheta/N12Watson.lean`), transferred to `ℤ⟦X⟧` in
`MockTheta/N25JMock.lean`.
-/

@[expose] public section

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries PowerSeries

namespace MockTheta.N25

open MockTheta.Theorem31 MockTheta.PropN MockTheta.V104 MockTheta.V105 MockTheta.T2 MockTheta.T4

variable {K : Type*} [Field K]

/-- `θ₄(F₀ − 1) = Σ (−3/a)χ₂₀(b) q^{(5a²−6b²+1)/120}` over the cone with `b ≡ ±1 (mod 10)`. -/
theorem n25_j_hecke_F0 : HasSum (n25_jN (K := K) 1 1) (theta4 * n25_jF0) :=
  n25_j_cone_F0 n25_j_rsum_F0

/-- `θ₄F₁ = −Σ (−3/a)χ₂₀(b) q^{(5a²−6b²−71)/120}` over the cone with `b ≡ ±3 (mod 10)`. -/
theorem n25_j_hecke_F1 :
    HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := K) 3 (-71) p) (theta4 * n25_jF1) :=
  n25_j_cone_F1 n25_j_rsum_F1

/-- **v235 Lemma P311 (b)**: `c(ψ₀; 2m) = c(F₀ − 1; m)`, `c(ψ₁; 2m + 1) = c(F₁; m)`, and

  `θ₄(0, q)(F₀(q) − 1) = Σ_{a,b>0 odd, 6b<5a, 3∤a, b≡±1 (5)} (−3/a)χ₂₀(b) q^{(5a²−6b²+1)/120}`,
  `θ₄(0, q)F₁(q) = −Σ_{a,b>0 odd, 6b<5a, 3∤a, b≡±2 (5)} (−3/a)χ₂₀(b) q^{(5a²−6b²−71)/120}`.

Scope: the mock halves are coefficient identities in `ℤ` between the integer power series
`n25_gpsi0`, `n25_gpsi1` (`MockTheta/N25GFifth.lean`, as in `n25_lemmaP311_a`) and
`n25_jgF0 = F₀ − 1`, `n25_jgF1 = F₁` (`MockTheta/N25JDefs.lean`; `n25_jcF0`, `n25_jcF1` are their
coefficients). The two double sums are `HasSum` statements in `K⸨X⸩` (`q = X`) for every field
`K`: `n25_jN c κ` is the term of the sum over `(a, b) ∈ ℤ × ℤ`,
`(−3/a)χ₂₀(b)q^{(5a²−6b²+κ)/120}` if `a, b > 0` are odd, `6b < 5a`, `3 ∤ a` and `b ≡ ±c (mod 10)`
(`n25_jCone c`; for odd `b` this is `b ≡ ±1 (mod 5)` for `c = 1` and `b ≡ ±2 (mod 5)` for
`c = 3`), and `0` otherwise; on the cone the exponent is an integer `≥ 0`;
`θ₄ = (q; q)∞/(−q; q)∞` (`PropN.theta4`, which is `Σ (−1)ⁿq^{n²}` by `PropN.hasSum_gauss`), and
`F₀ − 1`, `F₁` are the series `n25_jF0`, `n25_jF1` (convergent: `n25_j_hasSum_F0`,
`n25_j_hasSum_F1`). The third clause says that `θ₄`, `F₀ − 1`, `F₁` are the images in `K⸨X⸩` of
the integer power series `Σ n25_θ4c(n)qⁿ`, `n25_jgF0`, `n25_jgF1`, and the last two give the
coefficient of `qⁿ` of `θ₄(F₀ − 1)`, `θ₄F₁` (the Cauchy product `n25_conv`) as the finite sums
`n25_jcone 1 (120n − 1)`, `−n25_jcone 3 (120n + 71)` of `(−3/a)χ₂₀(b)` over the points of the
cone with `5a² − 6b² = 120n − 1`, resp. `120n + 71` (in `ℤ`; for `n = 0` the first set is
empty). Nothing is omitted and there is no hypothesis. The text gives no proof of the double
sums; the proof here (Bailey pairs, see the module docstring) is new to the text.

[formalises: v235 Lemma P311 (b)] -/
theorem n25_j_lemmaP311_b (K : Type*) [Field K] :
    ((∀ m : ℕ, PowerSeries.coeff (2 * m) n25_gpsi0 = n25_jcF0 m) ∧
      ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) n25_gpsi1 = n25_jcF1 m) ∧
    (HasSum (n25_jN (K := K) 1 1) (theta4 * n25_jF0) ∧
      HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := K) 3 (-71) p) (theta4 * n25_jF1)) ∧
    ((theta4 : K⸨X⸩) = n25_aι (PowerSeries.mk n25_θ4c) ∧
      (n25_jF0 : K⸨X⸩) = n25_aι n25_jgF0 ∧ (n25_jF1 : K⸨X⸩) = n25_aι n25_jgF1) ∧
    (∀ n : ℕ, n25_conv n25_θ4c n25_jcF0 n = n25_jcone 1 (120 * n - 1)) ∧
    ∀ n : ℕ, n25_conv n25_θ4c n25_jcF1 n = -n25_jcone 3 (120 * n + 71) :=
  ⟨n25_j_mock_halves, ⟨n25_j_hecke_F0, n25_j_hecke_F1⟩,
    ⟨n25_a_theta4_eq, n25_j_F0_bridge, n25_j_F1_bridge⟩,
    n25_j_conv_F0 n25_j_hecke_F0, n25_j_conv_F1 n25_j_hecke_F1⟩

/-- **v235 Lemma P311**: (a) `c(f₀; 2m + 1) = c(ψ₀; 2m + 1)`, `c(f₁; 2m) = c(ψ₁; 2m)`,
`Σ_m c(ψ₀; 2m + 1) q^m ≡ (q; q)_∞ J_{2,10}(q) θ₄(0, q)`,
`Σ_m c(ψ₁; 2m) q^m ≡ (q; q)_∞ J_{4,10}(q) θ₄(0, q) (mod 4)`; (b) `c(ψ₀; 2m) = c(F₀ − 1; m)`,
`c(ψ₁; 2m + 1) = c(F₁; m)` and the two Hecke–Rogers double sums of `θ₄(F₀ − 1)`, `θ₄F₁` over the
cone of `5a² − 6b²`.

Scope: the conjunction of `n25_lemmaP311_a` (`MockTheta/N25P311.lean`) and `n25_j_lemmaP311_b`,
with the encodings described there ((a) in `ℤ⟦X⟧`; (b): the mock halves in `ℤ⟦X⟧`, the double sums
as `HasSum` statements in `K⸨X⸩` for every field `K` and as identities for the integer
coefficients). No hypothesis.

[formalises: v235 Lemma P311] -/
theorem n25_j_lemmaP311 (K : Type*) [Field K] :
    ((∀ m : ℕ, PowerSeries.coeff (2 * m + 1) n25_gf0 = PowerSeries.coeff (2 * m + 1) n25_gpsi0) ∧
      (∀ m : ℕ, PowerSeries.coeff (2 * m) n25_gf1 = PowerSeries.coeff (2 * m) n25_gpsi1) ∧
      (∀ m : ℕ, PowerSeries.coeff (2 * m + 1) n25_gpsi0 ≡
        PowerSeries.coeff m (n25_gEuler * n25_gJ 10 2 * PowerSeries.mk n25_θ4c) [ZMOD 4]) ∧
      ∀ m : ℕ, PowerSeries.coeff (2 * m) n25_gpsi1 ≡
        PowerSeries.coeff m (n25_gEuler * n25_gJ 10 4 * PowerSeries.mk n25_θ4c) [ZMOD 4]) ∧
    ((∀ m : ℕ, PowerSeries.coeff (2 * m) n25_gpsi0 = n25_jcF0 m) ∧
      ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) n25_gpsi1 = n25_jcF1 m) ∧
    (HasSum (n25_jN (K := K) 1 1) (theta4 * n25_jF0) ∧
      HasSum (fun p : ℤ × ℤ ↦ -n25_jN (K := K) 3 (-71) p) (theta4 * n25_jF1)) ∧
    ((theta4 : K⸨X⸩) = n25_aι (PowerSeries.mk n25_θ4c) ∧
      (n25_jF0 : K⸨X⸩) = n25_aι n25_jgF0 ∧ (n25_jF1 : K⸨X⸩) = n25_aι n25_jgF1) ∧
    (∀ n : ℕ, n25_conv n25_θ4c n25_jcF0 n = n25_jcone 1 (120 * n - 1)) ∧
    ∀ n : ℕ, n25_conv n25_θ4c n25_jcF1 n = -n25_jcone 3 (120 * n + 71) :=
  ⟨n25_lemmaP311_a, n25_j_lemmaP311_b K⟩

end MockTheta.N25
