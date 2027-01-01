module

public import MockTheta.N77AK7Cohen
public import MockTheta.N77AK6P410
public import MockTheta.N77AK4P411
public import MockTheta.N77AK3Thm337
public import MockTheta.N77AH1Cor158
import Mathlib.Tactic

/-!
# v289 Lemmas P410, P411, Theorem 337 and Corollary 158 without the Cohen hypothesis

`n77_ak7_Cohen` proves the hypothesis `n77_ak2_Cohen` (Cohen's Fricke symmetry of his Maass
form on the imaginary axis), so the results of `N77AK6P410`, `N77AK4P411`, `N77AK3Thm337` that
assumed it become unconditional.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Finset
open scoped Real ComplexConjugate Nat QTheory

noncomputable section

namespace MockTheta.N77

/-- **v289 Lemma P410**: (1) the Green's-form integrals along arbitrary paths not crossing the
branch cut, (2) the exact Fricke law `f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z)` with the text's
integral `H_{W₂}` (`n77_ak4_Hint`), holomorphic on `Re z > 0`, and (3) its value at rational
`x > 0`.

Scope: as in `n77_ak6_P410`, whose hypothesis `n77_ak2_Cohen` (Cohen's symmetry on the
imaginary axis) is now proved (`n77_ak7_Cohen`): paths in (1) are piecewise differentiable with
integrable integrand; (2) is proved through the Lewis–Zagier period function rather than from
(1) by the `W₂` substitution. Supersedes `n77_ak6_P410` (and its parts in `N77AK2Maass`,
`N77AK3P410`, `N77AK4P410`, `N77AK5P410` given Cohen's symmetry).
[formalises: v289 Lemma P410] -/
theorem n77_ak7_P410 : type_of% (n77_ak6_P410 n77_ak7_Cohen) := n77_ak6_P410 n77_ak7_Cohen

/-- **v289 Lemma P411**, parts (1)–(3): analytic continuation and the expansion
`H_{W₂}(z) ~ f̂(πi/z)`, the explicit Gevrey-1 bound, and the critical `L`-values with the
large-order law of `f̂_m`.

Scope: as in `n77_ak4_P411`, whose hypothesis `n77_ak2_Cohen` is now proved
(`n77_ak7_Cohen`); `H_{W₂}` is `n77_ak2_HW n77_ak7_Cohen` in (1) and `n77_ak4_Hint` in (2).
Supersedes `n77_ak4_P411` (and its parts in `N77AK3P411`, `N77AK4P411`, `N77AK4LValues` given
Cohen's symmetry).
[formalises: v289 Lemma P411] -/
theorem n77_ak7_P411 : type_of% (n77_ak4_P411 n77_ak7_Cohen) := n77_ak4_P411 n77_ak7_Cohen

/-- **v289 Theorem 337**: parts (1), (2), (3) as in `n77_ak3_thm337`.

Scope: as in `n77_ak3_thm337`, whose hypothesis `n77_ak2_Cohen` is now proved
(`n77_ak7_Cohen`): `σ(e(−h/N)) = N6.n6_sigM (exp(−2πih/N)) N`, `f = n77_ae1_f`,
`σ̂_J = n77_n9_sigHat J`; (1) and (3) are proved for `h ≤ N` only, as in the text's proof.
Supersedes `n77_ak3_thm337`.
[formalises: v289 Theorem 337] -/
theorem n77_ak7_thm337 : type_of% (n77_ak3_thm337 n77_ak7_Cohen) :=
  n77_ak3_thm337 n77_ak7_Cohen

/-- **v289 Corollary 158**: (1) as in `n77_ah1_cor158_1` (non-vanishing of `σ` at prime-power
roots of unity and of the leading coefficient of Theorem 337 (1), and the numerical minimum
`2`), and (2) as in `n77_ak3_cor158_2` (the half-sum identity and its asymptotic expansion at
`N = 2M`).

Scope: (1) is `n77_ah1_cor158_1` (unconditional); (2) is `n77_ak3_cor158_2` with its hypothesis
`n77_ak2_Cohen` proved (`n77_ak7_Cohen`), for `h ≤ N` as in Theorem 337. Supersedes
`n77_ak3_cor158_2`.
[formalises: v289 Corollary 158] -/
theorem n77_ak7_cor158 :
    type_of% n77_ah1_cor158_1 ∧ ∀ J : ℕ, type_of% (n77_ak3_cor158_2 n77_ak7_Cohen J) :=
  ⟨n77_ah1_cor158_1, fun J ↦ n77_ak3_cor158_2 n77_ak7_Cohen J⟩

end MockTheta.N77
