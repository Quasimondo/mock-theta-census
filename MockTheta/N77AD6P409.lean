module

public import MockTheta.N77AD6Eta
public import MockTheta.N77AD6XiC
public import MockTheta.N77AD6G
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3) and Lemma P409, whole

The "Consequently" sentence of Lemma P409 (3) (`𝒞₁ − ½`, `𝒞₂ − 3/2` are weight-`1/2` mock
modular forms with opposite shadows `±½g`) in the following form, for `τ ∈ ℍ`:

* the completions `𝒞̂ⱼ = (𝒞ⱼ − 1) ± ½𝓡_D` equal `E ± ½D̂` (`n77_ad3_lemmaP409_three_consequently`);
* `E = η(2τ)⁴/(η(τ)²η(6τ))` is modular of weight `1/2` on `Γ₀(6)` with a multiplier of order
  dividing `24` (`n77_ad6_E_gamma0`) and has the `S`-law `n77_ad6_E_S`;
* `D̂(τ) = 2i(Φ_{0,2,1,0} − Φ_{0,1,1,0})(2τ)` (`n77_ad6_Dhat_Phi`), where the `24` completed
  Appell functions `Φ_p(σ) = e^{−πi(a−c)²σ}μ̂(aσ + b, cσ + d; σ)`, `(a, b) ∈ (⅓ℤ/ℤ)² ∖ 0`,
  `(c, d) ∈ (½ℤ/ℤ)² ∖ 0`, are permuted by `S` and `T` of `SL₂(ℤ)` acting on `σ = 2τ`, up to
  explicit constants and the weight-`1/2` factor (`n77_ad6_Phi_closed`);
* the `S`-laws of `𝒞̂₁`, `𝒞̂₂` (`n77_ad6_Chat_S`);
* `ξ_{1/2}𝒞̂₁ = 3g`, `ξ_{1/2}𝒞̂₂ = −3g` (`n77_ad6_xi_C1hat`, `n77_ad6_xi_C2hat`);
* `g` is a weight-`3/2` unary theta cusp form: `g(z + 1) = g(z)`, the Fricke law
  `g(−1/(144z)) = −√2(−12iz)^{3/2}g^*(z)` and `|g(z)| ≤ Ce^{−2π Im z}` (`n77_ad6_g_T`,
  `n77_ad6_g_fricke`, `n77_ad6_g_cusp`).
-/

@[expose] public section

open Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- **v288 Lemma P409 (3)**, the modularity in the "Consequently" sentence: `E` on `Γ₀(6)`
(`ε²⁴ = 1`), the `S`-law of `E`, the 24-dimensional `S`, `T`-closed family `Φ_p` of completed
Appell functions with `D̂(τ) = 2i(Φ_{0,2,1,0} − Φ_{0,1,1,0})(2τ)`, the `S`-laws of `𝒞̂₁`, `𝒞̂₂`,
`ξ_{1/2}𝒞̂₁ = 3g`, `ξ_{1/2}𝒞̂₂ = −3g` (with `ξ_{1/2}F = 2iy^{1/2}·conj(∂_τ̄F)`,
`∂_τ̄ = ½(∂_x + i∂_y)` from the directional derivatives), and `g` a weight-`3/2` unary theta
cusp form (`T`-law, Fricke law at level `144`, decay `O(e^{−2π Im z})`); the statements are
those of the quoted theorems, quantified over all their arguments.

Scope: the text names no group or multiplier. The honest minimal reading formalised here: `E` is
modular on `Γ₀(6)` with a multiplier of order dividing `24` (not computed), and `D̂(τ) = F(2τ)`
for a component combination `F` of a finite family closed under the generators `S`, `T` of
`SL₂(ℤ)` in `σ = 2τ` with explicit constants; no common congruence subgroup on which `𝒞̂ⱼ`
itself is invariant is derived. `g` is shown modular by its `T`- and Fricke laws (to the
companion theta `g^*`), not by a full `Γ₀(144)` law. The shadow in the `ξ`-normalisation is
`±3g`; the text's `±½g` refers to the coefficient `±½` of `𝓡_D` in `𝒞̂ⱼ`.
[formalises: v288 Lemma P409 (3, Consequently: modularity, closure, xi, g)] -/
theorem n77_ad6_lemmaP409_three_modular :
    type_of% @n77_ad6_E_gamma0 ∧ type_of% @n77_ad6_E_S ∧ type_of% @n77_ad6_Phi_closed ∧
    type_of% @n77_ad6_Dhat_Phi ∧ type_of% @n77_ad6_Chat_S ∧ type_of% @n77_ad6_xi_C1hat ∧
    type_of% @n77_ad6_xi_C2hat ∧ type_of% @n77_ad6_g_T ∧ type_of% @n77_ad6_g_fricke ∧
    type_of% @n77_ad6_g_cusp :=
  ⟨@n77_ad6_E_gamma0, @n77_ad6_E_S, @n77_ad6_Phi_closed, @n77_ad6_Dhat_Phi, @n77_ad6_Chat_S,
    @n77_ad6_xi_C1hat, @n77_ad6_xi_C2hat, @n77_ad6_g_T, @n77_ad6_g_fricke, @n77_ad6_g_cusp⟩

/-- **v288 Lemma P409 (3)**, whole: the `μ`-representation of `𝒞₁ − 𝒞₂`, the completion `D̂`,
the erfc and Eichler-integral forms of `𝓡_D` and the partners
(`n77_ad2_lemmaP409_three_full`), the completed `T`- and `S`-laws and shadows
(`n77_ad3_lemmaP409_three_consequently`), and the modularity statements
(`n77_ad6_lemmaP409_three_modular`).

Scope: as in the three parts; "canonical" for the partners is the recipe `1 ∓ ½𝓡_D^hol` (a
definition, as in the check note of the text); the group and multiplier are as in
`n77_ad6_lemmaP409_three_modular`.
[formalises: v288 Lemma P409 (3)] -/
theorem n77_ad6_lemmaP409_three :
    type_of% @n77_ad2_lemmaP409_three_full ∧
    type_of% @n77_ad3_lemmaP409_three_consequently ∧
    type_of% @n77_ad6_lemmaP409_three_modular :=
  ⟨@n77_ad2_lemmaP409_three_full, @n77_ad3_lemmaP409_three_consequently,
    @n77_ad6_lemmaP409_three_modular⟩

/-- **v288 Lemma P409**, whole: parts (1) (`n77_ad1_lemmaP409_one`), (2)
(`n77_ad1_lemmaP409_two`) and (3) (`n77_ad6_lemmaP409_three`), quantified over all their
arguments.

Scope: as in the three parts.
[formalises: v288 Lemma P409] -/
theorem n77_ad6_lemmaP409 :
    type_of% @n77_ad1_lemmaP409_one ∧ type_of% @n77_ad1_lemmaP409_two ∧
    type_of% @n77_ad6_lemmaP409_three :=
  ⟨@n77_ad1_lemmaP409_one, @n77_ad1_lemmaP409_two, @n77_ad6_lemmaP409_three⟩

end MockTheta.N77
