module

public import MockTheta.N27T38
public import MockTheta.N27KThm64
public import MockTheta.N27ETheorem49
public import MockTheta.N27H3
import Mathlib.Tactic

/-!
# The law at the cusp 1: Lemma P41, Theorems 65, 67 of v73 and Theorem 75 of v77

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, with `𝒩`, `ℳ` and `Ψ = 𝒩 + ℳ·G(−P)` of v72 §1
(`n27_calN`, `n27_calM`, `n27_Psi`, `MockTheta.N27Defs`):

  `Ψ = (Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋`  (`n27_theorem67`).

The inputs of the conditional forms in `MockTheta.N27H3` are proved: Theorem 37 of v55
(`n27_theorem37`), Theorem 64 of v73 (`n27_theorem64`), Theorem 49 of v65 (`n27_theorem49`).
With `MockTheta.N26.n26_theorem75` this gives all of Theorem 75 of v77 (`n27_theorem75`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26

variable {x : ℂ}

/-- Theorem 37 of v55, the formula for `J`, for all `a`. -/
theorem n27_cusp_h37J (hx : x.im < 0) :
    ∀ a : ℂ, n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a := fun a ↦ n27_J_one_eq hx a

/-- Theorem 37 of v55, the formula for `I`, for all `a`. -/
theorem n27_cusp_h37I (hx : x.im < 0) :
    ∀ a : ℂ, n27_I x 0 (a / n27_b x) = n27_b x * n27_T37I x a :=
  fun a ↦ n27_I_eq_T37I hx a (by norm_num) (by norm_num)

/-- **Lemma P41** (v73): with `𝐧 = (ν₀, −Qν₁)`, `𝐯₀ = Q^{−1/8}·(−Ψ₀, Q·Ψ₁)`,
`𝐯₁ = i·Q^{−1/8}·(Υ₀, −Q·Υ₁)`, `C = C(½)`, `C″ = C″(½)`, `𝒜 = r₀μ(½) + ½γ(0)C + E(½)`,
`𝒜″ = ½γ(0)C″ + E″(½)`: (i) `𝒩 = P₀b·{𝒜·𝐧 + r₀·𝐯₀ + C·𝐯₁}`;
(ii) `(c_a·I(a/b))_{a=½,½+x} = P₀b·{𝒜″·𝐧 + C″·𝐯₁}`, and this vector is `P` times the second
column of `ℳ`; (iii) `P₀b·r₀ = Q^{1/8}/(2(−Q; Q)∞)`, `C = −P^{−1/4}𝔱(−P)/(P; P)∞`,
`C″ = P^{−1/4}A₁(−P)/(P; P)∞`, `½γ(0)C + E(½) = ½(ix)^{−1/2}P^{−1/4}·Π·Δ(−P)`,
`𝒜″ = ½(ix)^{−1/2}P^{−1/4}·Π·B₁(−P)`.

Scope: the whole lemma, without hypotheses (Theorem 37 of v55 is `n27_theorem37`). `Im x < 0`;
`𝒩`, `ℳ`, `c_a`, `P₀` are `n27_calN`, `n27_calM`, `n27_ca`, `n27_P0` (integrals along the line
`b·L*` of v55 at the modulus `1/x`); `𝐧`, `𝐯₀`, `𝐯₁`, `𝒜`, `𝒜″`, `r₀`, `C`, `C″`, `E(½)` are
`n27_h_nvec`, `n27_h_v0`, `n27_h_v1`, `n27_h_A`, `n27_h_A2`, `n27_h_r0`, `n27_h_C`, `n27_h_C2`,
`n27_h_E` (with `ν_i`, `Ψ_i`, `Υ_i` over `ℂ`: `V76C.cnu`, `T5.cPsi`, `V76C.cUps`); the second
column of `ℳ` is `ℳ·(0, 1)`; `Π = (P; P²)∞`, and `Δ(−P)` is `n18_Delta (P)` (the `Δ` of v64 in
the base `p = P`).
[formalises: v73 Lemma P41] -/
theorem n27_lemmaP41 (hx : x.im < 0) :
    n27_calN x = (n27_P0 x * n27_b x) •
        (n27_h_A x • n27_h_nvec x + n27_h_r0 x • n27_h_v0 x + n27_h_C x • n27_h_v1 x) ∧
      ((n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
          n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
        (n27_P0 x * n27_b x) • (n27_h_A2 x • n27_h_nvec x + n27_h_C2 x • n27_h_v1 x) ∧
      (n27_ca x (1 / 2) * n27_I x 0 (1 / 2 / n27_b x),
          n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x) / n27_b x)) =
        n27_P x • n27_calM x (0, 1)) ∧
      n27_P0 x * n27_b x * n27_h_r0 x = n27_Qp x (1 / 8) / (2 * (-n27_Q x; n27_Q x)_∞) ∧
      n27_h_C x = -(n27_Pp x (-(1 / 4)) * n20_frt (-n27_P x) / (n27_P x; n27_P x)_∞) ∧
      n27_h_C2 x = n27_Pp x (-(1 / 4)) * n20_A1 (-n27_P x) / (n27_P x; n27_P x)_∞ ∧
      1 / 2 * n27_gam x 0 * n27_h_C x + n27_h_E x = 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) *
        n27_Pp x (-(1 / 4)) * (n27_P x; n27_P x ^ 2)_∞ * n18_Delta (n27_P x) ∧
      n27_h_A2 x = 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) *
        (n27_P x; n27_P x ^ 2)_∞ * n20_B1 (-n27_P x) :=
  n27_h_lemmaP41 hx (n27_cusp_h37J hx) (n27_cusp_h37I hx)

/-- **Theorem 65** (v73, the rigid half): with `𝒩 = n₊·U₊ + n₋·U₋`,
`n₋ = Y − ½κ₋·𝔱(−P)` and `n₊ = ½Q^{1/8}(Q; Q²)²∞·μ(½) − ½κ₊·Δ(−P) + 𝒮/(Q²; Q²)∞`.

Scope: the whole theorem, without hypotheses (Theorem 37 of v55 is `n27_theorem37`; Proposition
U enters as Theorem 72 (d) of v76 over `ℂ`). `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`;
`U_±` are `T5.cUp`, `T5.cUm` at `Q`, `Y`, `𝒮` are `n26_t75_Y`, `n18_calS`, `κ_±` are `n27_kapP`,
`n27_kapM`, `μ(½)` is `n27_mu x (1/2)`, `Δ(−P)` is `n18_Delta (P)`. Stated as the decomposition
of `𝒩` with these components, and their uniqueness (the frame has determinant `Q`,
`n27_h_frame_det`).
[formalises: v73 Theorem 65] -/
theorem n27_theorem65 (hx : x.im < 0) :
    n27_calN x =
        (1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
            1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
            n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞) • T5.cUp (n27_Q x) +
          (n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) • T5.cUm (n27_Q x) ∧
      ∀ np nm : ℂ, n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x) →
        np = 1 / 2 * n27_Qp x (1 / 8) * (n27_Q x; n27_Q x ^ 2)_∞ ^ 2 * n27_mu x (1 / 2) -
            1 / 2 * n27_kapP x * n18_Delta (n27_P x) +
            n18_calS (n27_Q x) / (n27_Q x ^ 2; n27_Q x ^ 2)_∞ ∧
          nm = n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x) :=
  n27_h_theorem65 hx (n27_cusp_h37J hx)

/-- **Theorem 67** (v73, Observation S3 of v72): `n₊ = X − ½κ₊·W(−P)`, and
`Ψ = 𝒩 + ℳ·G(−P) = X·U₊ + Y·U₋`.

Scope: the whole theorem, without hypotheses (the text's "given Theorems 20, 37 and Proposition
Q": Theorem 37 is `n27_theorem37`, Theorem 64 is `n27_theorem64`, proved from Theorem C of v12
at the modulus `1/x`, and Theorem 49 of v65 is `n27_theorem49`). `Im x < 0`, `Q = e^{−2πix}`,
`P = e^{πi/x}`; `𝒩`, `ℳ`, `Ψ` are `n27_calN`, `n27_calM`, `n27_Psi` (v72 §1: integrals along
the line `b·L*` of v55 with `Φ_b` by its product at the modulus `1/x`; Lemma P58 of v88, which
identifies them with the lines of v30, v35, is `N28.n28_lemmaP58`);
`X`, `Y` are `n18_X`, `n26_t75_Y`,
`U_±` are `T5.cUp`, `T5.cUm`, `W`, `𝔱`, `G` are `n18_W`, `n20_frt`, `n20_G`. The first clause is
stated as the decomposition `𝒩 = n₊·U₊ + n₋·U₋` with `n₊ = X − ½κ₊W(−P)`,
`n₋ = Y − ½κ₋𝔱(−P)` and the uniqueness of the components.
[formalises: v73 Theorem 67] -/
theorem n27_theorem67 (hx : x.im < 0) :
    n27_calN x = (n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x)) • T5.cUp (n27_Q x) +
        (n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) • T5.cUm (n27_Q x) ∧
      (∀ np nm : ℂ, n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x) →
        np = n18_X (n27_Q x) - 1 / 2 * n27_kapP x * n18_W (-n27_P x) ∧
          nm = n26_t75_Y (n27_Q x) - 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) ∧
      n27_Psi x = n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) :=
  n27_h_theorem67_full hx (n27_cusp_h37J hx) (n27_theorem64 hx).1 (n27_theorem64 hx).2
    (n27_theorem49 hx).2.2

/-- **Theorem 75** (v77), all parts: with `Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i`, `q = Q`:
(a) `(Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋ = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q; Q)∞)`; (b) the generating function of
`q^{i(i−1)/2}·Ψ̂_i` for `|q| < |z| < 1` and `𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})]`;
(c) `q^{i(i−1)/2}·Ψ̂_i = ĉ·q^{i(i−1)/2}·ν_i − ((−1)ⁱ/(2ψ))·Λ_i` for all `i ∈ ℤ`.

Scope: the whole theorem, without hypotheses. The first conjunct is the first equality of (a),
which is Theorem 67 of v73: for `Im x < 0` and `Q = e^{−2πix}`, `(Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋`,
where `(Ψ₁°, Ψ₀°) = 𝒩 + ℳ·G(−P)` is `n27_Psi x` (v72 §1: kernel and state integrals below the
axis along the line `b·L*` of v55 with `Φ_b` by its product at the modulus `1/x`; Lemma P58 of
v88, which identifies them with the lines of v30, v35, is `N28.n28_lemmaP58`).
The second conjunct is
the statement of `MockTheta.N26.n26_theorem75` (the second equality of (a), (b) and (c), with
its scope: `q, z ∈ ℂ`, `0 < |q| < 1`, `q^{1/2}` any `r` with `r² = q`).
[formalises: v77 Theorem 75] -/
theorem n27_theorem75 :
    (∀ x : ℂ, x.im < 0 →
      n27_Psi x = n18_X (n27_Q x) • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x)) ∧
    type_of% @n26_theorem75 :=
  ⟨fun _ hx ↦ (n27_theorem67 hx).2.2, @n26_theorem75⟩

end MockTheta.N27
