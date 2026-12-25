module

public import MockTheta.N27T40
public import MockTheta.N27DPropT
public import MockTheta.N27GThm
import Mathlib.Tactic

/-!
# The continued law of the pair below the axis: Theorems 41 (v59), 45, 46 (v61), 50 (v65)

For `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, with the kernel integrals `N(τ)` and the matrix
`M(τ)` of state integrals of v39 §1 (`n27_N`, `n27_M`, `MockTheta.N27Defs`):

  `N(τ) = G(R) − M(τ)·G(P)`,  `G = ½𝔱·V₋ + ½W·V₊`.

The four inputs are proved: Theorem 40 of v59 (`n27_theorem40`, from Theorem 38 of v56),
Theorem 49 of v65 (`n27_theorem49`), Proposition T (i) of v39 (`n27_propT_i`) and
Proposition T′ of v59 (`n27_propositionT2`). The conditional forms are in `MockTheta.N27GThm`;
here the hypotheses are discharged.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 QSeries.Modular

/-- Theorem 40 of v59 for all `τ` below the axis. -/
theorem n27_pair_h40 : ∀ τ : ℂ, τ.im < 0 → n27_N τ = n27_T40 τ := fun _ h ↦ n27_theorem40 h

/-- Theorem 49 of v65, third form, for all `τ` below the axis. -/
theorem n27_pair_h49 : ∀ τ : ℂ, τ.im < 0 →
    n27_mu τ (1 / 2) = cexp (π * I * τ / 4) * n14_frakm (n27_R τ ^ 2) -
      I * n27_cc τ * n27_Pp τ (-(1 / 4)) * n14_frakm (n27_P τ ^ 2) -
      cexp (π * I * τ / 4) * n14_phi (n27_R τ) ^ 4 / (4 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ ^ 3) :=
  fun _ h ↦ (n27_theorem49 h).2.2

/-- Proposition T (i) of v39 for all `τ` below the axis. -/
theorem n27_pair_hT : ∀ τ : ℂ, τ.im < 0 →
    n27_M τ (n20_Vp (n27_P τ)) = n27_rhoP τ • n20_Vp (n27_R τ) := fun _ h ↦ n27_propT_i h

/-- Proposition T′ of v59 for all `τ` below the axis. -/
theorem n27_pair_hT2 : ∀ τ : ℂ, τ.im < 0 →
    n27_M τ (n20_Vm (n27_P τ)) = n27_rhoM τ • n20_Vm (n27_R τ) := fun _ h ↦ n27_propositionT2 h

/-- The continued law of the pair (Observation S2 of v57 in the form of v58): for `Im τ < 0`,
`N(τ) = G(R) − M(τ)·G(P)`, `G = ½𝔱·V₋ + ½W·V₊`, `R = e^{−πiτ}`, `P = e^{πi/τ}`. -/
theorem n27_pair_law {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ)) :=
  n27_g_law hτ (n27_theorem40 hτ) (n27_pair_h49 τ hτ) (n27_propT_i hτ) (n27_propositionT2 hτ)

/-- **Theorem 41** (v59): for `Im τ < 0`, `N = n₊·V₊(R) + n₋·V₋(R)` with
`n₋ = ½[𝔱(R) − ρ₋·𝔱(P)]`, `n₊ = ½[W(R) − ρ₊·W(P)]`. Also the first two items of its Corollary:
`N = G(R) − M·G(P)` with `G = ½𝔱·V₋ + ½W·V₊`, and (S1) `N + M·N′ = 𝔱(R)·V₋(R)`, `N′ = N(−1/τ)`.

Scope: the whole theorem, without hypotheses. `τ ∈ ℂ`, `Im τ < 0`, `R = e^{−πiτ}`,
`P = e^{πi/τ}`; `N`, `M` are `n27_N`, `n27_M` (v39 §1 below the axis: the integrals along the
lines of v55, v56 with `Φ_b` by its product at the modulus `1/τ`; Lemma P58 of v88, which
identifies them with the lines of v30, v35, is `N28.n28_lemmaP58`),
`ρ_±` are `n27_rhoP`, `n27_rhoM`,
`𝔱`, `V_±` are `n20_frt`, `n20_Vp`, `n20_Vm`; `W = s₀ + (−t; t²)∞·(¼μ(−t) − A(t))` is the `W`
of v59 (`MockTheta.N26.n26_t48_W`). The two formulas are stated as one decomposition of `N`
(the coordinates are unique, `n27_g_coord_unique`). The Corollary's item S2 is not included.
The proof is not that of v59 (Lemma P13, (I4), (L1), (L3)) but that of Theorem 50 of v65
(Theorem 40, (P), (I1)–(I3), Theorem 49, Theorem 47 of v64), so the formulas (L1), (L3) of the
literature are not used.
[formalises: v59 Theorem 41] -/
theorem n27_theorem41 {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = (1 / 2 * (n26_t48_W (n27_R τ) - n27_rhoP τ * n26_t48_W (n27_P τ))) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
    n27_N τ = ((1 / 2 * n20_frt (n27_R τ)) • n20_Vm (n27_R τ) +
        (1 / 2 * n26_t48_W (n27_R τ)) • n20_Vp (n27_R τ)) -
      n27_M τ ((1 / 2 * n20_frt (n27_P τ)) • n20_Vm (n27_P τ) +
        (1 / 2 * n26_t48_W (n27_P τ)) • n20_Vp (n27_P τ)) ∧
    n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ) :=
  n27_g_theorem41 n27_pair_h40 n27_pair_h49 n27_pair_hT n27_pair_hT2 hτ

/-- **Theorem 45** (v61): for `Im τ < 0`, with `N = n₊·V₊(R) + n₋·V₋(R)`:
(i) `n₋ = ½[𝔱(R) − ρ₋𝔱(P)]`; (ii) `n₊ = R^{1/6}𝔣(u)^{−2}·μ(½; τ) + ½Δ(R) − ½ρ₊Δ(P)`, and
`n₊ + ρ₊·n₊′ = 0`; (iii) `N + M·N′ = 𝔱(R)·V₋(R)` (Observation S1 of v57), and
`(1 + E)(N + M·N′) = 0` with `E = M·M′` (Observation T of v39). A prime means "at `−1/τ`".

Scope: the whole theorem, without hypotheses. `u = −τ`, `R^{1/6} = e^{−πiτ/6}`; `𝔣` is
`QSeries.Modular.weberF`, `μ(½; τ)` is `n27_mu τ (1/2)`, `Δ(t)` is `n18_Delta (−t)`; `N`, `M`,
`ρ_±`, `𝔱`, `V_±` as in `n27_theorem41`. (i) and the first formula of (ii) are stated as one
decomposition of `N` (the coordinates are unique, `n27_g_coord_unique`); the second clause of
(ii) is stated for the coordinates of `N` and of `N′ = N(−1/τ)` in the bases at `R` and at
`R(−1/τ) = P`; `(1 + E)(x)` is written `x + M(M′(x))`. The clause `n₊ + ρ₊n₊′ = 0` is derived
from `n₊ = ½[W(R) − ρ₊W(P)]` at `τ` and `−1/τ` and `ρ₊ρ₊′ = 1`, not from Mordell's reciprocity.
[formalises: v61 Theorem 45] -/
theorem n27_theorem45 {τ : ℂ} (hτ : τ.im < 0) :
    n27_N τ = (cexp (-(π * I * τ / 6)) / weberF (-τ) ^ 2 * n27_mu τ (1 / 2) +
        1 / 2 * n18_Delta (-n27_R τ) - 1 / 2 * n27_rhoP τ * n18_Delta (-n27_P τ)) •
        n20_Vp (n27_R τ) +
      (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
    (∀ np nm np' nm' : ℂ, n27_N τ = np • n20_Vp (n27_R τ) + nm • n20_Vm (n27_R τ) →
      n27_N (-1 / τ) = np' • n20_Vp (n27_R (-1 / τ)) + nm' • n20_Vm (n27_R (-1 / τ)) →
      np + n27_rhoP τ * np' = 0) ∧
    n27_N τ + n27_M τ (n27_N (-1 / τ)) = n20_frt (n27_R τ) • n20_Vm (n27_R τ) ∧
    (n27_N τ + n27_M τ (n27_N (-1 / τ))) +
      n27_M τ (n27_M (-1 / τ) (n27_N τ + n27_M τ (n27_N (-1 / τ)))) = 0 :=
  n27_g_theorem45 n27_pair_h40 n27_pair_h49 n27_pair_hT n27_pair_hT2 hτ

/-- **Theorem 50** (v65): let `W(t) = s₀(t) + (−t; t²)∞·𝔪(−t)`. For `Im τ < 0`:
`n₊ = ½[W(R) − ρ₊W(P)]`, `N = G(R) − M·G(P)`, `G = ½𝔱·V₋ + ½W·V₊`. The solutions of the continued
law `G = N + M·G′` are exactly `G(R) + s(τ)·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`.

Scope: the whole theorem, without hypotheses (Theorems 20, 37, 38 of the text's "given" are
not assumed: Theorems 37, 38 are `n27_theorem37`, `n27_theorem38`, and the eigen-relations are
proved from Theorem C of v12). `R = e^{−πiτ}`, `P = e^{πi/τ}`; `W` is `n18_W`, `G` is `n20_G`;
`N`, `M`, `ρ_±`, `𝔱`, `V_±` as in `n27_theorem41` (`N`, `M` by the integrals along the lines of
v55, v56 at the modulus `1/τ`). The first clause is stated as
`N = ½[W(R) − ρ₊W(P)]·V₊(R) + ½[𝔱(R) − ρ₋𝔱(P)]·V₋(R)` (the coordinates are unique,
`n27_g_coord_unique`). The last clause is rendered for functions `𝒢 : ℂ → ℂ × ℂ`:
`𝒢(τ) = N(τ) + M(τ)·𝒢(−1/τ)` for all `τ` with `Im τ < 0` if and only if there is `s : ℂ → ℂ`
with `s(τ) = ρ₊(τ)·s(−1/τ)` and `𝒢(τ) = G(R) + s(τ)·V₊(R)` for all such `τ` (no regularity is
required of `𝒢` or `s`).
[formalises: v65 Theorem 50] -/
theorem n27_theorem50 :
    (∀ τ : ℂ, τ.im < 0 →
      n27_N τ = (1 / 2 * (n18_W (n27_R τ) - n27_rhoP τ * n18_W (n27_P τ))) • n20_Vp (n27_R τ) +
        (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
      n27_N τ = n20_G (n27_R τ) - n27_M τ (n20_G (n27_P τ))) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
        ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
          ∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n20_G (n27_R τ) + s τ • n20_Vp (n27_R τ) :=
  n27_g_theorem50 n27_pair_h40 n27_pair_h49 n27_pair_hT n27_pair_hT2

/-- **Theorem 46** (v61): let `Ω₀(t) = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4(−t; t²)∞²)` and
`W* = Ω₀ + Δ`. Then `n₊ = ½[W*(R) − ρ₊W*(P)]`, `N = G*(R) − M·G*(P)`,
`G* = ½𝔱·V₋ + ½W*·V₊`. The solutions of the continued law `G = N + M·G′` are exactly
`G*(R) + s(τ)·V₊(R)` with `s(τ) = ρ₊(τ)·s(−1/τ)`.

Scope: the whole theorem, without hypotheses. `W*`, `G*` are `MockTheta.N26.n26_t48_Wstar`,
`n26_t48_Gstar`, which take a square root of the variable: `W*(R) = n26_t48_Wstar (e^{−πiτ/2})`,
`W*(P) = n26_t48_Wstar (e^{πi/(2τ)})`; `N`, `M`, `ρ_±`, `𝔱`, `V_±` as in `n27_theorem41`. The
first clause is stated with both coordinates and the last clause is rendered as in
`n27_theorem50`. The text's proof uses Lemma P13 of v59 (from the formulas (L1), (L3) of the
literature); here `W* = W` and `G* = G` (Theorem 48 of v64, proved in Lean) reduce the claim
to Theorem 50 of v65, so (L1), (L3) are not used.
[formalises: v61 Theorem 46] -/
theorem n27_theorem46 :
    (∀ τ : ℂ, τ.im < 0 →
      n27_N τ = (1 / 2 * (n26_t48_Wstar (cexp (-(π * I * τ / 2))) -
          n27_rhoP τ * n26_t48_Wstar (cexp (π * I / (2 * τ))))) • n20_Vp (n27_R τ) +
        (1 / 2 * (n20_frt (n27_R τ) - n27_rhoM τ * n20_frt (n27_P τ))) • n20_Vm (n27_R τ) ∧
      n27_N τ = n26_t48_Gstar (cexp (-(π * I * τ / 2))) -
        n27_M τ (n26_t48_Gstar (cexp (π * I / (2 * τ))))) ∧
    ∀ 𝒢 : ℂ → ℂ × ℂ,
      (∀ τ : ℂ, τ.im < 0 → 𝒢 τ = n27_N τ + n27_M τ (𝒢 (-1 / τ))) ↔
        ∃ s : ℂ → ℂ, (∀ τ : ℂ, τ.im < 0 → s τ = n27_rhoP τ * s (-1 / τ)) ∧
          ∀ τ : ℂ, τ.im < 0 →
            𝒢 τ = n26_t48_Gstar (cexp (-(π * I * τ / 2))) + s τ • n20_Vp (n27_R τ) :=
  n27_g_theorem46 n27_pair_h40 n27_pair_h49 n27_pair_hT n27_pair_hT2

end MockTheta.N27
