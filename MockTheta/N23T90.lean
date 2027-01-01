module

public import MockTheta.N23T90Poles
import Mathlib.Tactic

/-!
# Theorem 90 of v89: the regularised sums of the member `E = −1`

The whole statement of Theorem 90 of v89, collected from `MockTheta.N20T90` (a),
`MockTheta.N20T90b` (b), `MockTheta.N20T90d` (the identities of (c), (d)) and
`MockTheta.N23T90Poles` (the statements of (c), (d) on the poles): `n23_theorem90`.
-/

@[expose] public section

namespace MockTheta.N23

open Filter Topology Asymptotics QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N20 MockTheta.V89

variable {B μ : ℂ}

/-- **Theorem 90** (v89; the regularised sums). For every direction `μ ∉ B^ℤ`:

* (a) `f^E_μ = R_μ/(1 + E) + (K₁ − c₁R_μ) + O(1 + E)` with `c₁ = Σ_{k≥1} Bᵏ/(1 − Bᵏ)`;
  `L₋₁R_μ = 0`;
* (b) `L₋₁𝒢̃_μ = 1` and `L₋₁𝒰_μ = 1`;
* (c) `𝒢̃_μ` has no poles on `S_μ`; its poles are simple and lie on the lattice;
  `𝒢̃_μ = 𝒢̃_{1/μ}`, and `𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J`; so
  `𝒢^∘ = 𝒢̃_μ + S_B(μ)·n/J` does not depend on the direction;
* (d) `𝒰_μ` has at most simple poles, on `S_μ` only, and
  `𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ`, with
  `μ∂_μR_μ = −μJ⁵·j(−μ²z)·j(−z)·n(z)/(j(−μz)²·j(μ)²)`.

Scope: `B, μ ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`; `J = (B; B)∞`, `j = jTheta B`,
`θ₁(x) = j(−x)` is `n20_theta`; the lattice `−B^ℤ` is the zero set of `θ₁(z)` and the spiral
`S_μ = −μ⁻¹B^ℤ` that of `θ₁(μz)`. `f^E_μ` is `n20_g B E μ` (the `q`-Borel sum of Theorem 78
of v81), `R_μ`, `K₁`, `λ`, `𝒢̃_μ`, `𝒰_μ`, `n`, `S_B` are `n20_R`, `n20_K1`, `n20_lam`, `n20_Gt`,
`n20_U`, `n20_flat`, `n20_SB` (the definitions of v89, with `z∂_z`, `μ∂_μ`, `∂_E` as `deriv`
and `λ(t) = t·j′(t)/j(t)`), `L₋₁` is `MockTheta.V89.ve_L`. The six conjuncts are (a), (b),
(c) poles, (c) identities, (d) poles, (d) identities.

The equations and identities ((a), (b), the identities of (c), (d)) are pointwise statements
at `z ≠ 0` off the poles: off the spiral of every direction that occurs (`θ₁(μz) ≠ 0`,
`θ₁(μ′z) ≠ 0`, for `𝒢̃_μ = 𝒢̃_{1/μ}` also `θ₁(z/μ) ≠ 0`) and, where `𝒢̃`, `n` or `λ(−z)` occur,
off the lattice (`θ₁(z) ≠ 0`); in (b) the hypothesis `θ₁(μz) ≠ 0` is kept also for `𝒢̃_μ`
(at the points of `S_μ` the Lean function `n20_Gt` has junk values, see below). In (a), `O(1 + E)`
is `Asymptotics.IsBigO` along `𝓝[≠] (−1)`, not uniform in `z`. In (c), `μ′` is a second direction
with the same hypotheses as `μ`.

The statements on the poles are in a meromorphic formulation at a point `z₀ ≠ 0`, because
`n20_Gt`, `n20_U` have junk values at their singular points (`deriv` of a function that is not
differentiable there is `0`, and division by `0` is `0`). (c): off the lattice `𝒢̃_μ` agrees on
a punctured neighbourhood of `z₀` with a function analytic at `z₀` (so there is no pole, in
particular none on `S_μ`: "its poles lie on the lattice"), it is `MeromorphicAt` of order
`≥ 0`, and off the spiral `n20_Gt B μ` itself is analytic at `z₀`; on the lattice
`𝒢̃_μ = g/(z − z₀)` on a punctured neighbourhood with `g` analytic at `z₀`, so the order is
`≥ −1` ("its poles are simple"); in addition to the text, `g(z₀) = −z₀·R_μ(z₀)`, and the order
is `−1` if `R_μ(z₀) ≠ 0`. (d): off the spiral `n20_U B μ` is analytic at `z₀` ("on `S_μ`
only"); on the spiral `𝒰_μ = g/(z − z₀)` on a punctured neighbourhood with `g` analytic at
`z₀`, so it is `MeromorphicAt` of order `≥ −1` ("at most simple poles"). The point `z₀ = 0`
(an essential singularity) is excluded throughout.
[formalises: v89 Theorem 90] -/
theorem n23_theorem90 (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k) :
    (∀ z : ℂ, z ≠ 0 → n20_theta B (μ * z) ≠ 0 →
      (fun E : ℂ ↦ n20_g B E μ z - n20_R B μ z / (1 + E) -
          (n20_K1 B μ z - (∑' k : ℕ, B ^ (k + 1) / (1 - B ^ (k + 1))) * n20_R B μ z))
        =O[𝓝[≠] (-1)] (fun E : ℂ ↦ 1 + E) ∧
      ve_L B (n20_R B μ) z = 0) ∧
    (∀ z : ℂ, z ≠ 0 → n20_theta B (μ * z) ≠ 0 →
      (n20_theta B z ≠ 0 → ve_L B (n20_Gt B μ) z = 1) ∧ ve_L B (n20_U B μ) z = 1) ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 →
      (n20_theta B z₀ ≠ 0 →
        (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ n20_Gt B μ =ᶠ[𝓝[≠] z₀] g) ∧
        MeromorphicAt (n20_Gt B μ) z₀ ∧ 0 ≤ meromorphicOrderAt (n20_Gt B μ) z₀ ∧
        (n20_theta B (μ * z₀) ≠ 0 → AnalyticAt ℂ (n20_Gt B μ) z₀)) ∧
      (n20_theta B z₀ = 0 →
        (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = -(z₀ * n20_R B μ z₀) ∧
          ∀ᶠ z in 𝓝[≠] z₀, n20_Gt B μ z = g z / (z - z₀)) ∧
        MeromorphicAt (n20_Gt B μ) z₀ ∧
        ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n20_Gt B μ) z₀ ∧
        (n20_R B μ z₀ ≠ 0 →
          meromorphicOrderAt (n20_Gt B μ) z₀ = ((-1 : ℤ) : WithTop ℤ)))) ∧
    (∀ μ' z : ℂ, μ' ≠ 0 → (∀ k : ℤ, μ' ≠ B ^ k) → z ≠ 0 → n20_theta B (μ * z) ≠ 0 →
      n20_theta B (μ' * z) ≠ 0 → n20_theta B z ≠ 0 →
      (n20_theta B (μ⁻¹ * z) ≠ 0 → n20_Gt B μ z = n20_Gt B μ⁻¹ z) ∧
      n20_Gt B μ z - n20_Gt B μ' z =
        (n20_SB B μ' - n20_SB B μ) * n20_flat B z / qPochhammerInf B B ∧
      n20_Gt B μ z + n20_SB B μ * n20_flat B z / qPochhammerInf B B =
        n20_Gt B μ' z + n20_SB B μ' * n20_flat B z / qPochhammerInf B B) ∧
    (∀ z₀ : ℂ, z₀ ≠ 0 →
      (n20_theta B (μ * z₀) ≠ 0 → AnalyticAt ℂ (n20_U B μ) z₀) ∧
      (n20_theta B (μ * z₀) = 0 →
        (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
          ∀ᶠ z in 𝓝[≠] z₀, n20_U B μ z = g z / (z - z₀)) ∧
        MeromorphicAt (n20_U B μ) z₀ ∧
        ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n20_U B μ) z₀)) ∧
    (∀ z : ℂ, z ≠ 0 → n20_theta B (μ * z) ≠ 0 → jTheta B (-z) ≠ 0 →
      n20_U B μ z = n20_Gt B μ z +
        (n20_lam B (-z) - n20_lam B (-(μ * z)) + n20_lam B μ - 1 / 2) * n20_R B μ z -
        μ * deriv (fun m ↦ n20_R B m z) μ ∧
      μ * deriv (fun m ↦ n20_R B m z) μ =
        -(μ * qPochhammerInf B B ^ 5 * jTheta B (-(μ ^ 2 * z)) * jTheta B (-z) * n20_flat B z /
          (jTheta B (-(μ * z)) ^ 2 * jTheta B μ ^ 2))) :=
  ⟨fun _ hz hθ ↦ n20_theorem90_a hB0 hB hμ0 hμ hz hθ,
    fun _ hz hθ ↦ n20_theorem90_b hB0 hB hμ0 hμ hz hθ,
    fun _ hz₀ ↦ n23_theorem90_c_poles hB0 hB hμ0 hμ hz₀,
    fun _ _ hμ'0 hμ' hz hθ hθ' hz1 ↦
      n20_theorem90_c_identities hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1,
    fun _ hz₀ ↦ n23_theorem90_d_poles hB0 hB hμ0 hμ hz₀,
    fun _ hz hθ hz1 ↦ n20_theorem90_d_identities hB0 hB hμ0 hμ hz hθ hz1⟩

end MockTheta.N23
