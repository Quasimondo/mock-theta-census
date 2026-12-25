module

public import MockTheta.N20T90c
import Mathlib.Tactic

/-!
# Theorem 90 (c), (d) of v89: the identities

The identities of parts (c) and (d) of Theorem 90, collected from `MockTheta.N20T90c`:

* (c): `𝒢̃_μ = 𝒢̃_{1/μ}`, `𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J`, and `𝒢̃_μ + S_B(μ)·n/J` does not
  depend on the direction (`n20_theorem90_c_identities`);
* (d): `𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ` and the closed form of `μ∂_μR_μ`
  (`n20_theorem90_d_identities`).

The statements of (c), (d) about the poles of `𝒢̃_μ` and `𝒰_μ` are not formalised.
-/

@[expose] public section

namespace MockTheta.N20

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {B μ μ' : ℂ}

/-- **Theorem 90 (c)** (v89), the identities: `𝒢̃_μ = 𝒢̃_{1/μ}`, and
`𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J`; so `𝒢^∘ = 𝒢̃_μ + S_B(μ)·n/J` does not depend on the
direction.

Scope: `B, μ, μ′, z ∈ ℂ`, `0 < |B| < 1`, `μ, μ′ ≠ 0`, `μ, μ′ ∉ B^ℤ`, pointwise at `z ≠ 0` off
the spirals (`θ₁(μz), θ₁(μ′z) ≠ 0`, for the first identity `θ₁(z/μ) ≠ 0`) and off the lattice
(`θ₁(z) ≠ 0`); `𝒢̃_μ` is `n20_Gt` (with `deriv` in `z`, `μ` and `E`), `n` is `n20_flat`,
`S_B` is `n20_SB`, `J = (B; B)∞`. The statements of (c) on the poles of `𝒢̃_μ` (none on `S_μ`,
simple ones on the lattice) are not formalised.
[formalises: v89 Theorem 90 (c, the identities; not the statements on the poles)] -/
theorem n20_theorem90_c_identities (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : n20_theta B z ≠ 0) :
    (n20_theta B (μ⁻¹ * z) ≠ 0 → n20_Gt B μ z = n20_Gt B μ⁻¹ z) ∧
    n20_Gt B μ z - n20_Gt B μ' z =
      (n20_SB B μ' - n20_SB B μ) * n20_flat B z / qPochhammerInf B B ∧
    n20_Gt B μ z + n20_SB B μ * n20_flat B z / qPochhammerInf B B =
      n20_Gt B μ' z + n20_SB B μ' * n20_flat B z / qPochhammerInf B B :=
  ⟨fun h ↦ n20_Gt_inv hB0 hB hμ0 hμ hz hθ h hz1,
    n20_Gt_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1,
    n20_Gcirc hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1⟩

/-- **Theorem 90 (d)** (v89), the two formulas:
`𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ`, with
`μ∂_μR_μ = −μJ⁵·j(−μ²z)·j(−z)·n(z)/(j(−μz)²·j(μ)²)`.

Scope: `B, μ, z ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`, pointwise at `z ≠ 0` with
`θ₁(μz) ≠ 0` and `j(−z) ≠ 0` (the first formula holds without hypotheses, by the definitions);
`𝒰_μ`, `𝒢̃_μ`, `R_μ`, `λ`, `n` are `n20_U`, `n20_Gt`, `n20_R`, `n20_lam`, `n20_flat`, `μ∂_μ` is
`μ * deriv` in the direction. The statement of (d) on the poles of `𝒰_μ` (at most simple, on
`S_μ` only) is not formalised.
[formalises: v89 Theorem 90 (d, the two formulas; not the statement on the poles)] -/
theorem n20_theorem90_d_identities (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) :
    n20_U B μ z = n20_Gt B μ z +
      (n20_lam B (-z) - n20_lam B (-(μ * z)) + n20_lam B μ - 1 / 2) * n20_R B μ z -
      μ * deriv (fun m ↦ n20_R B m z) μ ∧
    μ * deriv (fun m ↦ n20_R B m z) μ =
      -(μ * qPochhammerInf B B ^ 5 * jTheta B (-(μ ^ 2 * z)) * jTheta B (-z) * n20_flat B z /
        (jTheta B (-(μ * z)) ^ 2 * jTheta B μ ^ 2)) :=
  ⟨n20_U_eq_Gt B μ z, n20_dR_closed hB0 hB hμ0 hμ hz hθ hz1⟩

end MockTheta.N20
