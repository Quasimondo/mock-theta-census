module

public import MockTheta.N20T90d
import Mathlib.Tactic

/-!
# The member `y = q` on the other side (v85, v86, v90): definitions over `ℂ`

The base is `Q = s⁴` with `s = Q^{1/4}` a complex number, `0 < |s| < 1`; `r = Q^{1/2} = s²`.
Notation of v85, v86, v90, with `z = −ζ²`:

* `n23_Hi`: `Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)ₙ`;
* `n23_tail`: `t_n = Σ_{j>n} (−1)ʲQ^{j(j+1)/2}/(Q; Q)_j`, the tails of Euler's series for
  `(Q; Q)∞`;
* `n23_Tt`: `Tt(ζ) = Σ_{n≥0} ζⁿQ^{−n(n+2)/4}·t_n`;
* `n23_Theta`: `Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d)` (v86), with `m = appellLerch`;
* `n23_That`: `𝒯̂_d = (Q; Q)∞·Θ_d − Tt`;
* `n23_Ghat`: `Ĝ_d = ½[Hi(−ζ)·𝒯̂_d(ζ) + Hi(ζ)·𝒯̂_d(−ζ)]`, as a function of `ζ` (even in `ζ`);
* `n23_Psi`: the bilateral series `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m·Q^{m(m+1)/2}·wᵐ` of v90, with
  `(μ; Q)_m = (μ; Q)∞/(μQᵐ; Q)∞`, for a base `Q`;
* `n23_tau`: `τ(d) = λ_r(d) − ½ − λ_Q(d²r)` (v89, Observation M7).
-/

@[expose] public section

namespace MockTheta.N23

open QSeries.AppellLerch QSeries.Identities MockTheta.N20

/-- `Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)ₙ` (v85), `Q = s⁴`. -/
noncomputable def n23_Hi (s ζ : ℂ) : ℂ :=
  ∑' n : ℕ, (-ζ) ^ n * s ^ (n ^ 2 + 2 * n) / qPochhammer (s ^ 4) (s ^ 4) n

/-- The term `(−1)ʲQ^{j(j+1)/2}/(Q; Q)_j` of Euler's series for `(Q; Q)∞`, `Q = s⁴`. -/
noncomputable def n23_eu (s : ℂ) (j : ℕ) : ℂ :=
  (-1) ^ j * (s ^ 4) ^ (j + 1).choose 2 / qPochhammer (s ^ 4) (s ^ 4) j

/-- The tails `t_n = Σ_{j>n} (−1)ʲQ^{j(j+1)/2}/(Q; Q)_j` (v85), `Q = s⁴`. -/
noncomputable def n23_tail (s : ℂ) (n : ℕ) : ℂ := ∑' k : ℕ, n23_eu s (k + (n + 1))

/-- `Tt(ζ) = Σ_{n≥0} ζⁿQ^{−n(n+2)/4}·t_n` (v85), `Q = s⁴`. -/
noncomputable def n23_Tt (s ζ : ℂ) : ℂ :=
  ∑' n : ℕ, ζ ^ n * (s ^ (n * (n + 2)))⁻¹ * n23_tail s n

/-- `Θ_d(ζ) = m(−ζQ^{−1/4}, Q^{1/2}, d)` (v86), `Q = s⁴`. -/
noncomputable def n23_Theta (s d ζ : ℂ) : ℂ := appellLerch (-ζ / s) (s ^ 2) d

/-- `𝒯̂_d = (Q; Q)∞·Θ_d − Tt` (v86), `Q = s⁴`. -/
noncomputable def n23_That (s d ζ : ℂ) : ℂ :=
  qPochhammerInf (s ^ 4) (s ^ 4) * n23_Theta s d ζ - n23_Tt s ζ

/-- `Ĝ_d = ½[Hi(−ζ)·𝒯̂_d(ζ) + Hi(ζ)·𝒯̂_d(−ζ)]` (v86), as a function of `ζ`; `z = −ζ²`,
`Q = s⁴`. -/
noncomputable def n23_Ghat (s d ζ : ℂ) : ℂ :=
  1 / 2 * (n23_Hi s (-ζ) * n23_That s d ζ + n23_Hi s ζ * n23_That s d (-ζ))

/-- The bilateral series `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m·Q^{m(m+1)/2}·wᵐ` (v90),
`(μ; Q)_m = (μ; Q)∞/(μQᵐ; Q)∞`. -/
noncomputable def n23_Psi (Q μ w : ℂ) : ℂ :=
  ∑' m : ℤ, qPochhammerInf μ Q / qPochhammerInf (μ * Q ^ m) Q * Q ^ zTri m * w ^ m

/-- `τ(d) = λ_r(d) − ½ − λ_Q(μ)`, `μ = d²r`, `r = s²`, `Q = s⁴` (v89, Observation M7). -/
noncomputable def n23_tau (s d : ℂ) : ℂ :=
  n20_lam (s ^ 2) d - 1 / 2 - n20_lam (s ^ 4) (d ^ 2 * s ^ 2)

end MockTheta.N23
