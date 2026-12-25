module

public import MockTheta.N20T79a
public import MockTheta.N18T80
import Mathlib.Tactic

/-!
# The pair of v57–v61 over `ℂ`: `V_±`, `𝔱`, `𝐪₀`, `G`

Notation of v57, v59 in the variable `t` (`0 < |t| < 1`; the text's `R`), `p = −t`, `Q = t²`:
`ε = (+, +, −, −)`, `ε′ = (+, −, −, +)` (period 4),

`A₁ = Σ_m ε_m t^{m(m+1)/2}/(t²; t²)_m`,  `B₁ = Σ_m ε′_m t^{m(m+1)/2}/(t²; t²)_m`,
`A₀ = Σ_m ε′_m t^{m(m−1)/2}/(t²; t²)_m`,  `B₀ = Σ_m ε_m t^{m(m−1)/2}/(t²; t²)_m`,

`V₊ = (A₁, t·A₀)`, `V₋ = (B₁, −t·B₀)`, the tail series
`𝔱 = −Σ_n ε′_n t^{−n(n+1)/2}·Σ_{m>n} t^{m²}/(t²; t²)_m` (summed over `m` first, as `n18_s0`),
`𝐪₀ = (−Ψ^{(t)}₀, t²·Ψ^{(t)}₁)` (v61, v82; `Ψ^{(s)}_n` of Theorem 79 at `B = t²`), and
`G = ½𝔱·V₋ + ½W·V₊` (v58).

The auxiliary series of v60, v61 in the base `p = −t`: `N₀[θ_j]`, `N₁[θ_{j+1}]`
(`n20_N0`, `n20_N1`) and `Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))` (`n20_D`).
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

/-- `ε = (+, +, −, −)`, of period 4 (v57). -/
def n20_eps (m : ℕ) : ℂ := if m % 4 < 2 then 1 else -1

/-- `ε′ = (+, −, −, +)`, of period 4 (v57). -/
def n20_epsp (m : ℕ) : ℂ := if m % 4 = 0 ∨ m % 4 = 3 then 1 else -1

/-- `A₁ = Σ_m ε_m t^{m(m+1)/2}/(t²; t²)_m` (v57). -/
noncomputable def n20_A1 (t : ℂ) : ℂ :=
  ∑' m : ℕ, n20_eps m * t ^ (m + 1).choose 2 / qPochhammer (t ^ 2) (t ^ 2) m

/-- `B₁ = Σ_m ε′_m t^{m(m+1)/2}/(t²; t²)_m` (v57). -/
noncomputable def n20_B1 (t : ℂ) : ℂ :=
  ∑' m : ℕ, n20_epsp m * t ^ (m + 1).choose 2 / qPochhammer (t ^ 2) (t ^ 2) m

/-- `A₀ = Σ_m ε′_m t^{m(m−1)/2}/(t²; t²)_m` (v57). -/
noncomputable def n20_A0 (t : ℂ) : ℂ :=
  ∑' m : ℕ, n20_epsp m * t ^ m.choose 2 / qPochhammer (t ^ 2) (t ^ 2) m

/-- `B₀ = Σ_m ε_m t^{m(m−1)/2}/(t²; t²)_m` (v57). -/
noncomputable def n20_B0 (t : ℂ) : ℂ :=
  ∑' m : ℕ, n20_eps m * t ^ m.choose 2 / qPochhammer (t ^ 2) (t ^ 2) m

/-- `V₊ = (A₁, t·A₀)` (v57). -/
noncomputable def n20_Vp (t : ℂ) : ℂ × ℂ := (n20_A1 t, t * n20_A0 t)

/-- `V₋ = (B₁, −t·B₀)` (v57). -/
noncomputable def n20_Vm (t : ℂ) : ℂ × ℂ := (n20_B1 t, -t * n20_B0 t)

/-- The tail series `𝔱 = −Σ_n ε′_n t^{−n(n+1)/2}·Σ_{m>n} t^{m²}/(t²; t²)_m` (v57), written as
`−Σ_M t^{M²}·[Σ_{n<M} ε′_n t^{−n(n+1)/2}]/(t²; t²)_M`. -/
noncomputable def n20_frt (t : ℂ) : ℂ :=
  -∑' M : ℕ, t ^ M ^ 2 * (∑ n ∈ range M, n20_epsp n * (t ^ (n + 1).choose 2)⁻¹) /
    qPochhammer (t ^ 2) (t ^ 2) M

/-- `𝐪₀ = (−Ψ^{(t)}₀, t²·Ψ^{(t)}₁)` (v61, v82). -/
noncomputable def n20_q0 (t : ℂ) : ℂ × ℂ :=
  (-n20_Psi (t ^ 2) t 0, t ^ 2 * n20_Psi (t ^ 2) t 1)

/-- `G = ½𝔱·V₋ + ½W·V₊` (v58), with `W = s₀ + Π·𝔪(−t)` (`n18_W`). -/
noncomputable def n20_G (t : ℂ) : ℂ × ℂ :=
  (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * n18_W t) • n20_Vp t

/-- `N₀[θ_j] = Σ_j p^{2j²+j}θ_j/(Q; Q)_j`, `p = −t` (v61). -/
noncomputable def n20_N0 (t : ℂ) : ℂ :=
  ∑' j : ℕ, (-t) ^ (2 * j ^ 2 + j) * n14_theta (-t) j / qPochhammer (t ^ 2) (t ^ 2) j

/-- `N₁[θ_{j+1}] = Σ_j p^{2j²+3j}θ_{j+1}/(Q; Q)_j`, `p = −t` (v61). -/
noncomputable def n20_N1 (t : ℂ) : ℂ :=
  ∑' j : ℕ, (-t) ^ (2 * j ^ 2 + 3 * j) * n14_theta (-t) (j + 1) / qPochhammer (t ^ 2) (t ^ 2) j

/-- `Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))`, `p = −t` (v60, v61). -/
noncomputable def n20_D (t : ℂ) : ℂ :=
  ∑' k : ℕ, (-t) ^ (2 * k ^ 2 + 3 * k) /
    (qPochhammer (t ^ 2) (t ^ 2) k * (1 - (-t) ^ (2 * k + 1)))

end MockTheta.N20
