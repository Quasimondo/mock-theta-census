module

public import MockTheta.LemmaP137
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v155: the bracket (Lemma P148)

The row sums with the moments of any series `f` in the cone in place of the lattice values are
one constant term against `θ_r = (z^{r−1} − z^{−r−1})·B_β(z)`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- **Lemma P148** (v155). For `f` in the cone (the coefficient of `zᴺ` has order `≥ |N|` in
`s`), `k ≥ 1`, `1 ≤ ℓ ≤ k` and every integer `r`:
`Σ_ρ C_{ℓ,ρ}·Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ = ½·CT[f(z)·θ_r(z)]`,
`x_κ = Q^{κ/2}·CT[½Θ·E·f·H_κ]`, `θ_r(z) = (z^r − z^{−r})·z⁻¹·B_β(z)`.

Scope: in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`, `Q = s²`. Both sides are doubled (the
moments `CT[Θ·H_κ·E·f]` without the `½`, the right side `CT[f·θ_r]`); the factor
`Q^{−κ/2}·Q^{κ/2}` is cancelled. "Symmetric series" is the hypothesis `IsCone f`; the symmetry
in `z ↦ 1/z` is not needed. The sum over `κ` is a `HasSum` in `K⟦s⟧`, `C_{ℓ,ρ}` is `Cm`,
`B_β` is `Bβ` (Lemma P136). `⟨f⟩_r = s^{1−r}·CT[f·θ_r]` is not introduced.

[formalises: v155 Lemma P148] -/
theorem lemmaP148 (h2 : (2 : K) ≠ 0) (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (r : ℤ) {f : ZR K}
    (hf : IsCone f) :
    HasSum (fun κ : ℕ ↦ ∑ ρ ∈ Icc 1 k,
        Cm k ℓ ρ * (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * (E * f)))))
      (CT (f * ((z (r - 1) - z (-r - 1)) * Bβ (K := K) k ℓ))) := by
  have hs := hasSum_sum (s := Icc 1 k) (f := fun (ρ : ℕ) (κ : ℕ) ↦
      Cm k ℓ ρ * (Y k κ r ρ * Pinv κ * CT (Θ * (H κ * (E * f)))))
    fun ρ hρ ↦ (hasSum_kappa (K := K) h2 k r ρ (by have := (mem_Icc.1 hρ).1; omega)
      (by exact_mod_cast (mem_Icc.1 hρ).2)
      (isCone_E.mul hf)).mul_left (Cm k ℓ ρ)
  convert hs using 1
  rw [← (lemmaP136 (K := K) k ℓ hℓ1 hℓ).2.2 r, mul_sum, mul_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro ρ _
  rw [show f * (E * (ι (Cm k ℓ ρ) * G k r ρ)) = ι (Cm k ℓ ρ) * (G k r ρ * (E * f)) by ring,
    CT_ι_mul]

end MockTheta.KM
