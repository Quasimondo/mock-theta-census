module

public import QSeries.Identities.QHermiteConnection
import Mathlib.Tactic

/-!
# v205 Lemma P226, product form

The left side of v205's Lemma P226 as the quotient of infinite products
`(βtz; Q)∞(βt/z; Q)∞/((tz; Q)∞(t/z; Q)∞)` (RogersRamanujan's `qPochhammerInf`, `bInv`), for any
`β` and `t`, from `QSeries.Identities.hasSum_qHermite_connection`: the coefficient identity (the
q-difference equation in a polynomial variable `β` and the five-term identity of v205) and the
q-binomial theorem twice. The earlier form with the left side as its two q-binomial series is
`MockTheta.ZS.lemmaP226_formal` (`Z2V205.lean`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.Z4

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
  [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]

/-- **Lemma P226** (v205). For a unit `z = ζ`, any `β`, and `Q`, `tz`, `t/z` topologically
nilpotent, with `H_κ = qHermite Q ζ κ`:
`(βtz)∞(βt/z)∞/((tz)∞(t/z)∞) = Σ_κ (H_κ(z)/(Q)_κ)·c_κ(β)`,
`c_κ(β) = t^κ·Σ_k (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}t^{2k}/(Q)_k`, the right side summed by the power
`t^N` (`N = κ + 2k`).

Scope: in any complete strongly nonarchimedean commutative ring `R` (v205: `ℚ[[Q]][z, z⁻¹, β][[t]]`
with its `(Q, t)`-adic topology, in which `Q`, `tz`, `t/z` are topologically nilpotent); `β` any
element, so in particular a free variable. The double sum over `(κ, k)` is stated grouped by
`N = κ + 2k` (each group finite), which is how a series in `t` is read in v205's ring.
[formalises: v205 Lemma P226] -/
theorem lemmaP226 (ζ : Rˣ) (β : R) {Q t : R} (hQ : IsTopologicallyNilpotent Q)
    (h₁ : IsTopologicallyNilpotent (t * ζ)) (h₂ : IsTopologicallyNilpotent (t * ↑ζ⁻¹)) :
    HasSum (fun N ↦ t ^ N * ∑ κ ∈ range (N + 1), ∑ k ∈ range (N + 1), if κ + 2 * k = N then
        bInv (Q; Q)_κ * QSeries.Identities.qHermite Q ζ κ *
          ((-β) ^ k * Q ^ (k.choose 2) * (β; Q)_(κ + k) * bInv (Q; Q)_k) else 0)
      ((β * (t * ζ); Q)_∞ * (β * (t * ↑ζ⁻¹); Q)_∞ *
        bInv (t * ζ; Q)_∞ * bInv (t * ↑ζ⁻¹; Q)_∞) := by
  convert QSeries.Identities.hasSum_qHermite_connection ζ β hQ h₁ h₂ using 1
  ring

end MockTheta.Z4
