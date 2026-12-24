module

public import MockTheta.N33PropM
import Mathlib.Tactic

/-!
# v35 §1: lines that do not pass through `0` (definitions for Lemma L, Proposition M)

Notation of v35 §1 for `Im x > 0`: `b = √x` (`z9_b x`), `β = arg b`, `κ = c₀ + x/2`,
`w̃ = e^{2πic₀/x}`.

* `n34_l_s x c₀ k = s_k = b·(i(k + ½) + ic₀/x) = i(κ + kx)/b`, the kernel poles;
* `n34_l_cb x = c_b = i(b + 1/b)/2`;
* `n34_l_adm x c₀ k δ h₀`: the line `e^{−iδ}(ih₀ + ℝ)` is admissible for the strip `k`:
  `0 < δ < π/2 − |β|` and `max(h(s_{k−1}), h(−c_b)) < h₀ < h(s_k)`, `h(s) = Im(s·e^{iδ})`
  (`n28_ht`);
* `n34_l_Sigma x = Σ(x) = −(x + 1)/2 + cone(ib, −1, −x)`;
* `n34_l_cA x k = 𝒜_k = {κ : κ + kx ∉ Σ(x)}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N28

/-- The kernel poles `s_k = b·(i(k + ½) + ic₀/x) = i(κ + kx)/b`, `κ = c₀ + x/2`, `b = z9_b x`. -/
def n34_l_s (x c₀ : ℂ) (k : ℤ) : ℂ := z9_b x * (I * (k + 1 / 2) + I * c₀ / x)

/-- `c_b = i(b + 1/b)/2`, `b = z9_b x`. -/
def n34_l_cb (x : ℂ) : ℂ := I * (z9_b x + 1 / z9_b x) / 2

/-- The line `e^{−iδ}(ih₀ + ℝ)` is admissible for the strip `k` (v35 §1):
`0 < δ < π/2 − |arg b|` and `max(h(s_{k−1}), h(−c_b)) < h₀ < h(s_k)`. -/
def n34_l_adm (x c₀ : ℂ) (k : ℤ) (δ h₀ : ℝ) : Prop :=
  0 < δ ∧ δ < π / 2 - |arg (z9_b x)| ∧ n28_ht δ (n34_l_s x c₀ (k - 1)) < h₀ ∧
    n28_ht δ (-n34_l_cb x) < h₀ ∧ h₀ < n28_ht δ (n34_l_s x c₀ k)

/-- The sector `Σ(x) = −(x + 1)/2 + cone(ib, −1, −x)` (closed convex cone of the three
directions). -/
def n34_l_Sigma (x : ℂ) : Set ℂ :=
  {w | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    w = -(x + 1) / 2 + ((α : ℂ) * (I * z9_b x) + (β : ℂ) * (-1) + (γ : ℂ) * (-x))}

/-- `𝒜_k = {κ : κ + kx ∉ Σ(x)}`. -/
def n34_l_cA (x : ℂ) (k : ℤ) : Set ℂ := {κ | κ + k * x ∉ n34_l_Sigma x}

end MockTheta.N34
