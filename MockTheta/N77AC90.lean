module

public import MockTheta.N77AL1
public import MockTheta.N75B2C90
public import MockTheta.N75B3T233
import Mathlib.Tactic

/-!
# v224 Corollary 90 without the hypothesis (L1)

`N75.n75_b2_C90` takes (L1) for the coefficients as a hypothesis; for the coefficients `p`, `V₁`
of `P`, `v₁` it follows from `n77_a_L1` (`MockTheta/N77AL1.lean`) by `N75.n75_b3_L1_seq`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N60 MockTheta.N65 MockTheta.N75

/-- **Corollary 90** of v224: with `κ = 17√(3V)/432`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) +
O(1/n)]`, and the same for `−2p(n) = 2V₄(n)` and for `−V₃(n)`; the bracket is
`(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)`.

Scope: as in `N75.n75_b2_C90`, but `p`, `V₁` are the coefficients of `P`, `v₁` (`n75_b3_coeff`),
so (L1) holds (`n77_a_L1`); `V₃`, `V₄` (the coefficients of `T` and `v₄`, not defined in the
repository) enter only through the identities `V₃(n) = (−1)ⁿV₁(n) + 2p(n)` (`T = v₁(−q) + 2P`,
identity (10) of KKSW) and `V₄ = −p`, which are hypotheses, as is the bound
`V₁(n) = O(e^{(√V/2)√n})` of Folsom, Males, Rolen and Storzer; this supersedes `N75.n75_b2_C90`.
[formalises: v224 Corollary 90 (given the FMRS bound and the identities for V₃, V₄)] -/
theorem n77_a_C90 (V1 p V3 V4 : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1)
    (hT : ∀ n, V3 n = (-1) ^ n * V1 n + 2 * p n) (hV4 : ∀ n, V4 n = -p n)
    (hFMRS : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |V1 n| ≤ K * Real.exp (N44.n44_wn n)) :
    n75_b2_C90form N55.n55_c ∧ n75_b2_C90form (fun n ↦ -2 * p n) ∧
    n75_b2_C90form (fun n ↦ 2 * V4 n) ∧ n75_b2_C90form (fun n ↦ -V3 n) ∧
    ∀ n : ℕ, 1 ≤ n → |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n :=
  n75_b2_C90 V1 p V3 V4 (n75_b3_L1_seq V1 p hp hv n77_a_L1) hT hV4 hFMRS

end MockTheta.N77
